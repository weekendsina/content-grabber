# -*- coding: utf-8 -*-
"""
批量内容抓取器（Windows GUI）

支持的抓取形态
  · 媒体维基（百科 / 文库）：Wikipedia、Wikisource 及任何 MediaWiki 站点，走 API
  · 分章站点：目录 + 章节结构（小说、连载、文集）
  · 单篇文章：新闻、技术博客、论文摘要页 —— 自动提取正文
  · 页面列表：给一个列表页，自动发现同域文章链接，逐篇抓正文

通用能力
  · 自动识别内容类型：百科 / 文库 / 新闻 / 技术文章 / 论文 / 小说 / 未知
  · HTTP 连接复用（keep-alive）+ 多线程 + 429 自适应限速
  · 代理：直连 / 系统代理 / HTTP 代理 / SOCKS5 代理
  · 选书关键词：只保留标题/摘要/正文命中关键词的条目
  · 提炼热词：统计正文高频词
  · 正文去噪：导航、广告、推荐位、脚注、版权声明一并剔除
  · 输出 UTF-8(BOM) 的 txt，记事本双击可读

依赖：仅标准库。运行：python ContentGrabber.py
自检：python ContentGrabber.py --selftest
"""

import os
import re
import sys
import io
import tempfile
import json
import html
import time
import gzip
import zlib
import math
import socket
import struct
import random
import hashlib
import threading
import queue
from collections import deque
import urllib.parse
import http.client
import ssl
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed

import tkinter as tk
from tkinter import ttk, filedialog, messagebox, scrolledtext

APP_NAME = '批量内容抓取器'
APP_VER = '2.0'
UA = ('Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 '
      '(KHTML, like Gecko) Chrome/126.0.0.0 Safari/537.36')
HERE = os.path.dirname(os.path.abspath(sys.argv[0] if getattr(sys, 'frozen', False) else __file__))
CFG_PATH = os.path.join(HERE, 'config.json')
SSL_CTX = ssl.create_default_context()


# ══════════════════════════════════════════════════════════════════
# 零、可写目录探测（打包成 exe 后程序目录常常不可写）
# ══════════════════════════════════════════════════════════════════
def user_docs_dir():
    home = os.path.expanduser('~')
    for name in ('Documents', '文档', 'My Documents'):
        d = os.path.join(home, name)
        if os.path.isdir(d):
            return d
    return home


def is_writable(path):
    try:
        os.makedirs(path, exist_ok=True)
        probe = os.path.join(path, '.write_probe_%d' % os.getpid())
        with io.open(probe, 'w', encoding='utf-8') as f:
            f.write('ok')
        os.remove(probe)
        return True
    except Exception:
        return False


def ensure_outdir(preferred=''):
    """返回一个确定可写的输出目录；都不行就用系统临时目录"""
    cands = []
    if preferred:
        cands.append(preferred)
    cands += [os.path.join(user_docs_dir(), '抓取输出'),
              os.path.join(os.path.expanduser('~'), '抓取输出'),
              os.path.join(HERE, '输出'),
              os.path.join(tempfile.gettempdir(), '抓取输出')]
    for c in cands:
        if c and is_writable(c):
            return c
    return tempfile.gettempdir()


def cfg_path():
    """配置写到程序目录；目录不可写就放用户文档"""
    p = os.path.join(HERE, 'config.json')
    if is_writable(HERE):
        return p
    return os.path.join(user_docs_dir(), 'content_grabber_config.json')


def open_folder(path):
    """只用 ShellExecute（os.startfile）打开目录。

    不附带 explorer.exe / cmd start 之类的子进程兜底：本程序可能运行在受限令牌或作业对象里，
    再去 spawn explorer.exe 会直接报 0xc0000142（DLL 初始化失败）并弹系统错误框，
    比打不开更难看。失败就把路径复制到剪贴板，让用户自己粘。
    """
    try:
        os.startfile(path)
        return ''
    except Exception as exc:
        return str(exc)


# ══════════════════════════════════════════════════════════════════
# 一、代理
# ══════════════════════════════════════════════════════════════════
def read_system_proxy():
    """读取 Windows 系统代理设置（WinINET）。返回 (kind, host, port) 或 None"""
    if os.name != 'nt':
        return None
    try:
        import winreg
        key = winreg.OpenKey(winreg.HKEY_CURRENT_USER,
                             r'Software\Microsoft\Windows\CurrentVersion\Internet Settings')
        enable, _ = winreg.QueryValueEx(key, 'ProxyEnable')
        if not enable:
            return None
        server, _ = winreg.QueryValueEx(key, 'ProxyServer')
    except Exception:
        return None
    server = (server or '').strip()
    if not server:
        return None
    # 形如 "127.0.0.1:7890" 或 "http=127.0.0.1:7890;https=127.0.0.1:7890"
    if '=' in server:
        parts = dict(p.split('=', 1) for p in server.split(';') if '=' in p)
        server = parts.get('https') or parts.get('http') or list(parts.values())[0]
    server = server.strip()
    if '://' in server:
        u = urllib.parse.urlsplit(server)
        return ('socks5' if 'socks' in u.scheme else 'http', u.hostname, u.port or 1080)
    host, _, port = server.rpartition(':')
    if not host:
        host, port = server, '8080'
    try:
        return ('http', host.strip('[]'), int(port))
    except Exception:
        return None


def parse_proxy(kind, spec):
    """kind: none|system|http|socks5 ；spec: host:port 或 URL"""
    if kind == 'none' or not kind:
        return None
    if kind == 'system':
        sp = read_system_proxy()
        if not sp:
            return None
        return {'kind': sp[0], 'host': sp[1], 'port': sp[2], 'user': None, 'pwd': None}
    spec = (spec or '').strip()
    if not spec:
        return None
    user = pwd = None
    if '://' in spec:
        u = urllib.parse.urlsplit(spec)
        if kind == 'http' and u.scheme.startswith('socks'):
            kind = 'socks5'
        host, port = u.hostname, u.port
        user, pwd = u.username, u.password
    else:
        host, _, p = spec.rpartition(':')
        if not host:
            host, p = spec, ''
        port = int(p) if p.isdigit() else (1080 if kind == 'socks5' else 8080)
    if not host:
        return None
    return {'kind': kind, 'host': host, 'port': port or
            (1080 if kind == 'socks5' else 8080), 'user': user, 'pwd': pwd}


def _recv_exact(sock, n):
    buf = b''
    while len(buf) < n:
        chunk = sock.recv(n - len(buf))
        if not chunk:
            raise OSError('SOCKS5 连接被对端关闭')
        buf += chunk
    return buf


class SocksHTTPSConnection(http.client.HTTPSConnection):
    """通过 SOCKS5 代理建立到目标站点的 TLS 连接"""

    def __init__(self, host, port=443, *, proxy, timeout=20, context=None):
        super().__init__(host, port, timeout=timeout, context=context or SSL_CTX)
        self._proxy = proxy

    def connect(self):
        px = self._proxy
        sock = socket.create_connection((px['host'], px['port']), self.timeout)
        sock.settimeout(self.timeout)
        try:
            use_auth = bool(px.get('user'))
            sock.sendall(b'\x05' + (b'\x02' if use_auth else b'\x01') +
                         (b'\x02\x00' if use_auth else b'\x00'))
            ver, method = _recv_exact(sock, 2)
            if method == 0x02:
                u = (px.get('user') or '').encode()
                p = (px.get('pwd') or '').encode()
                sock.sendall(b'\x01' + bytes([len(u)]) + u + bytes([len(p)]) + p)
                _, status = _recv_exact(sock, 2)
                if status != 0:
                    raise OSError('SOCKS5 用户名/密码被拒')
            elif method != 0x00:
                raise OSError('SOCKS5 代理不接受当前认证方式')
            host_b = self.host.encode('idna')
            sock.sendall(b'\x05\x01\x00\x03' + bytes([len(host_b)]) + host_b +
                         struct.pack('>H', self.port))
            rep = _recv_exact(sock, 4)
            if rep[1] != 0x00:
                raise OSError('SOCKS5 连接目标失败，错误码 %d' % rep[1])
            atyp = rep[3]
            if atyp == 0x01:
                _recv_exact(sock, 4 + 2)
            elif atyp == 0x03:
                ln = _recv_exact(sock, 1)[0]
                _recv_exact(sock, ln + 2)
            else:
                _recv_exact(sock, 16 + 2)
            self.sock = self._context.wrap_socket(sock, server_hostname=self.host)
        except Exception:
            try:
                sock.close()
            except Exception:
                pass
            raise


# ══════════════════════════════════════════════════════════════════
# 二、网络层（keep-alive 连接池）
# ══════════════════════════════════════════════════════════════════
class Fetcher:
    """线程本地连接复用：每线程一条长连接，避免每次请求重新握手"""

    class RateLimited(Exception):
        pass

    def __init__(self, timeout=20, retries=3, proxy_kind='none', proxy_spec='',
                 cache_dir=None, log=None, delay=0.0, rate=4.0, ua=UA, insecure=True):
        self.timeout = timeout
        self.retries = max(1, retries)
        self.ua = ua or UA
        self._ctx = ssl._create_unverified_context() if insecure else SSL_CTX
        self.proxy = parse_proxy(proxy_kind, proxy_spec)
        self.cache_dir = cache_dir
        self.log = log or (lambda *a, **k: None)
        self.delay = delay
        self.rate_cap = max(0.8, float(rate or 4.0))
        self.rate = min(1.3, self.rate_cap)      # 实测该站 ~1/s 稳定，跑顺了再试探上限
        self._tl = threading.local()
        self._lock = threading.Lock()
        self._rl_lock = threading.Lock()
        self._next_slot = 0.0
        self._cool_until = 0.0
        self.ok_streak = 0
        self.n_429 = 0
        self.fetched = 0
        self.last_error = None
        if cache_dir:
            os.makedirs(cache_dir, exist_ok=True)

    # -------- 全局限速（等间隔出队，避免 429） --------
    def _wait_slot(self):
        with self._rl_lock:
            now = time.time()
            slot = max(now, self._next_slot, self._cool_until)
            self._next_slot = slot + 1.0 / self.rate
            wait = slot - now
        if wait > 0:
            time.sleep(min(wait, 10.0))

    def _cool(self, secs):
        with self._rl_lock:
            self._cool_until = max(self._cool_until, time.time() + secs)

    def _on_429(self):
        """遇到限速：立刻降速并冷却，之后逐步恢复（AIMD）"""
        with self._rl_lock:
            self.n_429 += 1
            self.ok_streak = 0
            old = self.rate
            self.rate = max(0.5, self.rate * 0.7)
            self._cool_until = max(self._cool_until, time.time() + 2.0)
        if old - self.rate > 0.25:
            self.log('warn', '被限速，自动降到 %.1f 请求/秒（累计 429 %d 次）' %
                     (self.rate, self.n_429))

    def _on_ok(self):
        with self._rl_lock:
            self.ok_streak += 1
            if self.ok_streak >= 10 and self.rate < self.rate_cap:
                self.rate = min(self.rate_cap, self.rate + 0.05)
                self.ok_streak = 0

    # -------- 连接管理 --------
    def _drop(self):
        conn = getattr(self._tl, 'conn', None)
        if conn is not None:
            try:
                conn.close()
            except Exception:
                pass
        self._tl.conn = None
        self._tl.host = None

    def _conn_for(self, host, port, scheme):
        conn = getattr(self._tl, 'conn', None)
        if conn is not None and getattr(self._tl, 'host', None) == host \
                and getattr(self._tl, 'port', None) == port and conn.sock is not None:
            return conn
        self._drop()
        if not self.proxy:
            if scheme == 'http':
                conn = http.client.HTTPConnection(host, port, timeout=self.timeout)
            else:
                conn = http.client.HTTPSConnection(host, port, timeout=self.timeout,
                                                   context=self._ctx)
        elif self.proxy['kind'] == 'socks5':
            conn = SocksHTTPSConnection(host, port, proxy=self.proxy,
                                        timeout=self.timeout, context=self._ctx)
        else:  # HTTP 代理：CONNECT 隧道
            ph, pp = self.proxy['host'], self.proxy['port']
            if scheme == 'http':
                conn = http.client.HTTPConnection(ph, pp, timeout=self.timeout)
            else:
                conn = http.client.HTTPSConnection(ph, pp, timeout=self.timeout,
                                                   context=self._ctx)
                conn.set_tunnel(host, port)
                if self.proxy.get('user'):
                    import base64
                    token = base64.b64encode(
                        ('%s:%s' % (self.proxy['user'], self.proxy.get('pwd') or ''))
                        .encode()).decode()
                    conn._tunnel_headers = {'Proxy-Authorization': 'Basic ' + token}
        self._tl.conn, self._tl.host, self._tl.port = conn, host, port
        return conn

    # -------- 缓存 --------
    def _cache_file(self, url):
        return os.path.join(self.cache_dir, hashlib.md5(url.encode('utf-8')).hexdigest() + '.html')

    # -------- 取页面 --------
    def get(self, url):
        if self.cache_dir:
            cf = self._cache_file(url)
            if os.path.exists(cf):
                try:
                    s = io.open(cf, encoding='utf-8').read()
                    if len(s) > 400:
                        return s
                except Exception:
                    pass
        hard_fail = 0
        attempts = 0
        while hard_fail < self.retries and attempts < self.retries + 15:
            attempts += 1
            try:
                self._wait_slot()
                text = self._fetch(url, 3)
                if len(text) < 32:
                    raise ValueError('响应过短')
                with self._lock:
                    self.fetched += 1
                self._on_ok()
                if self.cache_dir:
                    try:
                        io.open(self._cache_file(url), 'w', encoding='utf-8').write(text)
                    except Exception:
                        pass
                if self.delay:
                    time.sleep(self.delay)
                return text
            except Fetcher.RateLimited:
                self._drop()
                self._on_429()          # 限速不算硬失败，只降速等待
            except Exception as exc:
                self.last_error = exc
                self._drop()
                hard_fail += 1
                if hard_fail < self.retries:
                    time.sleep(0.35 + hard_fail * 0.7 + random.random() * 0.3)
        self.log('warn', '抓取失败：%s（%s）' % (url, self.last_error))
        return ''

    def get_binary(self, url):
        """下载图片等二进制资源，失败返回 b''"""
        for attempt in range(2):
            try:
                self._wait_slot()
                u = urllib.parse.urlsplit(url)
                host = u.hostname
                scheme = u.scheme or 'https'
                port = u.port or (443 if scheme == 'https' else 80)
                path = (u.path or '/') + (('?' + u.query) if u.query else '')
                if self.proxy and self.proxy['kind'] == 'http' and scheme == 'http':
                    path = '%s://%s%s' % (scheme, host, path)
                path = urllib.parse.quote(path, safe="/?=&:+,;@!$'()*~-._%")
                conn = self._conn_for(host, port, scheme)
                conn.request('GET', path, headers={
                    'Host': host,
                    'User-Agent': self.ua,
                    'Accept': 'image/avif,image/webp,image/*,*/*;q=0.8',
                    'Referer': '%s://%s/' % (scheme, host),
                    'Connection': 'keep-alive',
                })
                resp = conn.getresponse()
                data = resp.read()
                status = resp.status
                loc = resp.getheader('Location')
                if status in (301, 302, 303, 307, 308) and loc:
                    return self.get_binary(urllib.parse.urljoin(url, loc))
                if status >= 400:
                    raise IOError('HTTP %d' % status)
                self._on_ok()
                return data
            except Exception as exc:
                self.last_error = exc
                self._drop()
                time.sleep(0.3 + attempt * 0.5)
        return b''

    def _fetch(self, url, redirects):
        u = urllib.parse.urlsplit(url)
        host = u.hostname
        scheme = u.scheme or 'https'
        port = u.port or (443 if scheme == 'https' else 80)
        path = (u.path or '/') + (('?' + u.query) if u.query else '')
        if self.proxy and self.proxy['kind'] == 'http' and scheme == 'http':
            path = '%s://%s%s' % (scheme, host, path)   # 明文代理要用绝对地址
        path = urllib.parse.quote(path, safe="/?=&:+,;@!$'()*~-._%")
        conn = self._conn_for(host, port, scheme)
        headers = {
            'Host': host,
            'User-Agent': self.ua,
            'Accept': 'text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8',
            'Accept-Language': 'zh-CN,zh;q=0.9,en;q=0.8',
            'Accept-Encoding': 'gzip',
            'Referer': '%s://%s/' % (scheme, host),
            'Connection': 'keep-alive',
        }
        try:
            conn.request('GET', path, headers=headers)
            resp = conn.getresponse()
            raw = resp.read()
            status = resp.status
            enc = (resp.getheader('Content-Encoding') or '').lower()
            loc = resp.getheader('Location')
        except (http.client.HTTPException, OSError):
            self._drop()
            raise
        if status in (301, 302, 303, 307, 308) and loc and redirects > 0:
            return self._fetch(urllib.parse.urljoin(url, loc), redirects - 1)
        if status == 429:
            raise Fetcher.RateLimited('HTTP 429')
        if status >= 400:
            raise http.client.HTTPException('HTTP %d' % status)
        if 'gzip' in enc:
            raw = gzip.decompress(raw)
        elif 'deflate' in enc:
            raw = zlib.decompress(raw)
        return raw.decode('utf-8', 'replace')


# ══════════════════════════════════════════════════════════════════
# 三、HTML 解析
# ══════════════════════════════════════════════════════════════════
TAG_RE = re.compile(r'<[^>]+>')
WS_RE = re.compile(r'[ \t\u00a0\u3000]+')


def strip_tags(s):
    s = re.sub(r'<br\s*/?>', '\n', s, flags=re.I)
    s = TAG_RE.sub('', s)
    s = html.unescape(s)
    return WS_RE.sub(' ', s).replace('\r', '').strip()


def div_block(page, start):
    depth = 0
    i = start
    pat = re.compile(r'<div\b|</div>', re.I)
    while True:
        m = pat.search(page, i)
        if not m:
            return page[start:]
        if m.group(0).lower() == '</div>':
            depth -= 1
            if depth <= 0:
                return page[start:m.end()]
        else:
            depth += 1
        i = m.end()


def page_url(url, n):
    """把列表页地址推导成第 n 页，覆盖常见分页写法"""
    if n <= 1 or not url:
        return url
    u = url.rstrip('/')
    # ① 旧版结构：/fictions/tag-9/2.html
    m = re.match(r'^(.*?/fictions(?:/[a-z0-9\-]+(?:/[a-z0-9\-]+)?)?)(?:/\d+)?\.html$', url, re.I)
    if m:
        return '%s/%d.html' % (m.group(1), n)
    # ② 已是 /page/N（WordPress 最常见）
    if re.search(r'/page/\d+/?$', u, re.I):
        return re.sub(r'/page/\d+/?$', '/page/%d' % n, u, flags=re.I)
    # ③ 已是 ?page= / ?paged= / ?p=
    sp = urllib.parse.urlsplit(url)
    if sp.query and re.search(r'(?:^|&)(?:page|paged|p)=\d+', sp.query, re.I):
        q = re.sub(r'((?:^|&)(?:page|paged|p)=)\d+',
                   lambda m: m.group(1) + str(n), sp.query, flags=re.I)
        return urllib.parse.urlunsplit((sp.scheme, sp.netloc, sp.path, q, ''))
    # ④ 已是 xxx_2.html / xxx-2.html / xxx2.html
    m = re.match(r'^(.*?)([_-]?)(\d+)(\.(?:html?|php|aspx?|shtml))$', u, re.I)
    if m and len(m.group(1)) >= 8:
        return '%s%s%d%s' % (m.group(1), m.group(2), n, m.group(4))
    # ⑤ 兜底：WordPress 风格 /page/n
    return '%s/page/%d' % (u, n)


class Pager:
    """分页解析：先按规则猜，再从页面里的页码链接纠正"""

    def __init__(self, entry):
        self.entry = entry
        self.known = {1: entry}
        self.max_seen = 1

    def url_for(self, n):
        return self.known.get(n) or page_url(self.entry, n)

    def learn(self, html, base, cur):
        """从当前页抓页码链接与「下一页」，覆盖规则猜错的情况"""
        try:
            for href, text in iter_links(html):
                t = text.strip()
                if t.isdigit():
                    n = int(t)
                    if 1 <= n <= 5000:
                        full = urllib.parse.urljoin(base, href)
                        if same_site(full, base):
                            self.known.setdefault(n, full)
                            self.max_seen = max(self.max_seen, n)
                elif t in ('下一页', '下页', '下一页 »', '后一页', 'Next', 'next', '›', '»', '>'):
                    full = urllib.parse.urljoin(base, href)
                    if same_site(full, base):
                        self.known.setdefault(cur + 1, full)
        except Exception:
            pass


# ── 属性解析：兼容 href="x" / href='x' / href=x 三种写法 ────────────
ATTR_HREF_RE = re.compile(
    r'''href\s*=\s*(?:"([^"]*)"|'([^']*)'|([^\s>"'=<>`]+))''', re.I)
ATTR_SRC_RE = re.compile(
    r'''(?:data-src|data-original|data-lazy-src|data-echo|src)\s*=\s*'''
    r'''(?:"([^"]*)"|'([^']*)'|([^\s>"'=<>`]+))''', re.I)
ATTR_CLASS_RE = re.compile(
    r'''class\s*=\s*(?:"([^"]*)"|'([^']*)'|([^\s>"'=<>`]+))''', re.I)
TAG_A_RE = re.compile(r'<a\b([^>]*)>(.*?)</a>', re.S | re.I)


def _attr_value(m):
    return (m.group(1) or m.group(2) or m.group(3) or '').strip()


def iter_links(html):
    """遍历页面所有链接，返回 (href, 文本)；三种引号写法通吃"""
    for m in TAG_A_RE.finditer(html or ''):
        hm = ATTR_HREF_RE.search(m.group(1))
        if not hm:
            continue
        yield _attr_value(hm), strip_tags(m.group(2))


def has_class(html, words):
    """页面上有没有 class/id 含这些词的元素"""
    for m in ATTR_CLASS_RE.finditer(html or ''):
        val = _attr_value(m).lower()
        if any(w in val for w in words):
            return True
    return False


NAV_WORDS = re.compile(
    r'^(?:首页|主页|目录|上一页|下一页|上一章|下一章|加入书签|推荐|排行|书架|登录|注册|'
    r'搜索|返回|更多|全部|分类|排行榜|设为首页|手机版|下载|评论|举报)$')
CHAPTER_TEXT = re.compile(
    r'第\s*[0-9零一二三四五六七八九十百千两]{1,8}\s*[章节節回卷篇話话幕集]|'
    r'Chapter\s*\d+|^\s*\d{1,4}\s*[.、:：]', re.I)


def root_domain(host):
    parts = [x for x in (host or '').lower().split(':')[0].split('.') if x]
    return '.'.join(parts[-2:]) if len(parts) >= 2 else (host or '')


def same_site(a, b):
    """同主机或同主域：www.x.com 与 blog.x.com 算同一站"""
    ha = urllib.parse.urlsplit(a or '').netloc.lower().split(':')[0]
    hb = urllib.parse.urlsplit(b or '').netloc.lower().split(':')[0]
    if not ha or not hb:
        return False
    return ha == hb or root_domain(ha) == root_domain(hb)


def generic_list_links(html, base=''):
    """通用「书/文章」列表提取：同域、去掉导航、去重、保持顺序"""
    out, seen = [], set()
    host = urllib.parse.urlsplit(base).netloc.lower()
    for href, name in iter_links(html):
        name = name.strip()
        if not name or len(name) < 3 or len(name) > 60:
            continue
        if NAV_WORDS.match(name):
            continue
        if any(k in name for k in ('登录', '注册', '排行榜', '设为首页', '手机版')):
            continue
        if re.match(r'^(?:分类|栏目|标签|更多|全部|第\s*\d+\s*页|上一页|下一页)', name):
            continue
        if href.startswith(('javascript:', '#', 'mailto:')):
            continue
        full = urllib.parse.urljoin(base, href)
        u = urllib.parse.urlsplit(full)
        if host and not same_site(full, base):
            continue
        if re.search(r'\.(?:jpe?g|png|gif|css|js|pdf|zip|rar|mp3|mp4)$', u.path, re.I):
            continue
        if len(u.path.strip('/')) < 3:
            continue
        key = full.split('#')[0]
        if key in seen:
            continue
        seen.add(key)
        out.append((key, name))
    # 条目型链接（URL 带数字 ID）优先：分类/栏目链接通常没有 ID，会被挤掉
    ids = [x for x in out
           if re.search(r'/\d{2,}(?:[/\-.]|$)', x[0])
           or re.search(r'/(?:article|post|archives?|p|story|novel)/\d', x[0])]
    if len(ids) >= 5:
        return ids
    return out


def generic_chapter_links(html, base=''):
    """通用「章节目录」提取

    判据只有两类：
      ① 页面里存在 ≥3 条「第N章/节/回/卷」这种链接 → 就是目录
      ② 目录容器里链接很多、标题都很短，且整页正文很少 → 纯目录页
    首页/分类页通常两条都不满足，于是会继续往下走，不会被误当目录。
    """
    def links(scope):
        res, seen = [], set()
        for href, name in iter_links(scope):
            name = name.strip()
            if not name or len(name) > 60 or NAV_WORDS.match(name):
                continue
            if href.startswith(('javascript:', '#')):
                continue
            full = urllib.parse.urljoin(base, href)
            if full in seen:
                continue
            seen.add(full)
            res.append((full, name))
        return res

    typed = [(u, n) for u, n in links(html) if CHAPTER_TEXT.search(n)]
    if len(typed) >= 3:
        return typed

    block = ''
    for pat in (r'<div[^>]*(?:id|class)\s*=\s*(?:"[^"]*(?:list|chapter|mulu|dir|volume|catalog)[^"]*"'
                r"|'[^']*(?:list|chapter|mulu|dir|volume|catalog)[^']*'"
                r'|[^\s>"\']*(?:list|chapter|mulu|dir|volume|catalog)[^\s>"\']*)'
                r'[^>]*>(.*?)</div>',
                r'<(?:dl|ul|ol)[^>]*>(.*?)</(?:dl|ul|ol)>'):
        for m in re.finditer(pat, html or '', re.S | re.I):
            if len(m.group(1)) > 200:
                block = m.group(1)
                break
        if block:
            break
    if block:
        inner = links(block)
        pure = _text_len(strip_tags(LINK_TEXT.sub('', html or '')))
        avg_len = (sum(len(n) for _u, n in inner) / len(inner)) if inner else 999
        all_cnt = len(links(html))
        # 目录容器的链接要占页面绝大多数，否则它只是首页里的一块推荐位
        if len(inner) >= 8 and pure < 600 and avg_len <= 16 \
                and len(inner) >= 0.6 * max(1, all_cnt):
            return inner
    return []


def page_title(html, prefer_doc_title=False):
    """从页面取标题

    prefer_doc_title=True 时优先 <title>/<h1>（索引页/分类页用），
    否则优先 og:title（文章页用它才准）。
    """
    if not prefer_doc_title:
        m = re.search(r'<meta[^>]+property=["\']og:title["\'][^>]*content=["\']([^"\']+)["\']',
                      html or '', re.I)
        if m:
            t = html_unescape(m.group(1)).strip()
            doc = re.search(r'<title>(.*?)</title>', html or '', re.S | re.I)
            if doc:
                site = strip_tags(doc.group(1)).strip()
                for sep in ('-', '—', '|', '_', '·'):
                    if site and t.endswith(sep + site):
                        t = t[:-len(sep + site)].strip()
                        break
            if 2 <= len(t) <= 120:
                return t[:100]
    for pat in (r'class=["\'][^"\']*(?:post-title|entry-title|article-title|post_title|article_title)["\'][^>]*>(.*?)</',
                r'<h1[^>]*>(.*?)</h1>'):
        m = re.search(pat, html or '', re.S | re.I)
        if m:
            t = strip_tags(m.group(1)).strip()
            if 2 <= len(t) <= 120:
                return t[:100]
    m = re.search(r'<h1[^>]*>(.*?)</h1>', html or '', re.S | re.I)
    if m:
        t = strip_tags(m.group(1)).strip()
        if 2 <= len(t) <= 80:
            return t
    m = re.search(r'<title>(.*?)</title>', html or '', re.S | re.I)
    if m:
        t = strip_tags(m.group(1)).strip()
        t = re.split(r'\s[|_\-–—]\s', t)[0].strip() or t
        return t[:80]
    return ''


def count_cards(html):
    """统计「同一个 class 的容器重复出现且各自含链接」的次数（卡片式列表）"""
    classes = re.findall(r'<div[^>]+class=["\']([^"\' ]+)["\']', html or '')
    if not classes:
        return 0
    from collections import Counter
    best = 0
    for cls, n in Counter(classes).most_common(8):
        if n < 4 or cls in ('row', 'clear', 'clearfix', 'container', 'wrapper', 'content'):
            continue
        blocks = re.findall(
            r'<div[^>]+class=["\'][^"\']*\b%s\b[^"\']*["\'][^>]*>(.*?)</div>' % re.escape(cls),
            html or '', re.S)
        hit = sum(1 for b in blocks if '<a ' in b or '<a>' in b)
        if hit >= 4:
            best = max(best, hit)
    return best


def classify_page(html, url=''):
    """判断一个页面属于哪一类：列表页 / 目录页 / 单篇正文 / 其他

    返回 (kind, 中文名, 依据, 统计字典)
      kind ∈ 'list' | 'toc' | 'article' | 'other'
    """
    html = html or ''
    stats = {}
    chaps = generic_chapter_links(html, url)
    stats['chapters'] = len(chaps)
    n_links = len(re.findall(r'<a\s[^>]*href=', html, re.I))
    stats['links'] = n_links
    head_links = len(re.findall(r'<h[1-4][^>]*>\s*<a[^>]+href=', html, re.I))
    stats['head_links'] = head_links
    li_links = len(re.findall(r'<li[^>]*>\s*<a[^>]+href=', html, re.I))
    stats['li_links'] = li_links
    cards = count_cards(html)
    stats['cards'] = cards
    pure = _text_len(strip_tags(LINK_TEXT.sub('', html)))
    total = _text_len(strip_tags(html))
    stats['pure'] = pure
    stats['ratio'] = round(pure / max(1, total), 2)
    paras = len(re.findall(r'<p[ >]', html, re.I))
    stats['paragraphs'] = paras
    has_article = bool(re.search(r'<(article|main)[ >]', html, re.I))
    stats['article_tag'] = has_article
    # 主正文容器：它自身有多「纯」，决定是不是一篇文章
    try:
        main_box = extract_main_html(html)
        main_pure = _text_len(strip_tags(LINK_TEXT.sub('', main_box)))
        main_all = _text_len(strip_tags(main_box))
        main_ratio = main_pure / max(1, main_all)
    except Exception:
        main_pure, main_ratio = 0, 0.0
    stats['main_pure'] = main_pure
    stats['main_ratio'] = round(main_ratio, 2)

    # ① 目录页：章节型链接占主导
    if stats['chapters'] >= 5 and (stats['chapters'] >= 0.25 * max(1, n_links)
                                   or re.search(r'(?:id|class)=["\'][^"\']*(?:list|chapter|catalog)[^"\']*["\']', html, re.I)):
        return 'toc', '目录页', '章节链接 %d 条' % stats['chapters'], stats
    if stats['chapters'] >= 3 and stats['pure'] < 800:
        return 'toc', '目录页', '章节链接 %d 条 + 正文少' % stats['chapters'], stats

    # ② 列表页：一堆标题各带链接，或「标题+卡片」同时出现
    if head_links >= 8 or (head_links >= 3 and cards >= 4):
        return 'list', '列表页', '标题带链接 %d 个、卡片 %d 个' % (head_links, cards), stats
    # ③ 正文集中在单一容器里 —— 这是「一篇文章」最强的信号（文档站/博客都适用）
    if main_ratio >= 0.6 and main_pure >= 700:
        return 'article', '单篇', '正文容器 %d 字、纯净度 %.0f%%' % (main_pure, main_ratio * 100), stats

    # ②b 列表项带链接（维基分类页、目录型 UL）
    if li_links >= 12 and stats['pure'] < 3000:
        return 'list', '列表页', '列表项带链接 %d 个' % li_links, stats

    # ④ 列表页弱信号：链接远多于正文
    if n_links >= 40 and stats['ratio'] < 0.45:
        return 'list', '列表页', '链接 %d 条、正文占比 %.0f%%' % (n_links, stats['ratio'] * 100), stats

    # ⑤ 单篇：正文占比高、段落多
    if re.search(r'class=["\'][^"\']*abstract[^"\']*["\']', html, re.I) and pure >= 120:
        return 'article', '单篇', '摘要块 + %d 字' % pure, stats
    if pure >= 600 and stats['ratio'] >= 0.5 and n_links <= 120:
        return 'article', '单篇', '正文 %d 字、占比 %.0f%%' % (pure, stats['ratio'] * 100), stats
    if has_article and paras >= 6 and n_links <= 120:
        return 'article', '单篇', 'article/main 容器 + %d 段' % paras, stats

    if pure >= 200:
        return 'article', '单篇', '正文 %d 字（弱信号）' % pure, stats
    return 'other', '未知', '正文 %d 字、链接 %d 条' % (pure, n_links), stats


def looks_like_index(html):
    """列表页特征：多个标题（h1~h4）各自带一个链接

    Blogger / WordPress 的分类页、标签页、搜索页都是这种结构，
    正文看着不少（每篇都带摘要），但本质是索引，不是一篇文章。
    """
    heads = len(re.findall(r'<h[1-4][^>]*>\s*<a[^>]+href=', html or '', re.I))
    if heads >= 3:
        return True
    # 同 class 容器重复出现且各自含链接（卡片式列表）
    classes = re.findall(r'<div[^>]+class=["\']([^"\' ]+)["\']', html or '')
    if classes:
        from collections import Counter
        for cls, n in Counter(classes).most_common(6):
            if n < 5:
                continue
            blocks = re.findall(
                r'<div[^>]+class=["\'][^"\']*\b%s\b[^"\']*["\'][^>]*>(.*?)</div>' % re.escape(cls),
                html or '', re.S)
            if blocks and sum(1 for b in blocks if '<a ' in b) >= 5:
                return True
    return False


def parse_list_items(page):
    items = []
    for m in re.finditer(r'<div class="item[^"]*fiction[^"]*"><a href="(/fiction/[^"]+)"'
                         r'(?:\s+title="([^"]*)")?', page):
        items.append((m.group(1), m.group(2) or ''))
    if not items:
        for m in re.finditer(r'href="(/fiction/id-[^"]+\.html)"[^>]*title="([^"]*)"', page):
            items.append((m.group(1), m.group(2)))
    seen, out = set(), []
    for u, t in items:
        if u in seen:
            continue
        seen.add(u)
        out.append((u, t))
    return out


def parse_overview(page, url):
    m = re.search(r'class="fiction-overview-info-item title">(.*?)</div>', page, re.S)
    title = strip_tags(m.group(1)) if m else ''
    if not title:
        m = re.search(r'<title>(.*?)</title>', page, re.S)
        title = strip_tags(m.group(1)) if m else ''
        # 去掉「标题 | 站点名」「标题 - 站点名」这类后缀（中英繁简通吃）
        title = re.split(r'\s+[|｜]\s+|\s+[-–—]\s+|\s*[|｜]\s*', title)[0].strip()

    author = ''
    m = re.search(r'class="fiction-overview-info-item tags">\s*作者[：:]?\s*(.*?)</div>', page, re.S)
    if m:
        author = strip_tags(m.group(1)).lstrip('：:').strip()
    if not author:
        m = re.search(r'aria-label="[^"]*》\s*作者[：:]\s*([^"]+)"', page)
        if m:
            author = strip_tags(m.group(1)).strip()

    tags = [strip_tags(x) for x in re.findall(r'<div class="tag">(.*?)</div>', page, re.S)]
    tags = [x for x in tags if x and x not in (author, '作者')]

    intro = ''
    mi = re.search(r'class="fiction-overview-brief">(.*?)</div>', page, re.S)
    if mi:
        intro = strip_tags(mi.group(1))
        intro = re.sub(r'^导读[：:]?\s*', '', intro)

    chapters, seen = [], set()
    for m in re.finditer(r'href="(/fiction/[^"]+\.html)">\s*<div class="chapter-item">(.*?)</div>',
                         page, re.S):
        u, name = m.group(1), strip_tags(m.group(2))
        if u in seen:
            continue
        seen.add(u)
        chapters.append((u, name))

    return {'url': url, 'title': title, 'author': author or '佚名',
            'tags': tags, 'chapters': chapters, 'intro': intro}


def parse_chapter(page):
    m = re.search(r'<div class="fiction-body">', page)
    if not m:
        m = re.search(r'<div[^>]+class="[^"]*fiction-body[^"]*"[^>]*>', page)
    if not m:
        return '', []
    seg = div_block(page, m.start())
    cm = re.search(r'class="chapter-title">\s*(.*?)\s*</div>', page, re.S)
    ctitle = strip_tags(cm.group(1)) if cm else ''
    ps = re.findall(r'<p[^>]*>(.*?)</p>', seg, re.S)
    return ctitle, ps


# ══════════════════════════════════════════════════════════════════
# 四、广告清洗
# ══════════════════════════════════════════════════════════════════
class AdFilter:
    STRONG = re.compile(
        r'https?://|www\.|\b[\w-]+\.(?:com|net|org|me|cc|xyz|top|vip|io|info|co|la)\b|'
        r'小说网|笔趣阁|请记住本站|最新网址|永久网址|本章由|本章节由|'
        r'推广：|广告：|加群|Telegram|电报群|无弹窗|首发本站|本站首发|'
        r'收藏本站|记住本站|打开APP|下载APP|手机版阅读',
        re.I)
    BRACKET = re.compile(r'[（(][^（()）]{0,140}?'
                         r'(?:https?://|www\.|小说网|\.me|\.com|\.net)'
                         r'[^（()）]{0,140}?[）)]')
    URL = re.compile(r'https?://\S+|www\.\S+', re.I)
    TAIL = re.compile(r'(?:看[^，。！？\s]{0,10})?[^，。！？\s]{0,8}小说网[^，。！？\s]{0,24}[：:][^\s]{0,80}')
    LEFTOVER_LABEL = re.compile(
        r'(?:[A-Za-z0-9]{0,16}[\u4e00-\u9fff]{0,8}(?:书库|小说网|网站|网址|小说|阅读|网|站)[：:]?|'
        r'[\u4e00-\u9fff]{1,6}(?:小说网|书库)[：:]?)$')

    def __init__(self, extra_keywords=None, drop_repeat=True):
        kws = [k.strip() for k in re.split(r'[,，、;；\s]+', extra_keywords or '') if k.strip()]
        self.extra = re.compile('|'.join(re.escape(k) for k in kws), re.I) if kws else None
        self.drop_repeat = drop_repeat
        self.n_line = 0
        self.n_trim = 0
        self.n_kw = 0
        self.images = []          # 正文里出现的图片地址（按出现顺序，去重）
        self.samples = []
        self._lock = threading.Lock()

    IMG_SUB = re.compile(
        r'<img\b[^>]*?(?:data-src|data-original|data-lazy-src|data-echo|src)\s*=\s*'
        r'["\']([^"\']+)["\'][^>]*>', re.I)

    def _take_images(self, raw):
        """把段落里出现的图片摘出来，返回 IMG 占位标记行"""
        marks = []
        for m in self.IMG_SUB.finditer(raw):
            src = html.unescape(m.group(1)).strip()
            if not src or src.startswith('data:'):
                continue
            if re.search(r'\.(?:svg|gif)\b', src, re.I):     # 图标/动图不要
                continue
            with self._lock:
                if src in self.images:
                    continue
                if len(self.images) >= 80:
                    continue
                self.images.append(src)
            marks.append('[[IMG:%s]]' % src)
        return marks

    def clean(self, raw_p, quiet=False):
        # 已是图片占位（wiki / 文章模板产出），原样保留并登记
        head = (raw_p or '').strip()
        mm = IMG_MARK.match(head)
        if mm:
            src = mm.group(1)
            with self._lock:
                if src not in self.images and len(self.images) < 80:
                    self.images.append(src)
            return head
        marks = self._take_images(raw_p)
        s = re.sub(r'<script.*?</script>', '', raw_p, flags=re.S | re.I)
        s = re.sub(r'<style.*?</style>', '', s, flags=re.S | re.I)
        s = re.sub(r'<ins.*?</ins>', '', s, flags=re.S | re.I)
        s = re.sub(r'<iframe.*?</iframe>', '', s, flags=re.S | re.I)
        s = re.sub(r'<a\b[^>]*>(.*?)</a>', r'\1', s, flags=re.S | re.I)
        s = re.sub(r'<img[^>]*>', '', s, flags=re.I)
        t = strip_tags(s)
        tail = ('\n' + '\n'.join(marks)) if marks else ''
        if not t:
            return tail.strip()              # 纯图片段落

        prev = None
        while prev != t:
            prev = t
            t = self.BRACKET.sub('', t)
            t = self.URL.sub('', t)
            t = self.TAIL.sub('', t)
            t = re.sub(r'\s{2,}', ' ', t).strip()
        if not t:
            if not quiet:
                with self._lock:
                    self.n_line += 1
            return tail.strip()

        guard = 0
        while self.STRONG.search(t) and guard < 4:
            guard += 1
            m = self.STRONG.search(t)
            start, end = m.start(), m.end()
            left = self.LEFTOVER_LABEL.search(t[:start])
            if left:
                start = left.start()
            rest = (t[:start] + ' ' + t[end:]).strip()
            rest = re.sub(r'\s{2,}', ' ', rest)
            rest = re.sub(r'[：:]\s*$', '', rest).strip()
            if rest == t:
                break
            if not quiet:
                with self._lock:
                    self.n_trim += 1
                    if len(self.samples) < 40:
                        self.samples.append('尾巴切除：' + t[start:end + 30][:120])
            t = rest
        if not t:
            if not quiet:
                with self._lock:
                    self.n_line += 1
            return tail.strip()

        if self.extra and self.extra.search(t):
            if not quiet:
                with self._lock:
                    self.n_kw += 1
                    if len(self.samples) < 40:
                        self.samples.append('关键词剔除：' + t[:120])
            return ''

        if re.fullmatch(r'[\s（）()【】\[\]{}<>《》"\'“”‘’]+', t):
            if not quiet:
                with self._lock:
                    self.n_line += 1
            return tail.strip()
        return t + tail

    def repeat_killers(self, paragraphs, chapter_count):
        if not self.drop_repeat or chapter_count < 3:
            return set()
        cnt = Counter(p for p in paragraphs if 0 < len(p) <= 60)
        limit = max(4, int(chapter_count * 0.6))
        site_word = re.compile(r'网|站|书库|下载|APP|app|阅读|收藏|关注|搜索')
        kill = {p for p, c in cnt.items()
                if c >= limit and site_word.search(p) and not p.startswith('[[IMG:')}
        if kill:
            with self._lock:
                self.n_line += len(kill)
                for p in list(kill)[:10]:
                    if len(self.samples) < 40:
                        self.samples.append('重复句剔除（%d 次）：%s' % (cnt[p], p[:80]))
        return kill


# ══════════════════════════════════════════════════════════════════
# 五、中文关键词提取（无第三方分词库）
# ══════════════════════════════════════════════════════════════════
class KeywordExtractor:
    """基于 2~4 字 n-gram 词频的中文关键词提取

    ① 滑窗统计 2~4 字候选词频
    ② 过滤：首尾虚词、纯虚字拼凑、四字滑窗残渣
    ③ 覆盖剪枝（只比对「多一个字」的父子候选，O(k)），按 频次×长度^1.35 打分
    """

    STOP_HEAD = set('的了着过是在有和与就都也还很太不没我你他她它们这那哪个其所以')
    STOP_TAIL = set('的了着过是在有和与就都也还很太不没我你他她它们这那哪个其所以')
    # 全是这类字拼出来的词，基本是虚词组合而非关键词
    COMMON_CHARS = set('的了着过是在有和与就都也还很太不没呢吗吧啊呀哦嗯这那他她它们'
                       '个上下里中时来去说要做被把给对从到向一二三四五六七八九十'
                       '出过起住掉得地')
    STOP_WORDS = set("""
    什么 怎么 这样 那样 一个 一下 一点 一样 一些 一起 时候 现在 已经 还是 只是 但是 而且 然后
    起来 出来 过来 下去 进去 回来 知道 这个 那个 不是 可以 因为 所以 就是 还要 不要 没有
    我们 你们 他们 她们 咱们 自己 别人 这里 那里 真的 不会 应该 开始 看着 听到 感觉 觉得 以为
    突然 立刻 马上 终于 一直 好像 似乎 居然 竟然 果然 当然 虽然 然而 于是 不过 其实 甚至 只是
    两个 三个 一次 一天 一年 一半 一般 一边 一定 一切 只有 只能 还有 有些 有的 之后 之前 的话
    继续 随后 随即 一丝 一缕 一片 一身 一阵 一点 一种 再次 已然 依然 仍然 忽然 忽然 缓缓 顿时
    自然 感受 声音 家伙 口中 瞬间 目光 眼神 心里 心情 身体 表情 动作 事情 地方 东西 时间 内容
    男人 女人 时候 此刻 此时 一边 一股 一般 不少 不知 不过 不了 更是 也是 都是 就是 还是 只是
    一声 一手 一路 一眼 一句 一同 一口 一下 一阵 一出 传来 话语 里面 外面 前面 后面 上面 下面
    中间 身边 身上 面前 眼里 手里 房间 一眼 半天 好久 一会 好几 两个 几个 多少 有的 各种 任何
    """.split())

    def __init__(self, topn=30, min_freq=5, max_len=3):
        self.topn = topn
        self.min_freq = min_freq
        self.max_len = max(2, min(4, max_len))   # 默认 2~3 字；设 4 会混进滑窗残渣
        self.GLUE = set('的地得了着过')

    def extract(self, text, topn=None):
        topn = topn or self.topn
        segs = re.findall(r'[\u4e00-\u9fff]{2,}', text)
        total_cn = sum(len(s) for s in segs)
        if total_cn < 120:                       # 英文内容走英文分词
            return self._extract_en(text, topn)
        min_freq = max(2, min(self.min_freq, total_cn // 400))   # 短文自动放宽门槛
        cnt = Counter()                     # 全量 n-gram 计数（用于判断窗口是否成词）
        for seg in segs:
            L = len(seg)
            for n in range(2, self.max_len + 1):
                if L < n:
                    continue
                for i in range(L - n + 1):
                    cnt[seg[i:i + n]] += 1

        NOISE = set('啊呀噢哦嗯哈呜嗷嘿嘻呐唉哇嘛儿')
        cand = {}
        for w, c in cnt.items():
            if c < min_freq:
                continue
            if w[0] in self.STOP_HEAD or w[-1] in self.STOP_TAIL:
                continue
            if w in self.STOP_WORDS:
                continue
            if all(ch in NOISE for ch in w):            # 纯拟声/语气
                continue
            if all(ch in self.COMMON_CHARS for ch in w) and not (len(w) == 2 and w[0] == w[1]):
                continue                                # 纯虚字/数字拼凑（叠词除外）
            if len(w) > 2 and any(ch in self.GLUE for ch in w):
                continue                                # 三字以上带「的/地/得/了」基本是跨词粘连
            cand[w] = c
        if not cand:
            return []

        # ① 左右邻字自由度：真词左右都能接各种字；滑窗残渣只在固定上下文出现
        multi = {w for w in cand if len(w) >= 3}
        if multi:
            left, right = {}, {}
            for seg in segs:
                L = len(seg)
                for n in range(3, self.max_len + 1):
                    if L < n:
                        continue
                    for i in range(L - n + 1):
                        w = seg[i:i + n]
                        if w not in multi:
                            continue
                        ls = left.get(w)
                        if ls is None:
                            ls = left[w] = set()
                        if len(ls) < 4 and i > 0:
                            ls.add(seg[i - 1])
                        rs = right.get(w)
                        if rs is None:
                            rs = right[w] = set()
                        if len(rs) < 4 and i + n < L:
                            rs.add(seg[i + n])
            weak = {w for w in multi
                    if len(left.get(w, ())) < 2 and len(right.get(w, ())) < 2}
            for w in weak:
                cand.pop(w, None)
        if not cand:
            return []

        # ③ 覆盖剪枝：只查「比它多一个字」的父子候选，复杂度 O(k)
        parent = {}
        for w, c in cand.items():
            if len(w) >= 3:
                for sub in (w[:-1], w[1:]):
                    lst = parent.get(sub)
                    if lst is None:
                        parent[sub] = [c]
                    else:
                        lst.append(c)
        keep = {}
        for w, c in cand.items():
            ps = parent.get(w)
            if ps and any(pc >= c * 0.6 for pc in ps):
                continue
            keep[w] = c
        # ④ 反向剪枝：去掉首/尾一个字后仍是高频词，说明是「动词+名词」式粘连
        for w in list(keep):
            c = keep[w]
            if len(w) < 3:
                continue
            for sub in (w[:-1], w[1:]):
                if keep.get(sub, 0) >= c * 3:
                    keep.pop(w, None)
                    break
        if not keep:
            return []
        scored = [(w, c, c * (len(w) ** 1.35)) for w, c in keep.items()]
        scored.sort(key=lambda x: -x[2])
        return [(w, c) for w, c, _ in scored[:topn]]

    EN_STOP = set("""
    the a an and or of to in for on with by from as at is are was were be been being this that
    these those it its they them their there here which who whom what when where why how not no
    but if then than so such can could may might will would should shall do does did have has had
    we you he she i me my our your his her also more most other some any all each both one two
    about into over under between during after before above below up down out off again further
    because while until against same few own very just only same too s t don now
    """.split())

    def _extract_en(self, text, topn):
        words = re.findall(r"[A-Za-z][A-Za-z\-']{2,}", text)
        if not words:
            return []
        cnt = Counter(w.lower() for w in words if w.lower() not in self.EN_STOP)
        scored = [(w, c) for w, c in cnt.items() if c >= 2]
        scored.sort(key=lambda x: -x[1])
        return scored[:topn]


# ══════════════════════════════════════════════════════════════════
# 六、选书关键词过滤（按词筛书；与「提炼热词」是两个独立功能）
# ══════════════════════════════════════════════════════════════════
class BookFilter:
    """关键词选书：标题 / 导读 / 正文抽样，命中才保留

    words  : 关键词，多个用空格或逗号分隔
    scopes : {'title','intro','body'} 任意组合
    sample : 正文抽样章数（0 → 抽 1 章；单页短篇整篇即正文）
    mode   : 'any' 任一命中；'all' 必须全部命中
    """

    def __init__(self, words='', scopes=('title', 'intro', 'body'), sample=3, mode='any'):
        self.words = [w for w in re.split(r'[,，、;；\s]+', (words or '').strip()) if w]
        self.scopes = set(scopes or ())
        self.sample = max(1, int(sample or 1))
        self.mode = 'all' if mode == 'all' else 'any'

    @property
    def active(self):
        return bool(self.words)

    def hits_in(self, text):
        if not text:
            return {}
        out = {}
        for w in self.words:
            n = text.count(w)
            if n:
                out[w] = n
        return out

    def satisfied(self, hits):
        if not hits:
            return False
        return len(hits) == len(self.words) if self.mode == 'all' else True


# ══════════════════════════════════════════════════════════════════
IMG_MARK = re.compile(r'^\[\[IMG:(.+?)\]\]$')


def guess_image(data, url=''):
    """按文件头判断图片类型，返回 (扩展名, MIME)"""
    if data[:3] == b'\xff\xd8\xff':
        return 'jpg', 'image/jpeg'
    if data[:8] == b'\x89PNG\r\n\x1a\n':
        return 'png', 'image/png'
    if data[:4] == b'GIF8':
        return 'gif', 'image/gif'
    if data[:4] == b'RIFF' and data[8:12] == b'WEBP':
        return 'webp', 'image/webp'
    if data[:2] == b'BM':
        return 'bmp', 'image/bmp'
    ext = os.path.splitext(url.split('?')[0])[1].lower().lstrip('.')
    return (ext or 'jpg'), 'image/jpeg'


def split_img_marks(paragraph):
    """把一段里的 [[IMG:url]] 拆出来，返回 (纯文本, [url...])"""
    urls, keep = [], []
    for line in (paragraph or '').split('\n'):
        m = IMG_MARK.match(line.strip())
        if m:
            urls.append(m.group(1))
        else:
            keep.append(line)
    return '\n'.join(keep).strip(), urls


def xml_escape(s):
    return (s or '').replace('&', '&amp;').replace('<', '&lt;').replace('>', '&gt;') \
        .replace('"', '&quot;')


def _chap_xhtml(title, paragraphs, img_map):
    body = []
    if title:
        body.append('<h2>%s</h2>' % xml_escape(title))
    for p in paragraphs:
        text, imgs = split_img_marks(p)
        if text:
            body.append('<p>%s</p>' % xml_escape(text).replace('\n', '<br/>'))
        for u in imgs:
            fname = img_map.get(u)
            if fname:
                body.append('<div class="pic"><img src="../images/%s" alt=""/></div>' % fname)
    return ('<?xml version="1.0" encoding="utf-8"?>\n<!DOCTYPE html>\n'
            '<html xmlns="http://www.w3.org/1999/xhtml" xml:lang="zh">\n'
            '<head><meta charset="utf-8"/><title>%s</title>'
            '<link rel="stylesheet" type="text/css" href="../style.css"/></head>\n'
            '<body>\n%s\n</body></html>\n') % (xml_escape(title or '正文'), '\n'.join(body))


def build_epub(path, title, author, chapters, images, lang='zh', meta=None):
    """生成 EPUB 3（含图片）。chapters=[(标题,[段落])]，images={URL:(ext,mime,bytes)}"""
    import zipfile
    import uuid
    img_map, img_files = {}, []
    for i, (url, (ext, mime, data)) in enumerate(images.items(), 1):
        fname = 'i%03d.%s' % (i, ext)
        img_map[url] = fname
        img_files.append((fname, mime, data))

    manifest, spine, navs, files = [], [], [], []
    for n, (head, paras) in enumerate(chapters, 1):
        fid = 'c%03d' % n
        href = 'text/%s.xhtml' % fid
        files.append((href, _chap_xhtml(head, paras, img_map)))
        manifest.append('<item id="%s" href="%s" media-type="application/xhtml+xml"/>' % (fid, href))
        spine.append('<itemref idref="%s"/>' % fid)
        navs.append('<li><a href="%s">%s</a></li>' % (href, xml_escape(head or ('第%d节' % n))))
    for i, (fname, mime, _d) in enumerate(img_files, 1):
        manifest.append('<item id="img%03d" href="images/%s" media-type="%s"/>' % (i, fname, mime))

    meta = meta or {}
    bookid = 'urn:uuid:%s' % uuid.uuid4()
    mod = time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())
    opf = ('<?xml version="1.0" encoding="utf-8"?>\n'
           '<package xmlns="http://www.idpf.org/2007/opf" version="3.0" unique-identifier="bookid">\n'
           '<metadata xmlns:dc="http://purl.org/dc/elements/1.1/">\n'
           '<dc:identifier id="bookid">%s</dc:identifier>\n'
           '<dc:title>%s</dc:title>\n<dc:creator>%s</dc:creator>\n'
           '<dc:language>%s</dc:language>\n<dc:description>%s</dc:description>\n'
           '<meta property="dcterms:modified">%s</meta>\n</metadata>\n'
           '<manifest>\n<item id="nav" href="nav.xhtml" media-type="application/xhtml+xml" properties="nav"/>\n'
           '<item id="css" href="style.css" media-type="text/css"/>\n%s\n</manifest>\n'
           '<spine>\n%s\n</spine>\n</package>\n') % (
        bookid, xml_escape(title), xml_escape(author), lang,
        xml_escape(meta.get('description', '')), mod, '\n'.join(manifest), '\n'.join(spine))

    nav = ('<?xml version="1.0" encoding="utf-8"?>\n<!DOCTYPE html>\n'
           '<html xmlns="http://www.w3.org/1999/xhtml" xmlns:epub="http://www.idpf.org/2007/ops">\n'
           '<head><meta charset="utf-8"/><title>目录</title></head><body>\n'
           '<nav epub:type="toc" id="toc"><h1>目录</h1><ol>\n%s\n</ol></nav>\n'
           '</body></html>\n') % '\n'.join(navs)

    container = ('<?xml version="1.0" encoding="UTF-8"?>\n'
                 '<container version="1.0" '
                 'xmlns="urn:oasis:names:tc:opendocument:xmlns:container">\n'
                 '<rootfiles><rootfile full-path="OEBPS/content.opf" '
                 'media-type="application/oebps-package+xml"/></rootfiles></container>\n')

    css = ('body{font-family:serif;line-height:1.75;margin:1em;}\n'
           'h2{font-size:1.15em;margin:1.2em 0 .6em;}\n'
           'p{text-indent:2em;margin:.45em 0;}\n'
           '.pic{text-align:center;margin:1em 0;}\n.pic img{max-width:100%;height:auto;}\n')

    with zipfile.ZipFile(path, 'w', zipfile.ZIP_DEFLATED) as z:
        zi = zipfile.ZipInfo('mimetype')       # 必须是第一个条目且不压缩
        zi.compress_type = zipfile.ZIP_STORED
        z.writestr(zi, 'application/epub+zip')
        z.writestr('META-INF/container.xml', container)
        z.writestr('OEBPS/content.opf', opf)
        z.writestr('OEBPS/nav.xhtml', nav)
        z.writestr('OEBPS/style.css', css)
        for href, content in files:
            z.writestr('OEBPS/' + href, content)
        for fname, _mime, data in img_files:
            z.writestr('OEBPS/images/' + fname, data)
    return os.path.getsize(path)


def build_html(path, title, author, chapters, images, meta=None):
    """单文件 HTML：图片 base64 内嵌，浏览器双击即看"""
    import base64
    data_map = {u: 'data:%s;base64,%s' % (mime, base64.b64encode(data).decode())
                for u, (_e, mime, data) in images.items()}
    out = ['<!DOCTYPE html><html lang="zh"><head><meta charset="utf-8">',
           '<title>%s</title>' % xml_escape(title),
           '<style>body{max-width:46em;margin:2em auto;padding:0 1em;'
           'font-family:"Microsoft YaHei",serif;line-height:1.8;color:#222}'
           'h1{font-size:1.5em}h2{font-size:1.15em;margin-top:2em;'
           'border-left:4px solid #4a90d9;padding-left:.5em}'
           'p{margin:.55em 0;text-indent:2em}.pic{text-align:center;text-indent:0}'
           '.pic img{max-width:100%;height:auto;border-radius:4px}'
           '.meta{color:#888;font-size:.9em;margin-bottom:2em}</style></head><body>',
           '<h1>%s</h1>' % xml_escape(title)]
    mline = ['作者：%s' % xml_escape(author)]
    if meta:
        for k, label in (('citation_journal_title', '期刊'), ('citation_doi', 'DOI'),
                         ('article:published_time', '发布时间')):
            if meta.get(k):
                mline.append('%s：%s' % (label, xml_escape(meta[k])))
    out.append('<div class="meta">%s</div>' % ' ｜ '.join(mline))
    for head, paras in chapters:
        if head:
            out.append('<h2>%s</h2>' % xml_escape(head))
        for p in paras:
            text, imgs = split_img_marks(p)
            if text:
                out.append('<p>%s</p>' % xml_escape(text).replace('\n', '<br>'))
            for u in imgs:
                if u in data_map:
                    out.append('<div class="pic"><img src="%s" alt=""></div>' % data_map[u])
    out.append('</body></html>')
    io.open(path, 'w', encoding='utf-8').write('\n'.join(out))
    return os.path.getsize(path)


def build_markdown(path, title, author, chapters, images, assets_dir, meta=None):
    """Markdown + 同级 assets 目录存图"""
    os.makedirs(assets_dir, exist_ok=True)
    name_map = {}
    for i, (url, (ext, mime, data)) in enumerate(images.items(), 1):
        fname = 'i%03d.%s' % (i, ext)
        with io.open(os.path.join(assets_dir, fname), 'wb') as f:
            f.write(data)
        name_map[url] = fname
    lines = ['# %s' % title, '', '作者：%s' % author, '']
    if meta and meta.get('description'):
        lines += ['> %s' % meta['description'].replace('\n', ' '), '']
    for head, paras in chapters:
        if head:
            lines += ['', '## %s' % head, '']
        for p in paras:
            text, imgs = split_img_marks(p)
            if text:
                lines += [text, '']
            for u in imgs:
                if u in name_map:
                    lines += ['![图片](%s/%s)' % (os.path.basename(assets_dir), name_map[u]), '']
    io.open(path, 'w', encoding='utf-8').write('\n'.join(lines).rstrip() + '\n')
    return os.path.getsize(path)


# 七、内容类型识别
# ══════════════════════════════════════════════════════════════════
TYPE_RULES = [
    ('论文', [r'arxiv\.org', r'doi\.org', r'pubmed', r'ncbi\.nlm', r'researchgate',
              r'sciencedirect', r'springer', r'ieee\.org', r'acm\.org', r'jstor',
              r'citation_doi', r'citation_title', r'citation_journal_title',
              r'ScholarlyArticle', r'论文', r'摘要']),
    ('百科', [r'wikipedia\.org', r'wikipedia\.', r'baike\.baidu', r'wikiwand',
              r'moegirl', r'wiki\.', r'百科', r'MediaWiki']),
    ('文库', [r'wikisource\.org', r'gutenberg\.org', r'ctext\.org', r'文库', r'古籍']),
    ('新闻', [r'news', r'bbc\.', r'reuters', r'cnn\.', r'xinhuanet', r'people\.com\.cn',
              r'thepaper\.cn', r'36kr', r'ithome', r'solidot', r'zaobao', r'ft\.com',
              r'newsarticle', r'article:published_time', r'新闻', r'报道']),
    ('技术文章', [r'github\.io', r'dev\.to', r'medium\.com', r'juejin', r'csdn',
                  r'cnblogs', r'segmentfault', r'stackoverflow', r'v2ex', r'infoq',
                  r'blogposting', r'techarticle', r'技术', r'教程']),
    ('小说', [r'fiction', r'novel', r'chapter', r'/book', r'小说', r'小說',
              r'/article/\d', r'/story/\d', r'第.{1,3}[章回节節]']),
]


def detect_type(url='', html=''):
    """按域名 / meta / 结构化标记推断内容类型，返回 (类型, 依据)"""
    hay = ((url or '') + '\n' + (html or '')[:8000]).lower()
    for name, pats in TYPE_RULES:
        for p in pats:
            if re.search(p, hay, re.I):
                return name, p
    return '未知', ''


def type_dirname(kind):
    return {'百科': '百科', '文库': '文库', '新闻': '新闻', '技术文章': '技术文章',
            '论文': '论文', '小说': '小说'}.get(kind, '其他')


# ══════════════════════════════════════════════════════════════════
# 八、通用正文提取（新闻 / 博客 / 论文 / 百科页面都能用）
# ══════════════════════════════════════════════════════════════════
DROP_BLOCK = re.compile(
    r'<(script|style|noscript|nav|header|footer|aside|form|iframe|svg|button|'
    r'template|select|input)\b.*?</\1>', re.S | re.I)
DROP_CLASS = re.compile(
    r'<div[^>]+class=["\'][^"\']*(?:nav|menu|footer|header|sidebar|comment|share|related|'
    r'recommend|advert|ads?|promo|banner|cookie|breadcrumb|toolbar|pagination)[^"\']*["\']'
    r'[^>]*>.*?</div>', re.S | re.I)
LINK_TEXT = re.compile(r'<a\b[^>]*>(.*?)</a>', re.S | re.I)
BOILER = re.compile(
    r'^(?:press enter|advanced search|skip to|jump to|search$|menu$|home$|login|sign in|'
    r'subscribe|share this|cite this|cookie|advertisement|©|all rights reserved|'
    r'首页$|登录|注册|搜索|广告|上一篇|下一篇|返回|分享|收藏)', re.I)
PREFER_WORDS = ('abstract', 'article-body', 'article_content', 'article-content',
                'post-body', 'post_content', 'post-content', 'entry-content', 'entry_content',
                'markdown-body', 'story-body', 'main-content', 'rich_media_content',
                'content-body', 'entry-body', 'read-content', 'chaptercontent')
ID_RE = re.compile(r'''id\s*=\s*(?:"([^"]*)"|'([^']*)'|([^\s>"'=<>`]+))''', re.I)


def scan_containers(html):
    """遍历页面里的 article/main/section/div，给出 (标签, class+id, 起始位置)"""
    for m in re.finditer(r'<(article|main|section|div)\b([^>]*)>', html or '', re.I):
        attrs = m.group(2)
        cm = ATTR_CLASS_RE.search(attrs)
        im = ID_RE.search(attrs)
        cls = ((_attr_value(cm) if cm else '') + ' ' +
               (_attr_value(im) if im else '')).lower()
        yield m.group(1).lower(), cls, m.start()


def slice_tag(body, tag, start):
    """取一个标签的完整块"""
    if tag == 'div':
        return div_block(body, start)
    end = (body or '').lower().find('</%s>' % tag, start)
    return body[start:end + len(tag) + 3] if end > 0 else body[start:start + 60000]


def _text_len(s):
    return len(re.findall(r'[\u4e00-\u9fff]', s)) + len(re.findall(r'[A-Za-z]{2,}', s))


def extract_main_html(html):
    """挑出正文容器：候选里文本最多、链接密度最低的那个"""
    body = html
    m = re.search(r'<body[^>]*>(.*)</body>', html, re.S | re.I)
    if m:
        body = m.group(1)
    body = DROP_BLOCK.sub(' ', body)

    if _text_len(strip_tags(body)) < 120:      # 页面本来就没什么正文
        return body

    # ① 语义容器优先（摘要、正文区），命中即用
    for tag, cls, start in scan_containers(body):
        if any(w in cls for w in PREFER_WORDS):
            seg = slice_tag(body, tag, start)
            if _text_len(strip_tags(seg)) >= 80:
                return seg

    cands = []
    for tag, cls, start in scan_containers(body):
        seg = slice_tag(body, tag, start)
        if len(seg) < 300:
            continue
        plain = strip_tags(LINK_TEXT.sub('', seg))
        links = strip_tags(LINK_TEXT.sub(lambda x: 'L' * 1, ''))
        txt = _text_len(plain)
        if txt < 200:
            continue
        lp = len(re.findall(r'[\u4e00-\u9fff]', plain))
        ll = len(re.findall(r'[\u4e00-\u9fff]', links))
        density = (ll / lp) if lp else 1.0
        if density > 0.45:
            continue
        score = txt * (1.0 - min(density, 0.9)) * (1.0 + 0.4 * bool(tag != 'div'))
        cands.append((score, len(seg), seg))
    if not cands:
        return body
    cands.sort(key=lambda x: -x[0])
    best = cands[0][2]
    # 候选之间长度差太多时，取文本量最大的（避免选到摘要块）
    top = [c for c in cands if c[0] > cands[0][0] * 0.55]
    top.sort(key=lambda x: -x[1])
    return top[0][2] if len(top[0][2]) > len(best) * 1.1 else best


def extract_blocks(html):
    """把正文容器拆成 (类型, 文本)：h1~h6 / p / li / pre / blockquote / td"""
    seg = extract_main_html(html)
    seg = DROP_CLASS.sub(' ', seg)
    seg = re.sub(r'<script.*?</script>|<style.*?</style>', ' ', seg, flags=re.S | re.I)
    out = []

    def push(kind, raw):
        t = strip_tags(raw)
        t = re.sub(r'[ \t]{2,}', ' ', t)
        t = t.strip()
        if not t:
            return
        if kind == 'img':
            if t.startswith('data:') or re.search(r'\.(?:svg|gif)(?:\?|$)', t, re.I):
                return
            out.append(('img', t))
            return
        if BOILER.match(t):
            return
        if len(t) < 2 and kind in ('p', 'li'):
            return
        out.append((kind, t))

    for m in re.finditer(
            r'<(h1|h2|h3|h4|h5|h6)[^>]*>(.*?)</\1>'
            r'|<pre[^>]*>(.*?)</pre>'
            r'|<blockquote[^>]*>(.*?)</blockquote>'
            r'|<p[^>]*>(.*?)</p>'
            r'|<li[^>]*>(.*?)</li>'
            r'|<td[^>]*>(.*?)</td>'
            r'|<img\b[^>]*?(?:data-src|data-original|src)\s*=\s*["\']([^"\']+)["\'][^>]*>',
            seg, re.S | re.I):
        if m.group(1):
            push(m.group(1).lower(), m.group(2))
        elif m.group(3) is not None:
            push('pre', m.group(3))
        elif m.group(4) is not None:
            push('quote', m.group(4))
        elif m.group(5) is not None:
            push('p', m.group(5))
        elif m.group(6) is not None:
            push('li', m.group(6))
        elif m.group(7) is not None:
            push('td', m.group(7))
        else:
            push('img', m.group(8))
    return out


def pull_meta(html):
    """抓 OpenGraph / 引用类 meta，用于论文、新闻的元信息"""
    info = {}
    for m in re.finditer(r'<meta[^>]+(?:name|property)="([^"]+)"[^>]+content="([^"]*)"', html, re.I):
        k, v = m.group(1).lower(), html_unescape(m.group(2)).strip()
        if not v:
            continue
        for key in ('og:title', 'og:site_name', 'article:published_time', 'citation_title',
                    'citation_author', 'citation_publication_date', 'citation_journal_title',
                    'citation_doi', 'description', 'author', 'keywords'):
            if k == key and key not in info:
                info[key] = v[:300]
    return info


def html_unescape(s):
    return html.unescape(s or '')


# ══════════════════════════════════════════════════════════════════
# 九、站点适配器（不同站点不同指纹，抓取流程一致）
# ══════════════════════════════════════════════════════════════════
WIKI_UA = 'ContentGrabber/2.0 (bulk content fetcher; contact: local@example.com)'


class ChapterSiteAdapter:
    """书列表模板（第一版的抓法）：

    入口 = 多本书的列表/标签/分类页 → 逐本取概览页 → 概览页里解析章节 → 逐章抓。
    概览页解析不到章节时，这本书按「单页」处理（整页当正文）。
    这套顺序对普通小说站、新闻站、博客都成立，是兜底最稳的一档。
    """
    key = 'chapter'
    label = '列表页·多本（小说 / 新闻通用）'

    def __init__(self, entry, base, fetch):
        self.entry, self.base, self.fetch = entry, base, fetch

    def list_url(self, n):
        return page_url(self.entry, n)

    def list_items(self, text, n):
        items = parse_list_items(text)
        if items:
            return items
        return generic_list_links(text, self.entry)

    def overview_url(self, rel):
        return rel if rel.startswith('http') else self.base.rstrip('/') + '/' + rel.lstrip('/')

    def overview(self, text, rel):
        ov = parse_overview(text, rel)
        if ov.get('chapters'):
            return ov
        # 通用兜底：从概览页里找章节目录
        chaps = generic_chapter_links(text, rel)
        if not chaps:
            return ov
        title = ov.get('title') or ''
        if not title:
            m = re.search(r'<title>(.*?)</title>', text, re.S | re.I)
            title = re.split(r'[_\-|]', strip_tags(m.group(1)) if m else '')[0].strip()
        return {'url': rel, 'title': title or '未命名', 'author': ov.get('author') or '',
                'tags': ov.get('tags') or [], 'chapters': chaps,
                'intro': ov.get('intro') or ''}

    def chapter_url(self, rel):
        return self.overview_url(rel)

    def chapter(self, text):
        return parse_chapter(text)


class WikiAdapter:
    """MediaWiki 模板：Wikipedia / Wikisource / 其它 wiki，走 API"""
    key = 'wiki'
    label = '维基（百科 / 文库）'
    NAV = re.compile(r'公有领域|Public domain|回目录|上一回|下一回|上一章|下一章|'
                     r'跳转到导航|跳转到搜索|此页面最后编辑|本作品收錄於|本作品收录于|'
                     r'姊妹计划|下载为|EPUB|MOBI|编辑本页|本条目需要|本条目可能')

    def __init__(self, entry, base, fetch):
        self.entry, self.base, self.fetch = entry, base, fetch
        u = urllib.parse.urlsplit(entry)
        self.origin = '%s://%s' % (u.scheme or 'https', u.netloc or 'zh.wikisource.org')
        self.api = self.origin + '/w/api.php'
        self.page_pre = '/wiki/'

    def _q(self, base, **kw):
        kw.setdefault('format', 'json')
        kw.setdefault('formatversion', '2')
        return base + '?' + urllib.parse.urlencode(kw)

    @staticmethod
    def _title_of(rel):
        t = rel.split('/wiki/')[-1]
        t = urllib.parse.unquote(t).replace('_', ' ')
        return t.split('#')[0].strip()

    def list_url(self, n):
        if 'api.php' in self.entry:
            return self.entry
        t = self._title_of(self.entry)
        if t.lower().startswith('category:'):
            return self._q(self.api, action='query', list='categorymembers',
                           cmtitle=t, cmtype='page', cmlimit=500)
        return self._q(self.api, action='query', list='allpages',
                       apprefix=t, aplimit=500)

    def list_items(self, text, n):
        try:
            j = json.loads(text)
        except Exception:
            return []
        out = []
        q = j.get('query') or {}
        for m in q.get('categorymembers') or []:
            t = m.get('title', '')
            if t:
                out.append((self.page_pre + urllib.parse.quote(t.replace(' ', '_')), t))
        if not out:
            for p in q.get('allpages') or []:
                t = p.get('title', '')
                if t:
                    out.append((self.page_pre + urllib.parse.quote(t.replace(' ', '_')), t))
        return out

    def overview_url(self, rel):
        t = self._title_of(rel)
        return self._q(self.api, action='query', list='allpages',
                       apprefix=t + '/', aplimit=500)

    def overview(self, text, rel):
        title = self._title_of(rel)
        subs = []
        try:
            j = json.loads(text)
            subs = [p['title'] for p in (j.get('query') or {}).get('allpages') or []]
        except Exception:
            pass
        chapters = [(self.page_pre + urllib.parse.quote(s.replace(' ', '_')),
                     s.split('/', 1)[1] if '/' in s else s) for s in subs]
        return {'url': rel, 'title': title, 'author': '', 'tags': [],
                'chapters': chapters, 'intro': ''}

    def chapter_url(self, rel):
        return self._q(self.api, action='parse', page=self._title_of(rel),
                       prop='text', disableeditsection=1)

    def chapter(self, text):
        try:
            j = json.loads(text)
            title = j['parse'].get('title', '')
            html = j['parse'].get('text', '')
        except Exception:
            return '', []
        html = re.sub(r'<style.*?</style>|<script.*?</script>', '', html, flags=re.S | re.I)
        ps = []
        for m in re.finditer(r'<p[^>]*>(.*?)</p>', html, re.S):
            t = strip_tags(m.group(1))
            t = re.sub(r'&#91;\d+&#93;|\[\d+\]', '', t)
            if not t or self.NAV.search(t):
                continue
            if t.count(' - ') >= 3 and len(t) < 260:      # 主题导航条
                continue
            ps.append(t)
        # 正文图片（维基的缩略图地址是 //upload.wikimedia.org/...）
        imgs = []
        for m in re.finditer(r'<img\b[^>]*?(?:data-src|src)="([^"]+)"', html, re.I):
            src = html_unescape(m.group(1)).strip()
            if src.startswith('//'):
                src = 'https:' + src
            if not src.startswith('http'):
                continue
            if re.search(r'\.(?:svg|gif)(?:\?|$)', src, re.I):
                continue
            if '/static/' in src or 'wiki.png' in src or 'disambig' in src:
                continue
            if src not in imgs:
                imgs.append(src)
        for u in imgs[:40]:
            ps.append('[[IMG:%s]]' % u)
        return title.split('/')[-1], ps


class BiqugeAdapter:
    """通用静态目录页模板：入口 URL 直接当「目录页」用"""
    key = 'biquge'
    label = '小说·目录页（逐章抓）'

    def __init__(self, entry, base, fetch):
        self.entry, self.base, self.fetch = entry, base, fetch

    def list_url(self, n):
        return self.entry

    def list_items(self, text, n):
        return [(self.entry, '')]

    def overview_url(self, rel):
        return rel if rel.startswith('http') else self.base.rstrip('/') + '/' + rel.lstrip('/')

    def overview(self, text, rel):
        title = ''
        m = re.search(r'<h1[^>]*>(.*?)</h1>', text, re.S)
        if m:
            title = strip_tags(m.group(1))
        if not title:
            m = re.search(r'<title>(.*?)</title>', text, re.S)
            title = re.split(r'[_\-|]', strip_tags(m.group(1)) if m else '')[0]
        author = ''
        ma = re.search(r'作\s*者[：:]\s*(?:<[^>]+>)*\s*([^\s<]{1,20})', text)
        if ma:
            author = ma.group(1)
        block = ''
        for pat in (r'<div[^>]+id=["\']list["\'][^>]*>(.*?)</div>',
                    r'<div[^>]+class=["\'][^"\']*(?:chapterlist|listmain|chapter-list)[^"\']*["\'][^>]*>(.*?)</div>'):
            m = re.search(pat, text, re.S)
            if m:
                block = m.group(1)
                break
        chapters, seen = [], set()
        for m in re.finditer(r'<a[^>]+href=["\']([^"\']+)["\'][^>]*>(.*?)</a>', block or text, re.S):
            href, name = m.group(1), strip_tags(m.group(2))
            if not name or len(name) > 60:
                continue
            if re.search(r'^(首页|目录|上一页|下一页|加入书签|推荐|排行|书架)$', name):
                continue
            if href.startswith(('javascript:', '#')) or href in seen:
                continue
            seen.add(href)
            chapters.append((href, name))
        return {'url': rel, 'title': title or '未命名', 'author': author or '佚名',
                'tags': [], 'chapters': chapters, 'intro': ''}

    def chapter_url(self, rel):
        return self.overview_url(rel)

    def chapter(self, text):
        seg = ''
        for pat in (r'<div[^>]+id="(?:content|chaptercontent|booktxt|htmlContent)"[^>]*>(.*?)</div>',
                    r'<div[^>]+class=["\'][^"\']*(?:showtxt|read-content|content)[^"\']*["\'][^>]*>(.*?)</div>'):
            m = re.search(pat, text, re.S)
            if m:
                seg = m.group(1)
                break
        if not seg:
            return '', []
        seg = re.sub(r'<script.*?</script>|<ins.*?</ins>', '', seg, flags=re.S | re.I)
        parts = re.split(r'<br\s*/?>|</p>', seg, flags=re.I)
        ps = [strip_tags(p) for p in parts]
        return '', [p for p in ps if p]


class ArticleAdapter:
    """单篇文章模板：新闻、博客、技术文章、论文摘要页 —— 自动抽正文"""
    key = 'article'
    label = '文章·单篇（正文提取）'
    NAV = re.compile(r'^(上一篇|下一篇|上一篇：|下一篇：|返回列表|返回首页|分享到|'
                     r'责任编辑|编辑：|来源：|原标题|相关阅读|推荐阅读|延伸阅读|'
                     r'版权声明|版权所有|免责声明|本文链接|原文链接)$')

    def __init__(self, entry, base, fetch):
        self.entry, self.base, self.fetch = entry, base, fetch

    def list_url(self, n):
        return self.entry

    def list_items(self, text, n):
        m = re.search(r'<title>(.*?)</title>', text, re.S | re.I)
        title = strip_tags(m.group(1)) if m else self.entry
        return [(self.entry, title[:120])]

    def overview_url(self, rel):
        return rel

    def overview(self, text, rel):
        m = re.search(r'<title>(.*?)</title>', text, re.S | re.I)
        title = strip_tags(m.group(1)) if m else '未命名'
        title = re.split(r'\s[|_\-–—]\s', title)[0].strip() or title
        title = re.sub(r'^\s*[\[\(【][^\]\)】]{1,40}[\]\)】]\s*', '', title).strip() or title
        meta = pull_meta(text)
        author = meta.get('citation_author') or meta.get('author') or ''
        return {'url': rel, 'title': title, 'author': author or '佚名',
                'tags': [], 'chapters': [(rel, '')], 'intro': meta.get('description', '')[:400],
                'meta': meta}

    def chapter_url(self, rel):
        return rel

    def chapter(self, text):
        blocks = []
        for kind, t in extract_blocks(text):
            if kind == 'img':
                blocks.append('[[IMG:%s]]' % urllib.parse.urljoin(self.entry, t)
                              if not t.startswith('http') else '[[IMG:%s]]' % t)
                continue
            if self.NAV.match(t):
                continue
            blocks.append(t)
        if not blocks:
            meta = pull_meta(text)
            if meta.get('description'):
                blocks = [meta['description']]
        return '', blocks


class ListCrawlerAdapter:
    """页面列表模板：给一个列表页，自动发现同域文章链接，逐篇抽正文"""
    key = 'list'
    label = '新闻·列表页（自动发现）'

    def __init__(self, entry, base, fetch):
        self.entry, self.base, self.fetch = entry, base, fetch
        u = urllib.parse.urlsplit(entry)
        self.host = (u.netloc or '').lower()

    def list_url(self, n):
        return page_url(self.entry, n)

    def list_items(self, text, n):
        out, seen = [], set()
        for m in re.finditer(r'<a[^>]+href="([^"]+)"[^>]*>(.*?)</a>', text, re.S | re.I):
            href, name = m.group(1), strip_tags(m.group(2))
            if not name or len(name) < 4 or len(name) > 120:
                continue
            full = urllib.parse.urljoin(self.entry, href)
            u = urllib.parse.urlsplit(full)
            if u.scheme not in ('http', 'https'):
                continue
            if self.host and u.netloc.lower() != self.host:
                continue
            if re.search(r'\.(?:jpg|jpeg|png|gif|svg|css|js|pdf|zip|rar)$', u.path, re.I):
                continue
            if u.path.count('/') < 1 or len(u.path) < 6:
                continue           # 跳过首页、栏目页这种浅链接
            key = full.split('#')[0]
            if key in seen:
                continue
            seen.add(key)
            out.append((key, name))
        return out

    def overview_url(self, rel):
        return rel

    def overview(self, text, rel):
        m = re.search(r'<title>(.*?)</title>', text, re.S | re.I)
        title = strip_tags(m.group(1)) if m else rel.rsplit('/', 1)[-1]
        title = re.split(r'\s[|_\-–—]\s', title)[0].strip() or title
        meta = pull_meta(text)
        return {'url': rel, 'title': title, 'author': meta.get('author') or '佚名',
                'tags': [], 'chapters': [(rel, '')], 'intro': meta.get('description', '')[:400],
                'meta': meta}

    def chapter_url(self, rel):
        return rel

    def chapter(self, text):
        return '', [t for _k, t in extract_blocks(text)]


class CrawlAdapter:
    """站点遍历模板：首页 → 分类 → 内容/书目 → 章节，按深度逐层下潜。

    真正的遍历由 Grabber._scan_crawl 驱动，这里只提供模板标识。
    """
    key = 'crawl'
    label = '站点遍历（首页→分类→内容）'

    def __init__(self, entry, base, fetch):
        self.entry, self.base, self.fetch = entry, base, fetch

    def list_url(self, n):
        return self.entry

    def list_items(self, text, n):
        return [(self.entry, '')]

    def overview_url(self, rel):
        return rel

    def overview(self, text, rel):
        return {'url': rel, 'title': '', 'author': '', 'tags': [],
                'chapters': [], 'intro': ''}

    def chapter_url(self, rel):
        return rel

    def chapter(self, text):
        return '', [t for _k, t in extract_blocks(text)]


ADAPTERS = {'chapter': ChapterSiteAdapter, 'wiki': WikiAdapter, 'crawl': CrawlAdapter,
            'biquge': BiqugeAdapter, 'article': ArticleAdapter, 'list': ListCrawlerAdapter}


def pick_adapter(kind, entry, base, fetch, probe=''):
    CHAPTER_LINK = re.compile(
        r'第\s*[0-9零一二三四五六七八九十百千]{1,8}\s*[章节節回卷篇話话幕集]|'
        r'Chapter\s*\d+|^\s*\d{1,4}\s*[.、:：]', re.I)
    if kind in ADAPTERS:
        return ADAPTERS[kind](entry, base, fetch)
    low = (entry or '').lower()
    if 'wikipedia.org' in low or 'wikisource.org' in low or '/wiki/' in low \
            or 'moegirl' in low or 'wikiwand' in low:
        return WikiAdapter(entry, base, fetch)
    if re.search(r'arxiv\.org/(?:abs|pdf)/|doi\.org/|pubmed|ncbi\.nlm|/abs/|'
                 r'/article/|/papers?/|\.pdf$', low):
        return ArticleAdapter(entry, base, fetch)
    if probe:
        dd = len(re.findall(r'<dd[ >]', probe))
        dl = len(re.findall(r'<dl[ >]', probe))
        h1 = len(re.findall(r'<h1[ >]', probe, re.I))
        paras = len(re.findall(r'<p[ >]', probe, re.I))
        links = len(re.findall(r'<a\s[^>]*href=', probe, re.I))
        # ① 章节型链接占比高 → 这是「书的目录页」，一本书逐章抓
        a_texts = [strip_tags(x).strip() for x in re.findall(r'<a[^>]*>(.*?)</a>', probe, re.S)]
        a_texts = [t for t in a_texts if t and 2 <= len(t) <= 40]
        chap_like = sum(1 for t in a_texts if CHAPTER_LINK.search(t))
        if a_texts and chap_like >= 8 and chap_like / len(a_texts) >= 0.25:
            return BiqugeAdapter(entry, base, fetch)
        # ② dl/dd 目录（老式小说站）也是「目录页 = 一本书」
        if dd >= 5 and dl >= 1 and paras <= 8:
            return BiqugeAdapter(entry, base, fetch)
        has_article = bool(re.search(r'<(article|main)[ >]', probe, re.I))
        # ③ 正文容器明显、外链不多 → 单篇文章
        if has_article and paras >= 8 and links < 80:
            return ArticleAdapter(entry, base, fetch)
        if h1 <= 2 and paras >= 8 and links < 40:
            return ArticleAdapter(entry, base, fetch)
        # ④ 其余回到第一版的思路：当成「书/文章列表」，
        #    逐条取概览页 —— 能解析出章节就逐章抓，解析不到就整页当一篇
    return ChapterSiteAdapter(entry, base, fetch)


# 十、抓取任务
# ══════════════════════════════════════════════════════════════════
def safe_filename(name, limit=90):
    s = re.sub(r'[\\/:*?"<>|\r\n\t]', '_', name or '未命名')
    s = re.sub(r'\s+', ' ', s).strip().strip('.')
    return (s[:limit] or '未命名')


class Grabber:
    def __init__(self, ui_q, cfg):
        self.q = ui_q
        self.cfg = cfg
        self.stop_flag = threading.Event()
        self.net = Fetcher(timeout=cfg['timeout'], retries=cfg['retries'],
                           proxy_kind=cfg.get('proxy_kind', 'none'),
                           proxy_spec=cfg.get('proxy_spec', ''),
                           cache_dir=cfg.get('cache_dir'), log=self.log,
                           delay=cfg.get('delay', 0.0), rate=cfg.get('rate', 8))
        self.books = []
        self.by_iid = {}
        self.book_filter = None
        self.adapter = ChapterSiteAdapter(cfg.get('entry', ''), cfg.get('site', ''), self.net.get)
        self.stats = {'books': 0, 'chapters': 0, 'chars': 0}
        self.t0 = 0.0

    # -------- 消息 --------
    def log(self, level, text):
        self.q.put(('log', level, text))

    def row(self, iid, **fields):
        self.q.put(('row', str(iid), fields))

    def status(self, text):
        self.q.put(('status', text))

    def progress(self, value, maximum=None):
        self.q.put(('progress', value, maximum))

    def busy(self, flag):
        self.q.put(('busy', flag))

    def _abs(self, rel):
        if rel.startswith('http'):
            return rel
        return self.cfg['site'].rstrip('/') + '/' + rel.lstrip('/')

    # -------- 代理自检 --------
    def test_proxy(self, url):
        t0 = time.time()
        page = self.net.get(url)
        ms = int((time.time() - t0) * 1000)
        kind = self.net.proxy
        if page:
            self.log('ok', '连接正常（%s，%d ms，%d 字节）：%s' % (
                ('%s://%s:%s' % (kind['kind'], kind['host'], kind['port'])) if kind else '直连',
                ms, len(page), url))
        else:
            self.log('err', '连接失败（%s，%d ms）：%s' % (
                ('%s://%s:%s' % (kind['kind'], kind['host'], kind['port'])) if kind else '直连',
                ms, url))
        self.status('连接测试完成')
        self.busy(False)

    # -------- 扫描 --------
    def scan(self, base_url, page_from, page_to, max_books):
        try:
            self.busy(True)
            self.status('正在读取列表页…')
            if (self.cfg.get('template') or 'auto') == 'crawl':
                return self._scan_crawl(base_url, max_books)
            urls, seen = [], set()
            # 先抓一次入口页：既用于识别模板，也避免重复请求
            probe = self.net.get(base_url)
            self.adapter = pick_adapter(self.cfg.get('template', 'auto'), base_url,
                                        self.cfg['site'], self.net.get, probe)
            self.log('info', '站点模板：%s' % getattr(self.adapter, 'label', self.adapter.key))
            # Wikimedia 要求描述性 UA，换成浏览器的 UA 反而会被限
            self.net.ua = WIKI_UA if self.adapter.key == 'wiki' else UA
            random_mode = bool(self.cfg.get('random_pick'))
            want = max(1, int(self.cfg.get('random_count') or max_books))
            pager = Pager(base_url)
            auto_pages = page_to <= 0
            limit = 500 if auto_pages else page_to
            n = max(1, page_from)
            shuffle_queue = None
            if random_mode and not auto_pages:
                shuffle_queue = list(range(n, page_to + 1))
                random.shuffle(shuffle_queue)
                self.log('info', '随机取样：要 %d 部，随机翻 %d 页' % (want, len(shuffle_queue)))
            elif random_mode and auto_pages:
                self.log('info', '翻页填 0 时按顺序翻到底，随机取样本次不生效')
                random_mode = False
            if auto_pages:
                self.log('info', '翻页终点填 0：从第 %d 页开始自动翻到底（先探测总页数，保险上限 %d 页）'
                         % (n, limit))
            done_pages = 0
            while not self.stop_flag.is_set():
                if shuffle_queue is not None:
                    if not shuffle_queue:
                        break
                    n = shuffle_queue.pop(0)
                if n > limit:
                    break
                u = pager.url_for(n) if self.adapter.key in ('chapter', 'list') \
                    else self.adapter.list_url(n)
                page = probe if (u == base_url and probe) else self.net.get(u)
                if not page:
                    self.log('warn', '第 %d 页抓不到，停止翻页' % n)
                    break
                pager.learn(page, u, n)          # 从页面页码链接纠正翻页规则
                items = self.adapter.list_items(page, n)
                if not items:
                    self.log('info', '第 %d 页没有条目，翻页到底' % n)
                    break
                if random_mode:
                    random.shuffle(items)
                done_pages += 1
                self.log('info', '第 %d 页 %s：%d 部（累计 %d）' % (
                    n, u[:100], len(items), len(urls) + len(items)))
                for rel, title_attr in items:
                    if rel in seen:
                        continue
                    seen.add(rel)
                    urls.append((rel, title_attr))
                if len(urls) >= max_books:
                    self.log('warn', '已达到「最多 %d 部」上限，停止翻页。'
                                      '要抓更多请把「最多」调大或填 0（不限）' % max_books)
                    break
                if auto_pages and pager.max_seen > limit:
                    limit = min(max(pager.max_seen, limit), 500)
                    self.log('info', '探测到总页数 %d，继续翻' % pager.max_seen)
                if done_pages >= 500:
                    self.log('warn', '已翻 500 页，触发保险上限停止')
                    break
                if shuffle_queue is None:
                    n += 1
                if shuffle_queue is not None and len(urls) >= want:
                    break
            urls = urls[:(want if (random_mode and shuffle_queue is not None) else 99999)]
            self.log('info', '翻页结束：实际翻了 %d 页，收到 %d 部' % (done_pages, len(urls)))
            if not urls:
                self.log('err', '这一个页面没有解析出任何条目。常见原因：')
                self.log('info', '  ① 页面靠 JS 渲染（查看源码里没有内容链接）')
                self.log('info', '  ② 需要登录 / 有验证码 / 被站点拦截')
                self.log('info', '  ③ 这其实是「一篇文章」，应改用「文章/论文·单篇」或「站点遍历」')
                self.log('info', '  ④ 想省事：点「🔍 分析页面」，它会直接告诉你这是什么页、该用哪个模板')
                self.status('扫描结束：0 部')
                return

            self.q.put(('clear', None, None))
            self.status('正在读取 %d 部书的概览…' % len(urls))
            self.books = [None] * len(urls)
            bf = BookFilter(self.cfg.get('filter_words', ''),
                            self.cfg.get('filter_scopes', ('title', 'intro', 'body')),
                            self.cfg.get('filter_sample', 3),
                            self.cfg.get('filter_mode', 'any'))
            self.book_filter = bf
            if bf.active:
                self.log('info', '选书关键词：%s（范围 %s｜正文抽 %d 章｜%s）' % (
                    '、'.join(bf.words), '/'.join(sorted(bf.scopes)) or '无',
                    bf.sample, '全部命中' if bf.mode == 'all' else '任一命中'))

            def overview(i, rel, title_attr):
                page = self.net.get(self.adapter.overview_url(rel))
                ov = self.adapter.overview(page, rel) if page else None
                if ov is None or not ov['title']:
                    ov = {'url': rel, 'title': title_attr.split(' - ')[0] or '取不到书名',
                          'author': '佚名', 'tags': [], 'chapters': []}
                if not ov.get('author'):
                    ov['author'] = '佚名'
                ov['_page'] = page
                ov['_pre'] = {}
                ov['kind'], ov['kind_why'] = detect_type(
                    self.adapter.overview_url(rel), page or '')
                if not ov['chapters']:
                    ov['chapters'] = [(rel, '')]
                    ov['single'] = True
                else:
                    ov['single'] = False
                self._apply_filter(ov, bf)
                return i, ov

            with ThreadPoolExecutor(max_workers=self.cfg['scan_workers']) as ex:
                futs = [ex.submit(overview, i, rel, ta) for i, (rel, ta) in enumerate(urls)]
                for f in as_completed(futs):
                    if self.stop_flag.is_set():
                        break
                    try:
                        i, ov = f.result()
                    except Exception as exc:
                        self.log('warn', '概览解析失败：%s' % exc)
                        continue
                    self.books[i] = ov
                    self.row(i, idx=i + 1, title=ov['title'], author=ov['author'],
                             kind=ov.get('kind', '未知'), chapters=len(ov['chapters']),
                             chars='', heat='',
                             state=ov.get('filter_state', '待下载'))
                    self.status('概览 %d/%d' % (sum(1 for b in self.books if b), len(urls)))
            self.books = [b for b in self.books if b]
            for i, b in enumerate(self.books):
                b['iid'] = i
            self.by_iid = {b['iid']: b for b in self.books}
            self.log('ok', '扫描完成：翻了 %d~%d 页，共 %d 部 / %d 章' % (
                page_from, page_to, len(self.books),
                sum(len(b['chapters']) for b in self.books)))
            if bf.active:
                hit = [b for b in self.books if b.get('filter_hit')]
                self.log('ok', '关键词「%s」命中 %d/%d 部%s' % (
                    '、'.join(bf.words), len(hit), len(self.books),
                    '：' + '、'.join('《%s》' % b['title'] for b in hit[:6]) if hit else ''))
            self.status('扫描完成：%d 部' % len(self.books))
        except Exception as exc:
            self.log('err', '扫描异常：%r' % exc)
        finally:
            self.busy(False)

    # -------- 站点遍历（首页 → 分类 → 内容 → 章节） --------
    def _scan_crawl(self, entry, max_books):
        depth = max(1, int(self.cfg.get('crawl_depth', 3)))
        max_pages = max(1, int(self.cfg.get('crawl_pages', 200)))
        per_page = max(1, int(self.cfg.get('crawl_links', 40)))
        self.adapter = CrawlAdapter(entry, self.cfg['site'], self.net.get)
        self.log('info', '站点遍历：深度 %d｜最多 %d 页｜每页最多取 %d 条链接' %
                 (depth, max_pages, per_page))
        self.q.put(('clear', None, None))

        bf = BookFilter(self.cfg.get('filter_words', ''),
                        self.cfg.get('filter_scopes', ('title', 'intro', 'body')),
                        self.cfg.get('filter_sample', 3),
                        self.cfg.get('filter_mode', 'any'))
        self.book_filter = bf

        seen = {entry}
        cur, next_level = [(entry, 1)], []
        found, pages, level_no = [], 0, 1
        while cur and pages < max_pages and len(found) < max_books \
                and not self.stop_flag.is_set():
            budget = min(len(cur), max_pages - pages)
            batch, cur = cur[:budget], cur[budget:]
            with ThreadPoolExecutor(max_workers=self.cfg['scan_workers']) as ex:
                futs = {ex.submit(self.net.get, u): (u, lv) for u, lv in batch}
                for f in as_completed(futs):
                    if self.stop_flag.is_set():
                        break
                    u, lv = futs[f]
                    pages += 1
                    try:
                        html = f.result()
                    except Exception:
                        html = ''
                    if not html:
                        continue
                    # RSS / feed / sitemap / api 这类不是正文页，直接跳过
                    if re.search(r'/(?:rss|feed|sitemap|atom|api)(?:/|$)|\.xml$', u, re.I):
                        continue
                    title = page_title(html) or u
                    kind, zh, why, st = classify_page(html, u)
                    if kind != 'article':
                        title = page_title(html, prefer_doc_title=True) or title
                    self.q.put(('status', '第 %d 层 第 %d 页：%s［%s］' %
                                (lv, pages, title[:22], zh)))
                    if kind == 'toc':
                        chaps = generic_chapter_links(html, u)
                        found.append(self._mk_book(u, title, chaps, html, bf))
                        self.log('info', '└ 目录：《%s》%d 章（%s）' % (
                            title[:28], len(chaps), why))
                    elif kind == 'article':
                        found.append(self._mk_book(u, title, [], html, bf))
                        self.log('info', '└ 单篇：《%s》（%s）' % (title[:28], why))
                    elif lv < depth:
                        n_add = 0
                        for rel, name in generic_list_links(html, u)[:per_page]:
                            if rel in seen:
                                continue
                            seen.add(rel)
                            next_level.append((rel, lv + 1))
                            n_add += 1
                        self.log('info', '└ %s：《%s》收下 %d 条链接（%s）' % (
                            zh, title[:26], n_add, why))
                    elif kind == 'other' and lv < depth:
                        pass
                    if len(found) >= max_books:
                        break
            if not cur:
                cur, next_level = next_level, []
                level_no += 1
                if cur:
                    self.log('info', '进入第 %d 层：%d 个链接待查' % (level_no, len(cur)))

        self.books = [b for b in found if b]
        for i, b in enumerate(self.books):
            b['iid'] = i
            self.row(i, idx=i + 1, kind=b.get('kind', '未知'), title=b['title'],
                     author=b['author'], chapters=len(b['chapters']), chars='', heat='',
                     state=b.get('filter_state', '待下载'))
        self.by_iid = {b['iid']: b for b in self.books}
        self.log('ok', '遍历完成：共查 %d 页，得到 %d 个内容项（%d 个是书目）' % (
            pages, len(self.books), sum(1 for b in self.books if not b.get('single'))))
        if bf.active:
            hit = [b for b in self.books if b.get('filter_hit')]
            self.log('ok', '关键词命中 %d/%d' % (len(hit), len(self.books)))
        self.status('遍历完成：%d 项' % len(self.books))

    def _mk_book(self, url, title, chaps, html, bf):
        ov = {'url': url, 'title': title, 'author': '佚名', 'tags': [],
              'chapters': chaps or [(url, '')], 'intro': '',
              'single': not chaps, '_page': html, '_pre': {}}
        ov['kind'], ov['kind_why'] = detect_type(url, html)
        self._apply_filter(ov, bf)
        return ov

    # -------- 关键词选书 --------
    def _apply_filter(self, book, bf):
        """按关键词判定是否保留这本书；结果写入 book['filter_hit'/'filter_state']"""
        if not bf.active:
            book['filter_hit'] = True
            book['filter_state'] = '待下载'
            return
        partial = []
        if 'title' in bf.scopes:
            h = bf.hits_in(book.get('title', ''))
            if bf.satisfied(h):
                book['filter_hit'] = True
                book['filter_state'] = '命中·标题×%d' % sum(h.values())
                return
            if h:
                partial.append('标题')
        if 'intro' in bf.scopes:
            h = bf.hits_in(book.get('intro', ''))
            if bf.satisfied(h):
                book['filter_hit'] = True
                book['filter_state'] = '命中·导读×%d' % sum(h.values())
                return
            if h:
                partial.append('导读')
        if 'body' in bf.scopes and book.get('chapters'):
            n = min(bf.sample, len(book['chapters']))
            seen_hits = 0
            for idx in range(n):
                if self.stop_flag.is_set():
                    break
                rel, _name = book['chapters'][idx]
                if book.get('single') and idx == 0 and book.get('_page') \
                        and self.adapter.key in ('chapter', 'article', 'list', 'crawl'):
                    page = book['_page']
                else:
                    if rel in book.get('_pre', {}):
                        page = book['_pre'][rel]
                    else:
                        page = self.net.get(self.adapter.chapter_url(rel))
                        book.setdefault('_pre', {})[rel] = page
                if not page:
                    continue
                _ct, ps = self.adapter.chapter(page)
                text = '\n'.join(strip_tags(p) for p in ps)
                h = bf.hits_in(text)
                seen_hits += sum(h.values())
                if bf.satisfied(h):
                    book['filter_hit'] = True
                    book['filter_state'] = '命中·第%d章×%d' % (idx + 1, sum(h.values()))
                    return
            book['filter_hit'] = False
            book['filter_state'] = '未命中·前%d章无' % n if not seen_hits \
                else '未命中·仅零星出现'
            if partial:
                book['filter_state'] += '（%s有提及）' % '、'.join(partial)
            return
        book['filter_hit'] = False
        book['filter_state'] = '未命中' + ('（%s有提及）' % '、'.join(partial) if partial else '')

    # -------- 下载 --------
    def download(self, indexes):
        try:
            self.busy(True)
            picked = [self.by_iid[i] for i in indexes if i in self.by_iid]
            if not picked:
                self.log('err', '没有选中任何书')
                return
            self.stats = {'books': 0, 'chapters': 0, 'chars': 0}
            total_ch = sum(len(b['chapters']) for b in picked)
            self.progress(0, total_ch)
            self.t0 = time.time()
            self.log('info', '开始：%d 部 / %d 章，并发 书%d×章%d%s' % (
                len(picked), total_ch, self.cfg['book_workers'], self.cfg['chap_workers'],
                '（已启用代理）' if self.net.proxy else ''))

            done_ch = [0]
            lock = threading.Lock()

            def work(book):
                if self.stop_flag.is_set():
                    return
                self.row(book['iid'], state='下载中…')
                chapters_text = self._grab_book(book, lock, done_ch, total_ch)
                if chapters_text is None:
                    self.row(book['iid'], state='已取消')
                    return
                path, nchars = self._write(book, chapters_text)
                state = '完成' if not book.get('missing') else '完成(缺%d章)' % book['missing']
                self.row(book['iid'], state=state, chars=nchars)
                with lock:
                    self.stats['books'] += 1
                    self.stats['chars'] += nchars
                self.log('ok', '《%s》→ %s（%d 字）' % (book['title'], os.path.basename(path), nchars))
                if self.cfg.get('auto_keywords'):
                    self.extract_keywords([book['iid']], quiet=True, notify=False)

            with ThreadPoolExecutor(max_workers=self.cfg['book_workers']) as ex:
                list(ex.map(work, picked))
            secs = max(0.001, time.time() - self.t0)
            if self.stop_flag.is_set():
                self.log('warn', '任务已停止')
                self.status('已停止')
            else:
                self.log('ok', '全部完成：%d 部 / %d 章 / 约 %d 字，用时 %.1f 秒（%.1f 章/秒）' % (
                    self.stats['books'], done_ch[0], self.stats['chars'], secs,
                    done_ch[0] / secs))
                self.status('全部完成')
        except Exception as exc:
            self.log('err', '下载异常：%r' % exc)
        finally:
            self.busy(False)

    def _grab_book(self, book, lock, done_ch, total_ch):
        chapters = book['chapters']
        single = book.get('single')
        results = [None] * len(chapters)
        ad = AdFilter(self.cfg.get('extra_keywords'), self.cfg.get('drop_repeat', True))

        def one(idx):
            if self.stop_flag.is_set():
                return None
            rel, name = chapters[idx]
            if book.get('_page') and single and idx == 0 and \
                    self.adapter.key in ('chapter', 'article', 'list', 'crawl'):
                page = book['_page']
            elif rel in book.get('_pre', {}):
                page = book['_pre'][rel]        # 抽样筛书时已抓过，直接用
            else:
                page = self.net.get(self.adapter.chapter_url(rel))
            if not page:
                return idx, None, 0
            ctitle, ps = self.adapter.chapter(page)
            body = []
            for raw in ps:
                t = ad.clean(raw)
                if t:
                    body.append(t)
            return idx, (ctitle or name or ('第%d章' % (idx + 1)), body), len(body)

        resolved, pending = set(), list(range(len(chapters)))
        for attempt in range(3):
            if self.stop_flag.is_set():
                return None
            if not pending:
                break
            still = []
            with ThreadPoolExecutor(max_workers=self.cfg['chap_workers']) as ex:
                futs = {ex.submit(one, i): i for i in pending}
                for f in as_completed(futs):
                    try:
                        r = f.result()
                    except Exception as exc:
                        self.log('warn', '《%s》章节异常：%r' % (book['title'], exc))
                        still.append(futs[f])
                        continue
                    if r is None:
                        continue
                    idx, data, _ = r
                    if data:
                        results[idx] = data
                        if idx not in resolved:
                            resolved.add(idx)
                            with lock:
                                done_ch[0] += 1
                                self.q.put(('progress', done_ch[0], total_ch))
                    else:
                        still.append(idx)
            pending = still
            if pending and attempt < 2:
                self.log('warn', '《%s》%d 章抓取失败，第 %d 轮重试：%s' % (
                    book['title'], len(pending), attempt + 1,
                    '、'.join((chapters[i][1] or ('第%d章' % (i + 1))) for i in pending[:6])))
                time.sleep(0.8 + attempt)
        if self.stop_flag.is_set():
            return None
        if pending:
            book['missing'] = len(pending)
            self.log('err', '《%s》有 %d 章最终抓不到，已跳过（可重跑补抓）' %
                     (book['title'], len(pending)))
            for idx in pending:
                if idx not in resolved:
                    resolved.add(idx)
                    with lock:
                        done_ch[0] += 1
                        self.q.put(('progress', done_ch[0], total_ch))
        else:
            book.pop('missing', None)

        all_p = [p for r in results if r for p in r[1]]
        killers = ad.repeat_killers(all_p, len(chapters))
        out = []
        for r in results:
            if not r:
                continue
            head, body = r
            if killers:
                body = [p for p in body if p not in killers]
            out.append((head, body))
        book['ad_stats'] = (ad.n_line, ad.n_trim, ad.n_kw, len(killers))
        if ad.n_line or ad.n_trim or ad.n_kw or killers:
            self.log('info', '《%s》广告清洗：整段 %d、尾切 %d、关键词 %d、重复句 %d' %
                     (book['title'], ad.n_line, ad.n_trim, ad.n_kw, len(killers)))
        book['plain_text'] = '\n'.join(p for _, body in out for p in body)
        book['images'] = list(ad.images)
        return out

    def _fetch_images(self, book):
        """下载正文图片，返回 {url: (ext, mime, bytes)}"""
        urls = [u for u in (book.get('images') or []) if u]
        if not urls:
            return {}
        limit = max(0, int(self.cfg.get('max_images', 40)))
        maxb = max(1, int(self.cfg.get('max_image_mb', 6))) * 1024 * 1024
        base = book.get('url', '') if str(book.get('url', '')).startswith('http') \
            else self.cfg.get('site', '')
        picked = urls[:limit]
        out, ok, fail = {}, 0, 0

        def one(u):
            absu = urllib.parse.urljoin(base, u)
            if not absu.startswith('http'):
                return None
            # webp 在老阅读器里显示不了，先试着要 jpg 版本
            if absu.lower().endswith(('.webp', '.jfif')):
                alt = re.sub(r'\.(webp|jfif)$', '.jpg', absu, flags=re.I)
                data = self.net.get_binary(alt)
                if data[:3] == b'\xff\xd8\xff':
                    ext, mime = 'jpg', 'image/jpeg'
                    return alt, (ext, mime, data)
            data = self.net.get_binary(absu)
            if not data or len(data) > maxb:
                return None
            ext, mime = guess_image(data, absu)
            return absu, (ext, mime, data)

        with ThreadPoolExecutor(max_workers=4) as ex:
            for r in ex.map(one, picked):
                if r:
                    out[r[0]] = r[1]
                    ok += 1
                else:
                    fail += 1
        if picked:
            self.log('info', '《%s》图片：成功 %d，跳过 %d（上限 %d 张）' %
                     (book['title'], ok, fail, limit))
        return out

    def _write(self, book, chapters_text):
        base_dir = self.cfg['outdir']
        if not is_writable(base_dir):
            base_dir = ensure_outdir(base_dir)
            self.cfg['outdir'] = base_dir
            self.log('warn', '输出目录不可写，已自动切到：%s' % base_dir)
        outdir = base_dir
        if self.cfg.get('by_type', True):
            outdir = os.path.join(outdir, type_dirname(book.get('kind', '未知')))
        os.makedirs(outdir, exist_ok=True)
        formats = [f for f in (self.cfg.get('formats') or ['txt']) if f in ('txt', 'epub', 'html', 'md')]
        if not formats:
            formats = ['txt']
        base = safe_filename('%s（%s）' % (book['title'], book['author']))
        # 图片地址：既有 AdFilter 收集的，也有正文里的 [[IMG:]] 标记（wiki/文章模板走这条）
        marks = []
        for _h, body in chapters_text:
            for p in body:
                _t, imgs = split_img_marks(p)
                marks.extend(imgs)
        if marks:
            book['images'] = list(dict.fromkeys(list(book.get('images') or []) + marks))
        images = {}
        if any(f in ('epub', 'html', 'md') for f in formats) and self.cfg.get('save_images', True):
            images = self._fetch_images(book)
        files, main_path = [], ''
        if 'txt' in formats:
            p, nchars = self._write_txt(book, chapters_text, outdir, base)
            files.append(p)
            main_path = p
        else:
            nchars = len(book.get('plain_text') or '')
        meta = book.get('meta') or {}
        if 'epub' in formats:
            p = self._uniq(outdir, base, '.epub')
            try:
                build_epub(p, book['title'], book['author'], chapters_text, images,
                           meta=meta)
                files.append(p)
                main_path = main_path or p
            except Exception as exc:
                self.log('err', '《%s》EPUB 生成失败：%r' % (book['title'], exc))
        if 'html' in formats:
            p = self._uniq(outdir, base, '.html')
            try:
                build_html(p, book['title'], book['author'], chapters_text, images, meta=meta)
                files.append(p)
                main_path = main_path or p
            except Exception as exc:
                self.log('err', '《%s》HTML 生成失败：%r' % (book['title'], exc))
        if 'md' in formats:
            p = self._uniq(outdir, base, '.md')
            try:
                build_markdown(p, book['title'], book['author'], chapters_text, images,
                               os.path.join(outdir, base + '.assets'), meta=meta)
                files.append(p)
                main_path = main_path or p
            except Exception as exc:
                self.log('err', '《%s》Markdown 生成失败：%r' % (book['title'], exc))
        book['files'] = files
        book['path'] = main_path
        if files:
            self.log('ok', '《%s》输出：%s' % (
                book['title'], '、'.join(os.path.splitext(os.path.basename(f))[1] for f in files)))
        return main_path, nchars

    @staticmethod
    def _uniq(outdir, base, ext):
        path = os.path.join(outdir, base + ext)
        k = 2
        while os.path.exists(path):
            path = os.path.join(outdir, '%s_%d%s' % (base, k, ext))
            k += 1
        return path

    def _write_txt(self, book, chapters_text, outdir, base):
        lines = []
        if self.cfg.get('with_header', True):
            lines.append('《%s》' % book['title'])
            lines.append('作者：%s' % book['author'])
            lines.append('类型：%s' % book.get('kind', '未知'))
            if book.get('tags'):
                lines.append('标签：%s' % '、'.join(book['tags']))
            src = book.get('url', '')
            if not src.startswith('http'):
                src = re.sub(r'^https?://', '', self.cfg['site']).rstrip('/') + src
            lines.append('来源：%s' % src)
            meta = book.get('meta') or {}
            for k, label in (('citation_journal_title', '期刊'), ('citation_doi', 'DOI'),
                             ('article:published_time', '发布时间'),
                             ('og:site_name', '站点')):
                if meta.get(k):
                    lines.append('%s：%s' % (label, meta[k]))
            lines.append('抓取时间：%s' % time.strftime('%Y-%m-%d %H:%M:%S'))
            lines.append('')
            lines.append('=' * 30)
            lines.append('')
        single = book.get('single')
        for head, body in chapters_text:
            if not single:
                lines.append(head)
                lines.append('')
            for p in body:
                text, _imgs = split_img_marks(p)
                if text:
                    lines.append(text)
            lines.append('')
            lines.append('')
        text = re.sub(r'\n{4,}', '\n\n\n', '\n'.join(lines)).rstrip() + '\n'

        path = self._uniq(outdir, base, '.txt')
        io.open(path, 'w', encoding='utf-8-sig').write(text)
        return path, len(text)

    # -------- 关键词 --------
    def extract_keywords(self, indexes, quiet=False, topn=30, notify=True):
        try:
            if not quiet:
                self.busy(True)
            picked = [self.by_iid[i] for i in indexes if i in self.by_iid]
            if not picked:
                self.log('err', '没有选中任何书')
                return
            kx = KeywordExtractor(topn=topn)
            outdir = ensure_outdir(self.cfg.get('outdir', ''))
            self.cfg['outdir'] = outdir
            all_books = []
            for book in picked:
                text = book.get('plain_text')
                if not text:
                    path = book.get('path')
                    if not path or not os.path.exists(path):
                        base = safe_filename('%s（%s）' % (book['title'], book['author']))
                        path = os.path.join(outdir, base + '.txt')
                    if os.path.exists(path):
                        text = io.open(path, encoding='utf-8-sig').read()
                if not text:
                    self.log('warn', '《%s》还没下载，无法提关键词' % book['title'])
                    continue
                kws = kx.extract(text, topn)
                book['keywords'] = kws
                all_books.append((book, kws))
                self.row(book['iid'], heat=' / '.join(w for w, _ in kws[:4]))
                if not quiet:
                    self.log('ok', '《%s》关键词：%s' % (
                        book['title'], '、'.join('%s(%d)' % (w, c) for w, c in kws[:8])))
                if self.cfg.get('save_keywords'):
                    fn = os.path.join(outdir, safe_filename(book['title']) + '.关键词.txt')
                    body = ['《%s》关键词（出现次数）' % book['title'],
                            '作者：%s' % book['author'], '-' * 40]
                    body += ['%s\t%d' % (w, c) for w, c in kws]
                    io.open(fn, 'w', encoding='utf-8-sig').write('\n'.join(body) + '\n')
            if len(all_books) > 1:
                merged = Counter()
                for _b, kws in all_books:
                    for w, c in kws:
                        merged[w] += c
                fn = os.path.join(outdir, '关键词汇总.txt')
                body = ['关键词汇总（%d 部书）' % len(all_books), '-' * 40]
                body += ['%s\t%d' % (w, c) for w, c in merged.most_common(topn * 2)]
                io.open(fn, 'w', encoding='utf-8-sig').write('\n'.join(body) + '\n')
                if not quiet:
                    self.log('ok', '已写 %s' % os.path.basename(fn))
            if notify:
                self.q.put(('keywords', all_books, None))
        except Exception as exc:
            self.log('err', '关键词提取异常：%r' % exc)
        finally:
            if not quiet:
                self.busy(False)


# ══════════════════════════════════════════════════════════════════
# 七、图形界面
# ══════════════════════════════════════════════════════════════════
class KeywordDialog(tk.Toplevel):
    def __init__(self, master, books):
        super().__init__(master)
        self.title('关键词提取结果')
        self.geometry('720x560')
        txt = scrolledtext.ScrolledText(self, font=('Microsoft YaHei UI', 9), wrap='word')
        txt.pack(fill='both', expand=True, padx=8, pady=8)
        for book, kws in books:
            txt.insert('end', '《%s》（%s）\n' % (book['title'], book['author']))
            if not kws:
                txt.insert('end', '  （无）\n\n')
                continue
            line = []
            for w, c in kws:
                line.append('%s(%d)' % (w, c))
            for i in range(0, len(line), 6):
                txt.insert('end', '  ' + '  '.join(line[i:i + 6]) + '\n')
            txt.insert('end', '\n')
        txt.configure(state='disabled')


class App(tk.Tk):
    def __init__(self):
        super().__init__()
        self.title('%s v%s' % (APP_NAME, APP_VER))
        self.geometry('1140x900')
        self.minsize(980, 700)
        self.q = queue.Queue()
        self.cfg = self._load_cfg()
        self.grabber = None
        self.worker = None
        self._auto_select = False      # 仅扫描结束后自动选中一次，别覆盖用户的选择
        self._build_style()
        self._build_ui()
        self.after(100, self._pump)
        self.protocol('WM_DELETE_WINDOW', self._on_close)

    # ---------- 配置 ----------
    def _load_cfg(self):
        default = {
            'site': 'https://zh.wikipedia.org',
            'entry': 'https://zh.wikipedia.org/wiki/Category:中国历史',
            'outdir': os.path.join(user_docs_dir(), '抓取输出'),
            'page_from': 1, 'page_to': 1, 'max_books': 20,
            'book_workers': 4, 'chap_workers': 10, 'scan_workers': 6,
            'timeout': 20, 'retries': 3, 'delay': 0.0, 'rate': 2,
            'proxy_kind': 'system', 'proxy_spec': '127.0.0.1:7890',
            'use_cache': True, 'with_header': True, 'drop_repeat': True,
            'save_keywords': True, 'auto_keywords': True, 'extra_keywords': '',
            'filter_words': '', 'filter_scopes': ['title', 'intro', 'body'],
            'filter_sample': 3, 'filter_mode': 'any',
            'template': 'auto', 'random_pick': False, 'random_count': 20,
            'by_type': True,
            'open_with_shell': False,
            'formats': ['txt', 'epub'],
            'save_images': True,
            'max_images': 40,
            'max_image_mb': 6,
            'crawl_depth': 3,
            'crawl_pages': 200,
            'crawl_links': 40,
        }
        cp = cfg_path()
        if os.path.exists(cp):
            try:
                default.update(json.load(io.open(cp, encoding='utf-8')))
            except Exception:
                pass
        default['outdir'] = ensure_outdir(default.get('outdir', ''))
        return default

    def _save_cfg(self):
        try:
            io.open(cfg_path(), 'w', encoding='utf-8').write(
                json.dumps(self.cfg, ensure_ascii=False, indent=1))
        except Exception:
            pass

    # ---------- 外观 ----------
    def _build_style(self):
        try:
            from ctypes import windll
            windll.shcore.SetProcessDpiAwareness(1)
        except Exception:
            pass
        style = ttk.Style(self)
        for th in ('vista', 'clam', 'default'):
            try:
                style.theme_use(th)
                break
            except Exception:
                continue
        base = ('Microsoft YaHei UI', 9)
        style.configure('.', font=base)
        style.configure('TButton', padding=(10, 4))
        style.configure('Accent.TButton', font=('Microsoft YaHei UI', 9, 'bold'))
        style.configure('Treeview', rowheight=24, font=base)
        style.configure('Treeview.Heading', font=('Microsoft YaHei UI', 9, 'bold'))
        style.configure('Hint.TLabel', foreground='#666')

    # ---------- 布局 ----------
    def _build_ui(self):
        pad = {'padx': 6, 'pady': 3}

        top = ttk.LabelFrame(self, text=' 抓取参数 ')
        top.pack(fill='x', padx=8, pady=(8, 4))

        r1 = ttk.Frame(top)
        r1.pack(fill='x', **pad)
        ttk.Label(r1, text='站点').pack(side='left')
        self.v_site = tk.StringVar(value=self.cfg['site'])
        ttk.Entry(r1, textvariable=self.v_site, width=20).pack(side='left', padx=(4, 6))
        ttk.Label(r1, text='模板').pack(side='left')
        self.v_template = tk.StringVar(value=self._tpl_label(self.cfg.get('template', 'auto')))
        ttk.Combobox(r1, textvariable=self.v_template, width=15, state='readonly',
                     values=('自动识别', '站点遍历（分层）', '小说·列表页', '小说·目录页',
                             '维基（百科/文库）', '新闻·列表页',
                             '文章/论文·单篇')).pack(side='left', padx=(4, 8))
        ttk.Label(r1, text='列表页').pack(side='left')
        self.v_entry = tk.StringVar(value=self.cfg['entry'])
        ttk.Entry(r1, textvariable=self.v_entry).pack(side='left', fill='x', expand=True, padx=(4, 4))

        r1b = ttk.Frame(top)
        r1b.pack(fill='x', **pad)
        ttk.Label(r1b, text='示例站点').pack(side='left')
        ttk.Button(r1b, text='百科', width=6, command=self._fill_sample).pack(side='left', padx=(6, 3))
        ttk.Button(r1b, text='文库', width=6, command=self._fill_wikisource).pack(side='left', padx=(0, 3))
        ttk.Button(r1b, text='小说', width=6, command=self._fill_novel).pack(side='left', padx=(0, 3))
        ttk.Button(r1b, text='论文', width=6, command=self._fill_paper).pack(side='left', padx=(0, 3))
        ttk.Button(r1b, text='新闻', width=6, command=self._fill_news).pack(side='left', padx=(0, 12))
        ttk.Label(r1b, text='（点一下自动填好地址与模板，可直接扫描）',
                  style='Hint.TLabel').pack(side='left')

        r2 = ttk.Frame(top)
        r2.pack(fill='x', **pad)
        ttk.Label(r2, text='翻页').pack(side='left')
        self.v_pf = tk.StringVar(value=str(self.cfg['page_from']))
        ttk.Spinbox(r2, from_=1, to=9999, width=5, textvariable=self.v_pf).pack(side='left', padx=(4, 2))
        ttk.Label(r2, text='~').pack(side='left')
        ttk.Label(r2, text='(终点填 0 = 翻到底)', style='Hint.TLabel').pack(side='left', padx=(2, 4))
        self.v_pt = tk.StringVar(value=str(self.cfg['page_to']))
        ttk.Spinbox(r2, from_=1, to=9999, width=5, textvariable=self.v_pt).pack(side='left', padx=(2, 10))
        ttk.Label(r2, text='最多').pack(side='left')
        self.v_max = tk.StringVar(value=str(self.cfg['max_books']))
        ttk.Spinbox(r2, from_=0, to=99999, width=6, textvariable=self.v_max).pack(side='left', padx=(4, 2))
        ttk.Label(r2, text='部(0=不限)').pack(side='left', padx=(0, 10))
        ttk.Label(r2, text='并发 书').pack(side='left')
        self.v_bw = tk.StringVar(value=str(self.cfg['book_workers']))
        ttk.Spinbox(r2, from_=1, to=8, width=4, textvariable=self.v_bw).pack(side='left', padx=(4, 6))
        ttk.Label(r2, text='章').pack(side='left')
        self.v_cw = tk.StringVar(value=str(self.cfg['chap_workers']))
        ttk.Spinbox(r2, from_=1, to=24, width=4, textvariable=self.v_cw).pack(side='left', padx=(4, 0))
        ttk.Label(r2, text='限速').pack(side='left', padx=(12, 0))
        self.v_rate = tk.StringVar(value=str(self.cfg['rate']))
        ttk.Spinbox(r2, from_=1, to=40, width=4, textvariable=self.v_rate).pack(side='left', padx=(4, 2))
        ttk.Label(r2, text='请求/秒').pack(side='left', padx=(0, 0))
        self.v_rand = tk.BooleanVar(value=self.cfg.get('random_pick', False))
        ttk.Checkbutton(r2, text='随机取样', variable=self.v_rand).pack(side='left', padx=(14, 2))
        self.v_rcount = tk.StringVar(value=str(self.cfg.get('random_count', 20)))
        ttk.Spinbox(r2, from_=1, to=999, width=5, textvariable=self.v_rcount).pack(side='left', padx=(4, 2))
        ttk.Label(r2, text='部', style='Hint.TLabel').pack(side='left')
        ttk.Label(r2, text='深度').pack(side='left', padx=(12, 0))
        self.v_depth = tk.StringVar(value=str(self.cfg.get('crawl_depth', 3)))
        ttk.Spinbox(r2, from_=1, to=6, width=4, textvariable=self.v_depth).pack(side='left', padx=(4, 2))
        ttk.Label(r2, text='最多页').pack(side='left', padx=(4, 0))
        self.v_pages = tk.StringVar(value=str(self.cfg.get('crawl_pages', 200)))
        ttk.Spinbox(r2, from_=10, to=5000, width=6, textvariable=self.v_pages).pack(side='left', padx=(4, 0))
        ttk.Label(r2, text='（仅「站点遍历」用）', style='Hint.TLabel').pack(side='left', padx=(6, 0))

        r3 = ttk.Frame(top)
        r3.pack(fill='x', **pad)
        ttk.Label(r3, text='代理').pack(side='left')
        self.v_pkind = tk.StringVar(value=self._kind_label(self.cfg['proxy_kind']))
        cb = ttk.Combobox(r3, textvariable=self.v_pkind, width=12, state='readonly',
                          values=('直连', '系统代理', 'HTTP 代理', 'SOCKS5 代理'))
        cb.pack(side='left', padx=(4, 8))
        cb.bind('<<ComboboxSelected>>', lambda e: self._on_proxy_kind())
        self.v_pspec = tk.StringVar(value=self.cfg['proxy_spec'])
        self.e_pspec = ttk.Entry(r3, textvariable=self.v_pspec, width=24)
        self.e_pspec.pack(side='left', padx=(0, 6))
        ttk.Button(r3, text='测试连接', width=10, command=self.on_test_proxy).pack(side='left')
        ttk.Button(r3, text='读系统代理', width=11, command=self._read_sys_proxy).pack(side='left', padx=(6, 0))
        self.lbl_proxy = ttk.Label(r3, text='', style='Hint.TLabel')
        self.lbl_proxy.pack(side='left', padx=(10, 0))

        # —— 选书关键词（按词筛书） ——
        rf = ttk.Frame(top)
        rf.pack(fill='x', **pad)
        ttk.Label(rf, text='选书关键词').pack(side='left')
        self.v_fwords = tk.StringVar(value=self.cfg.get('filter_words', ''))
        ttk.Entry(rf, textvariable=self.v_fwords, width=22).pack(side='left', padx=(4, 8))
        ttk.Label(rf, text='匹配范围').pack(side='left')
        self.v_fscope = {k: tk.BooleanVar(value=(k in (self.cfg.get('filter_scopes') or [])))
                         for k in ('title', 'intro', 'body')}
        for k, label in (('title', '标题'), ('intro', '导读'), ('body', '正文')):
            ttk.Checkbutton(rf, text=label, variable=self.v_fscope[k]).pack(side='left', padx=(4, 0))
        ttk.Label(rf, text='正文抽').pack(side='left', padx=(8, 0))
        self.v_fsample = tk.StringVar(value=str(self.cfg.get('filter_sample', 3)))
        ttk.Spinbox(rf, from_=1, to=30, width=4, textvariable=self.v_fsample).pack(side='left', padx=(4, 2))
        ttk.Label(rf, text='章').pack(side='left')
        self.v_fmode = tk.StringVar(value='全部命中' if self.cfg.get('filter_mode') == 'all' else '任一命中')
        ttk.Combobox(rf, textvariable=self.v_fmode, width=8, state='readonly',
                     values=('任一命中', '全部命中')).pack(side='left', padx=(8, 0))
        ttk.Label(rf, text='（留空=不筛选；多个词用空格分隔）', style='Hint.TLabel').pack(side='left', padx=(8, 0))

        r4 = ttk.Frame(top)
        r4.pack(fill='x', **pad)
        ttk.Label(r4, text='输出目录').pack(side='left')
        self.v_out = tk.StringVar(value=self.cfg['outdir'])
        ttk.Entry(r4, textvariable=self.v_out).pack(side='left', fill='x', expand=True, padx=(4, 4))
        ttk.Button(r4, text='浏览…', width=8, command=self._pick_dir).pack(side='left', padx=(0, 4))
        ttk.Button(r4, text='打开', width=6, command=self._open_dir).pack(side='left', padx=(0, 3))
        ttk.Button(r4, text='复制路径', width=9, command=self.on_copy_path).pack(side='left')

        r5 = ttk.Frame(top)
        r5.pack(fill='x', **pad)
        self.v_cache = tk.BooleanVar(value=self.cfg['use_cache'])
        ttk.Checkbutton(r5, text='本地缓存', variable=self.v_cache).pack(side='left')
        self.v_header = tk.BooleanVar(value=self.cfg['with_header'])
        ttk.Checkbutton(r5, text='写入头信息', variable=self.v_header).pack(side='left', padx=(10, 0))
        self.v_dedupe = tk.BooleanVar(value=self.cfg['drop_repeat'])
        ttk.Checkbutton(r5, text='剔重复站名句', variable=self.v_dedupe).pack(side='left', padx=(10, 0))
        self.v_autokw = tk.BooleanVar(value=self.cfg['auto_keywords'])
        ttk.Checkbutton(r5, text='下载后自动提关键词', variable=self.v_autokw).pack(side='left', padx=(10, 0))
        self.v_savekw = tk.BooleanVar(value=self.cfg['save_keywords'])
        ttk.Checkbutton(r5, text='关键词存文件', variable=self.v_savekw).pack(side='left', padx=(10, 0))
        self.v_openshell = tk.BooleanVar(value=self.cfg.get('open_with_shell', False))
        ttk.Checkbutton(r5, text='用资源管理器打开目录', variable=self.v_openshell).pack(side='left', padx=(10, 0))
        ttk.Label(r5, text='额外过滤词').pack(side='left', padx=(12, 4))
        self.v_kw = tk.StringVar(value=self.cfg['extra_keywords'])
        ttk.Entry(r5, textvariable=self.v_kw, width=18).pack(side='left')

        # —— 输出格式（含带图电子书） ——
        r6 = ttk.Frame(top)
        r6.pack(fill='x', **pad)
        ttk.Label(r6, text='输出格式').pack(side='left')
        self.v_fmt = {}
        fmts = self.cfg.get('formats') or ['txt']
        for key, label in (('txt', 'TXT'), ('epub', 'EPUB'), ('html', 'HTML'),
                           ('md', 'Markdown')):
            self.v_fmt[key] = tk.BooleanVar(value=(key in fmts))
            ttk.Checkbutton(r6, text=label, variable=self.v_fmt[key]).pack(side='left', padx=(4, 0))
        self.v_imgs = tk.BooleanVar(value=self.cfg.get('save_images', True))
        ttk.Checkbutton(r6, text='保存正文图片', variable=self.v_imgs).pack(side='left', padx=(12, 0))
        ttk.Label(r6, text='每本最多').pack(side='left', padx=(8, 0))
        self.v_maximg = tk.StringVar(value=str(self.cfg.get('max_images', 40)))
        ttk.Spinbox(r6, from_=0, to=200, width=4, textvariable=self.v_maximg).pack(side='left', padx=(4, 2))
        ttk.Label(r6, text='张图', style='Hint.TLabel').pack(side='left')
        ttk.Label(r6, text='（EPUB/HTML/Markdown 会带上图片；TXT 只留文字）',
                  style='Hint.TLabel').pack(side='left', padx=(8, 0))

        # —— 操作条 ——
        bar = ttk.Frame(self)
        bar.pack(fill='x', padx=8, pady=2)
        self.btn_scan = ttk.Button(bar, text='① 扫描列表', command=self.on_scan)
        self.btn_scan.pack(side='left')
        self.btn_dl = ttk.Button(bar, text='② 抓取选中', style='Accent.TButton',
                                 command=self.on_download, state='disabled')
        self.btn_dl.pack(side='left', padx=(6, 0))
        self.btn_kw = ttk.Button(bar, text='③ 提炼热词', command=self.on_keywords, state='disabled')
        self.btn_kw.pack(side='left', padx=(6, 0))
        self.btn_stop = ttk.Button(bar, text='停止', command=self.on_stop, state='disabled')
        self.btn_stop.pack(side='left', padx=(6, 0))
        ttk.Button(bar, text='全选', width=6, command=lambda: self._select_all(True)).pack(side='left', padx=(16, 0))
        ttk.Button(bar, text='全不选', width=7, command=lambda: self._select_all(False)).pack(side='left', padx=(6, 0))
        ttk.Button(bar, text='反选', width=6, command=self._invert).pack(side='left', padx=(6, 0))
        ttk.Button(bar, text='🎲 随机选中', width=11, command=self.on_random_select).pack(side='left', padx=(10, 0))
        ttk.Button(bar, text='🔍 分析页面', width=11, command=self.on_analyze).pack(side='left', padx=(6, 0))
        self.lbl_state = ttk.Label(bar, text='就绪', style='Hint.TLabel')
        self.lbl_state.pack(side='right')

        # —— 书表 ——
        mid = ttk.Frame(self)
        mid.pack(fill='both', expand=True, padx=8, pady=4)
        cols = ('idx', 'kind', 'title', 'author', 'chapters', 'chars', 'heat', 'state')
        self.tree = ttk.Treeview(mid, columns=cols, show='headings', selectmode='extended')
        heads = {'idx': ('#', 36), 'kind': ('类型', 66), 'title': ('标题', 280),
                 'author': ('作者', 96), 'chapters': ('章节', 46), 'chars': ('字数', 58),
                 'heat': ('热词', 200), 'state': ('状态（含关键词命中）', 172)}
        for c in cols:
            text, w = heads[c]
            self.tree.heading(c, text=text)
            self.tree.column(c, width=w, anchor='w' if c in ('title', 'author', 'heat') else 'center',
                             stretch=(c in ('title', 'heat')))
        vs = ttk.Scrollbar(mid, orient='vertical', command=self.tree.yview)
        self.tree.configure(yscrollcommand=vs.set)
        self.tree.pack(side='left', fill='both', expand=True)
        vs.pack(side='right', fill='y')
        self.tree.bind('<Double-1>', self._on_tree_dbl)

        # —— 进度 + 日志 ——
        bottom = ttk.Frame(self)
        bottom.pack(fill='both', padx=8, pady=(0, 8))
        pb = ttk.Frame(bottom)
        pb.pack(fill='x')
        self.pbar = ttk.Progressbar(pb, mode='determinate', maximum=1, value=0)
        self.pbar.pack(side='left', fill='x', expand=True)
        self.lbl_prog = ttk.Label(pb, text='0 / 0 章', width=34, anchor='e')
        self.lbl_prog.pack(side='left', padx=(8, 0))

        self.log = scrolledtext.ScrolledText(bottom, height=10, font=('Consolas', 9),
                                             bg='#1e1e1e', fg='#d4d4d4', insertbackground='#d4d4d4',
                                             relief='flat', wrap='word')
        self.log.pack(fill='both', expand=True, pady=(6, 0))
        for tag, color in (('ok', '#6fcf97'), ('warn', '#f2c94c'),
                           ('err', '#eb5757'), ('info', '#9fb3c8')):
            self.log.tag_config(tag, foreground=color)
        self.log.configure(state='disabled')

        self._log('info', '提示：默认走「系统代理」，没开代理软件时程序会自动回退直连。')
        self._log('info', '流程：① 扫描列表 → 勾选 → ② 抓取选中 →（可选）③ 提取关键词')

    # ---------- 小工具 ----------
    @staticmethod
    def _kind_label(kind):
        return {'none': '直连', 'system': '系统代理',
                'http': 'HTTP 代理', 'socks5': 'SOCKS5 代理'}.get(kind, '直连')

    @staticmethod
    def _label_kind(label):
        return {'直连': 'none', '系统代理': 'system',
                'HTTP 代理': 'http', 'SOCKS5 代理': 'socks5'}.get(label, 'none')

    def _on_proxy_kind(self):
        kind = self._label_kind(self.v_pkind.get())
        state = 'disabled' if kind in ('none', 'system') else 'normal'
        self.e_pspec.configure(state=state)
        self.lbl_proxy.configure(text='')

    def _read_sys_proxy(self):
        sp = read_system_proxy()
        if sp:
            kind, host, port = sp
            self.v_pkind.set(self._kind_label('socks5' if kind == 'socks5' else 'http'))
            self.v_pspec.set('%s:%s' % (host, port))
            self._on_proxy_kind()
            self.lbl_proxy.configure(text='系统代理：%s:%s（%s）' % (host, port, kind))
            self._log('info', '读到系统代理：%s://%s:%s' % (kind, host, port))
        else:
            self.lbl_proxy.configure(text='系统未启用代理')
            self._log('warn', '系统未启用代理（ProxyEnable=0 或读取失败）')

    @staticmethod
    def _tpl_label(key):
        return {'auto': '自动识别', 'crawl': '站点遍历（分层）', 'chapter': '小说·列表页',
                'biquge': '小说·目录页', 'wiki': '维基（百科/文库）',
                'article': '文章/论文·单篇', 'list': '新闻·列表页'}.get(key, '自动识别')

    @staticmethod
    def _tpl_key(label):
        return {'自动识别': 'auto', '站点遍历（分层）': 'crawl', '小说·列表页': 'chapter',
                '小说·目录页': 'biquge', '维基（百科/文库）': 'wiki',
                '文章/论文·单篇': 'article', '新闻·列表页': 'list'}.get(label, 'auto')

    def _fill_sample(self):
        """示例：维基百科分类页（百科全书条目，API 抓取，无反爬风险）"""
        self.v_site.set('https://zh.wikipedia.org')
        self.v_entry.set('https://zh.wikipedia.org/wiki/Category:中国历史')
        self.v_template.set('维基（百科/文库）')
        self.v_out.set(os.path.join(user_docs_dir(), '抓取输出'))
        self._log('info', '示例：维基百科分类页（换成任意 Category:xxx 即可）')

    def _fill_wikisource(self):
        self.v_site.set('https://zh.wikisource.org')
        self.v_entry.set('https://zh.wikisource.org/wiki/Category:章回小說')
        self.v_template.set('维基（百科/文库）')
        self._log('info', '示例：维基文库分类页（公版书籍，按「书 → 回」自动分章）')

    def _fill_novel(self):
        """小说示例：公版章回小说（书 → 回 自动分章，稳定无广告）"""
        self.v_site.set('https://zh.wikisource.org')
        self.v_entry.set('https://zh.wikisource.org/wiki/三國演義')
        self.v_template.set('维基（百科/文库）')
        self._log('info', '小说示例：维基文库《三國演義》，按「书 → 回」分章；'
                          '若被 429 限速程序会自动降速重试')

    def _fill_novel_site(self):
        """普通小说站示例：填目录页，模板选「小说·目录页」"""
        self.v_site.set('https://www.kanunu8.com')
        self.v_entry.set('https://www.kanunu8.com/book3/6530/')
        self.v_template.set('小说·目录页')
        self._log('info', '小说目录页示例：填任意「一书一目录」的小说站地址即可，'
                          '模板选「小说·目录页」逐章抓')

    def _fill_paper(self):
        self.v_site.set('https://arxiv.org')
        self.v_entry.set('https://arxiv.org/abs/1706.03762')
        self.v_template.set('单篇文章')
        self._log('info', '示例：arXiv 论文摘要页（自动识别为「论文」，抓标题/作者/摘要）')

    def _fill_news(self):
        self.v_site.set('https://www.ithome.com')
        self.v_entry.set('https://www.ithome.com/')
        self.v_template.set('页面列表')
        self._log('info', '示例：新闻/科技站首页 → 自动发现文章链接，逐篇抓正文')

    def _pick_dir(self):
        d = filedialog.askdirectory(initialdir=self.v_out.get() or HERE, title='选择输出目录')
        if d:
            self.v_out.set(d)

    def _open_dir(self):
        d = self.v_out.get().strip()
        if not d:
            d = ensure_outdir('')
            self.v_out.set(d)
        if not is_writable(d):
            fixed = ensure_outdir(d)
            self.v_out.set(fixed)
            self.cfg['outdir'] = fixed
            self._log('warn', '「%s」不可写，已切到「%s」' % (d, fixed))
            messagebox.showinfo('输出目录已切换',
                                '原目录不可写：\n%s\n\n已自动改用：\n%s' % (d, fixed))
            d = fixed
        if not self.v_openshell.get():
            # 默认不唤出资源管理器：受限权限下 ShellExecute 会失败，
            # 甚至把 explorer.exe 拉起后报 0xc0000142，直接复制路径最稳
            self._copy_path(d)
            self._log('info', '路径已复制：%s（勾选「用资源管理器打开目录」可直接打开）' % d)
            self.lbl_state.configure(text='路径已复制')
            return
        err = open_folder(d)
        if err:
            self._copy_path(d)
            self._log('warn', '资源管理器没打开（%s），已改为复制路径' % err)
            self.lbl_state.configure(text='路径已复制')
            return
        self._log('info', '已打开输出目录：%s' % d)

    def _copy_path(self, text):
        try:
            self.clipboard_clear()
            self.clipboard_append(text)
            self.update_idletasks()
            return True
        except Exception:
            return False

    def on_copy_path(self):
        d = self.v_out.get().strip() or ensure_outdir('')
        if self._copy_path(d):
            self._log('ok', '已复制路径：%s' % d)
            self.lbl_state.configure(text='路径已复制')
        else:
            self._log('err', '复制失败，请手动记下：%s' % d)

    def _select_all(self, flag):
        self.tree.selection_set(self.tree.get_children() if flag else ())

    def _invert(self):
        alli = set(self.tree.get_children())
        self.tree.selection_set(list(alli - set(self.tree.selection())))

    def on_random_select(self):
        """从当前列表里随机挑 N 部（N = 「随机取样」后面的部数）"""
        rows = list(self.tree.get_children())
        if not rows:
            messagebox.showinfo('还没书目', '请先「① 扫描列表」')
            return
        try:
            n = max(1, min(len(rows), int(self.v_rcount.get())))
        except Exception:
            n = min(len(rows), 5)
        picked = random.sample(rows, n)
        self.tree.selection_set(picked)
        self.tree.see(picked[0])
        self._log('info', '随机选中 %d/%d 部' % (len(picked), len(rows)))

    def on_analyze(self):
        """抓一次当前地址，告诉你它是列表页 / 目录页 / 单篇，并给出判定依据"""
        url = self.v_entry.get().strip()
        if not url:
            messagebox.showwarning('缺少地址', '请先填「列表页」地址')
            return
        cfg = self._collect_cfg()
        self._log('info', '分析页面：%s' % url)
        self.btn_scan.configure(state='disabled')
        threading.Thread(target=self._do_analyze, args=(cfg, url), daemon=True).start()

    def _do_analyze(self, cfg, url):
        net = Fetcher(timeout=cfg['timeout'], retries=2,
                      proxy_kind=cfg['proxy_kind'], proxy_spec=cfg['proxy_spec'],
                      log=lambda lv, t: self.q.put(('log', lv, t)), rate=cfg.get('rate', 8))
        html = net.get(url)
        if not html:
            self.q.put(('log', 'err', '抓取失败：%s（%s）' % (url, net.last_error)))
            self.q.put(('analyze', None, None))
            return
        kind, zh, why, st = classify_page(html, url)
        title = page_title(html, prefer_doc_title=(kind != 'article')) or url
        guess = pick_adapter('auto', url, cfg['site'], net.get, html)
        lines = [
            '地址：%s' % url,
            '标题：%s' % title,
            '页面大小：%d 字节' % len(html),
            '',
            '【页面类型】%s' % zh,
            '判定依据：%s' % why,
            '',
            '统计：章节链接 %d ｜ 总链接 %d ｜ 标题带链接 %d ｜ 重复卡片 %d' % (
                st['chapters'], st['links'], st['head_links'], st['cards']),
            '      正文 %d 字 ｜ 正文占比 %.0f%% ｜ 段落 %d ｜ article 容器 %s' % (
                st['pure'], st['ratio'] * 100, st['paragraphs'], st.get('article_tag')),
            '      主正文容器 %d 字 ｜ 纯净度 %.0f%%' % (
                st['main_pure'], st['main_ratio'] * 100),
            '',
            '【自动模板】%s' % guess.label,
            '（自动识别就是按上面的规则挑模板的）',
        ]
        for ln in lines:
            self.q.put(('log', 'ok' if ln.startswith('【') else 'info', ln))
        self.q.put(('analyze', title, (zh, why, lines)))

    def _on_tree_dbl(self, _evt):
        sel = self.tree.selection()
        if not sel or not self.grabber:
            return
        iid = sel[0]
        if not iid.isdigit() or int(iid) not in self.grabber.by_iid:
            return
        book = self.grabber.by_iid[int(iid)]
        if book.get('keywords'):
            KeywordDialog(self, [(book, book['keywords'])])
            return
        path = book.get('path')
        if path and os.path.exists(path):
            try:
                os.startfile(path)
            except Exception:
                pass

    def _log(self, level, text):
        self.log.configure(state='normal')
        self.log.insert('end', '[%s] %s\n' % (time.strftime('%H:%M:%S'), text), level)
        self.log.see('end')
        self.log.configure(state='disabled')

    COLS = ('idx', 'kind', 'title', 'author', 'chapters', 'chars', 'heat', 'state')

    def _cell(self, iid, name):
        """按列名取单元格，避免以后加列时下标错位"""
        try:
            vals = self.tree.item(iid, 'values')
        except Exception:
            return ''
        i = self.COLS.index(name)
        return str(vals[i]) if i < len(vals) else ''

    # ---------- 配置采集 ----------
    def _collect_cfg(self):
        def num(var, dflt, lo, hi):
            try:
                return max(lo, min(hi, int(var.get())))
            except Exception:
                return dflt
        self.cfg.update({
            'site': self.v_site.get().strip() or 'https://zh.wikipedia.org',
            'entry': self.v_entry.get().strip(),
            'outdir': self.v_out.get().strip() or os.path.join(user_docs_dir(), '抓取输出'),
            'page_from': max(1, num(self.v_pf, 1, 0, 9999)),
            'page_to': num(self.v_pt, 0, 0, 9999),      # 0 = 自动翻到底
            'max_books': num(self.v_max, 20, 0, 99999),
            'book_workers': num(self.v_bw, 4, 1, 8),
            'chap_workers': num(self.v_cw, 10, 1, 24),
            'rate': num(self.v_rate, 8, 1, 40),
            'proxy_kind': self._label_kind(self.v_pkind.get()),
            'proxy_spec': self.v_pspec.get().strip(),
            'use_cache': bool(self.v_cache.get()),
            'with_header': bool(self.v_header.get()),
            'drop_repeat': bool(self.v_dedupe.get()),
            'auto_keywords': bool(self.v_autokw.get()),
            'save_keywords': bool(self.v_savekw.get()),
            'extra_keywords': self.v_kw.get().strip(),
            'open_with_shell': bool(self.v_openshell.get()),
            'formats': [k for k in ('txt', 'epub', 'html', 'md') if self.v_fmt[k].get()],
            'save_images': bool(self.v_imgs.get()),
            'max_images': num(self.v_maximg, 40, 0, 200),
            'crawl_depth': num(self.v_depth, 3, 1, 6),
            'crawl_pages': num(self.v_pages, 200, 10, 5000),
            'filter_words': self.v_fwords.get().strip(),
            'filter_scopes': [k for k in ('title', 'intro', 'body') if self.v_fscope[k].get()],
            'filter_sample': num(self.v_fsample, 3, 1, 30),
            'filter_mode': 'all' if self.v_fmode.get() == '全部命中' else 'any',
            'template': self._tpl_key(self.v_template.get()),
            'random_pick': bool(self.v_rand.get()),
            'random_count': num(self.v_rcount, 20, 1, 999),
            'cache_dir': (os.path.join(tempfile.gettempdir(), 'ContentGrabberCache')
                          if self.v_cache.get() else None),
        })
        if self.cfg['page_to'] and self.cfg['page_to'] < self.cfg['page_from']:
            self.cfg['page_to'] = self.cfg['page_from']
        if not self.cfg.get('max_books'):
            self.cfg['max_books'] = 99999      # 0 = 不限
        self._save_cfg()
        return dict(self.cfg)

    # ---------- 事件 ----------
    def on_scan(self):
        cfg = self._collect_cfg()
        if not cfg['entry']:
            messagebox.showwarning('缺少地址', '请填写列表页地址')
            return
        for iid in self.tree.get_children():
            self.tree.delete(iid)
        self.pbar.configure(value=0, maximum=1)
        self.lbl_prog.configure(text='0 / 0 章')
        self.grabber = Grabber(self.q, cfg)
        if cfg['proxy_kind'] not in ('none',) and not self.grabber.net.proxy:
            self._log('warn', '代理未生效（设置不完整或系统未启用代理），本次走直连')
        self._set_running(True)
        self._auto_select = True
        self.worker = threading.Thread(
            target=self.grabber.scan,
            args=(cfg['entry'], cfg['page_from'], cfg['page_to'], cfg['max_books']),
            daemon=True)
        self.worker.start()

    def on_download(self):
        if not self.grabber or not self.grabber.books:
            messagebox.showwarning('还没扫描', '请先点「① 扫描列表」')
            return
        sel = self.tree.selection()
        if not sel:
            if not messagebox.askyesno('未选择', '没有选中任何书，是否下载全部？'):
                return
            sel = self.tree.get_children()
        idxs = [int(i) for i in sel if i.isdigit()]
        self.grabber.cfg = self._collect_cfg()
        self.grabber.net.proxy = parse_proxy(self.cfg['proxy_kind'], self.cfg['proxy_spec'])
        self._set_running(True)
        self.worker = threading.Thread(target=self.grabber.download, args=(idxs,), daemon=True)
        self.worker.start()

    def on_keywords(self):
        if not self.grabber or not self.grabber.books:
            messagebox.showwarning('还没扫描', '请先「① 扫描列表」并下载')
            return
        sel = self.tree.selection() or self.tree.get_children()
        idxs = [int(i) for i in sel if i.isdigit()]
        self.grabber.cfg = self._collect_cfg()
        self._set_running(True)
        self.worker = threading.Thread(target=self.grabber.extract_keywords,
                                       args=(idxs, False), daemon=True)
        self.worker.start()

    def on_test_proxy(self):
        cfg = self._collect_cfg()
        self._log('info', '测试连接：%s' % cfg['site'])
        self.btn_scan.configure(state='disabled')
        threading.Thread(target=self._do_test_proxy, args=(cfg,), daemon=True).start()

    def _do_test_proxy(self, cfg):
        net = Fetcher(timeout=cfg['timeout'], retries=2,
                      proxy_kind=cfg['proxy_kind'], proxy_spec=cfg['proxy_spec'],
                      log=lambda lv, t: self.q.put(('log', lv, t)),
                      rate=cfg.get('rate', 8))
        t0 = time.time()
        page = net.get(cfg['site'])
        ms = int((time.time() - t0) * 1000)
        px = net.proxy
        who = ('%s://%s:%s' % (px['kind'], px['host'], px['port'])) if px else '直连'
        if page:
            m = re.search(r'<title>(.*?)</title>', page, re.S)
            title = strip_tags(m.group(1)) if m else ''
            self.q.put(('log', 'ok', '连通 · %s · %d ms · %d 字节 · %s' % (
                who, ms, len(page), title[:40])))
            self.q.put(('proxyok', who, None))
        else:
            self.q.put(('log', 'err', '不通 · %s · %d ms · %s' % (
                who, ms, net.last_error)))
            self.q.put(('proxyok', None, None))

    def on_stop(self):
        if self.grabber:
            self.grabber.stop_flag.set()
            self._log('warn', '正在停止…')
            self.btn_stop.configure(state='disabled')

    def _set_running(self, flag):
        self.btn_scan.configure(state='disabled' if flag else 'normal')
        self.btn_dl.configure(state='disabled' if flag or not self.grabber else 'normal')
        self.btn_kw.configure(state='disabled' if flag or not self.grabber else 'normal')
        self.btn_stop.configure(state='normal' if flag else 'disabled')
        self.lbl_state.configure(text='运行中…' if flag else '就绪')

    def _on_close(self):
        if self.worker and self.worker.is_alive():
            if not messagebox.askyesno('退出', '任务还在跑，确定退出？'):
                return
            if self.grabber:
                self.grabber.stop_flag.set()
        self._save_cfg()
        self.destroy()

    # ---------- 消息泵 ----------
    def _pump(self):
        try:
            deadline = time.time() + 0.35
            while time.time() < deadline:
                try:
                    msg = self.q.get_nowait()
                except queue.Empty:
                    break
                self._handle(msg)
        except Exception:
            pass                      # 任何 UI 异常都不许打断消息泵
        finally:
            self.after(80, self._pump)

    def _handle(self, msg):
        kind = msg[0]
        a = msg[1] if len(msg) > 1 else None
        b = msg[2] if len(msg) > 2 else None
        if kind == 'log':
            self._log(a, b)
        elif kind == 'row':
            iid = str(a)
            fields = b or {}
            if self.tree.exists(iid):
                cur = list(self.tree.item(iid, 'values'))
                order = ('idx', 'kind', 'title', 'author', 'chapters', 'chars', 'heat', 'state')
                for k, v in fields.items():
                    if k in order:
                        cur[order.index(k)] = v
                self.tree.item(iid, values=cur)
            else:
                row = {'idx': '', 'kind': '', 'title': '', 'author': '', 'chapters': '',
                       'chars': '', 'heat': '', 'state': '待下载'}
                row.update(fields)
                self.tree.insert('', 'end', iid=iid,
                                 values=tuple(row[k] for k in
                                              ('idx', 'kind', 'title', 'author', 'chapters',
                                               'chars', 'heat', 'state')))
        elif kind == 'clear':
            for iid in self.tree.get_children():
                self.tree.delete(iid)
        elif kind == 'status':
            self.lbl_state.configure(text=a)
        elif kind == 'progress':
            if b:
                self.pbar.configure(maximum=b)
            self.pbar.configure(value=a)
            total = int(float(self.pbar['maximum']))
            rate = ''
            if self.grabber and self.grabber.t0:
                el = time.time() - self.grabber.t0
                if el > 0.5 and a:
                    rate = ' · %.1f 章/秒' % (a / el)
            self.lbl_prog.configure(text='%d / %d 章%s' % (a, total, rate))
        elif kind == 'busy':
            self._set_running(bool(a))
            if not a and self._auto_select:
                self._auto_select = False
                bf = getattr(self.grabber, 'book_filter', None) if self.grabber else None
                rows = self.tree.get_children()
                if bf and bf.active:
                    hits = [i for i in rows if '命中' in self._cell(i, 'state')
                            and not self._cell(i, 'state').startswith('未命中')]
                    self.tree.selection_set(hits)
                else:
                    self.tree.selection_set(rows)
        elif kind == 'keywords':
            books = [x for x in (a or []) if x[1]]
            if books:
                KeywordDialog(self, books)
        elif kind == 'proxyok':
            self.btn_scan.configure(state='normal')
            self.lbl_proxy.configure(text=('通道：' + a) if a else '通道不可用')
        elif kind == 'analyze':
            self.btn_scan.configure(state='normal')
            if b:
                zh, why, lines = b
                self.lbl_state.configure(text='分析完成：%s' % zh)
                try:
                    win = tk.Toplevel(self)
                    win.title('页面分析结果')
                    win.geometry('640x420')
                    txt = scrolledtext.ScrolledText(win, font=('Microsoft YaHei UI', 9),
                                                    wrap='word')
                    txt.pack(fill='both', expand=True, padx=8, pady=8)
                    txt.insert('end', '\n'.join(lines))
                    txt.configure(state='disabled')
                except Exception:
                    pass


# ══════════════════════════════════════════════════════════════════
# 八、命令行自检
# ══════════════════════════════════════════════════════════════════
def selftest(entry, n_books=4, n_chap=3):
    class _Tee:
        def __init__(self, *streams):
            self.streams = [s for s in streams if s]

        def write(self, s):
            for st in self.streams:
                try:
                    st.write(s)
                    st.flush()
                except Exception:
                    pass

        def flush(self):
            for st in self.streams:
                try:
                    st.flush()
                except Exception:
                    pass

    try:
        logf = io.open(os.path.join(HERE, 'selftest.log'), 'w', encoding='utf-8')
        sys.stdout = _Tee(sys.stdout, logf)
    except Exception:
        pass
    net = Fetcher(timeout=25, retries=3, proxy_kind='system',
                  log=lambda lv, t: print('  [%s] %s' % (lv, t)))
    base = '%s://%s' % (urllib.parse.urlsplit(entry).scheme, urllib.parse.urlsplit(entry).netloc)
    probe = net.get(entry)
    ad = pick_adapter('auto', entry, base, net.get, probe)
    if ad.key == 'wiki':
        net.ua = WIKI_UA
    print('站点模板：%s' % ad.label)
    t0 = time.time()
    page1 = probe if ad.list_url(1) == entry else net.get(ad.list_url(1))
    items = ad.list_items(page1 or '', 1)
    print('列表页 %d 条，用时 %.2fs' % (len(items), time.time() - t0))
    for rel, ta in items[:n_books]:
        page = net.get(ad.overview_url(rel))
        ov = ad.overview(page, rel) if page else None
        if not ov:
            print('解析失败：', rel)
            continue
        chaps = ov['chapters'] or [(rel, '')]
        single = not ov['chapters']
        kind, why = detect_type(ad.overview_url(rel), page or '')
        print('《%s》 类型:%s（%s） 章节:%d %s' % (
            ov['title'][:40], kind, why or '-', len(chaps), '（单页）' if single else ''))
        filt = AdFilter()
        t1 = time.time()
        texts = []
        for cu, cname in chaps[:n_chap]:
            if single and ad.key in ('chapter', 'article', 'list', 'crawl'):
                cp = page
            else:
                cp = net.get(ad.chapter_url(cu))
            ctitle, ps = ad.chapter(cp or '')
            body = [filt.clean(p) for p in ps]
            body = [b for b in body if b]
            texts.extend(body)
            print('   %s → %d 段' % (ctitle or cname or '正文', len(body)))
        dt = time.time() - t1
        n = min(n_chap, len(chaps))
        print('   去噪：整段 %d、尾切 %d；抓 %d 段耗时 %.2fs' % (
            filt.n_line, filt.n_trim, n, dt))
        kws = KeywordExtractor(topn=12).extract('\n'.join(texts))
        print('   关键词：%s' % '、'.join('%s(%d)' % (w, c) for w, c in kws))
        print('   正文首段：%s' % (texts[0][:80] if texts else '（空）'))
    print('总用时 %.2fs' % (time.time() - t0))


def main():
    if '--selftest' in sys.argv:
        entry = 'https://zh.wikipedia.org/wiki/Category:中国历史'
        for a in sys.argv[1:]:
            if a.startswith('http'):
                entry = a
        selftest(entry)
        return
    app = App()
    app.mainloop()


if __name__ == '__main__':
    main()
