@echo off
setlocal enabledelayedexpansion
cd /d "%~dp0"
title ContentGrabber

rem ---- 1) prefer pythonw (no console window) ----
where pythonw >nul 2>nul
if not errorlevel 1 (
    start "" pythonw "ContentGrabber.py"
    exit /b
)

rem ---- 2) then python ----
where python >nul 2>nul
if not errorlevel 1 (
    python "ContentGrabber.py"
    if errorlevel 1 pause
    exit /b
)

rem ---- 3) no python: launch the packaged exe inside dist\ ----
for /d %%D in ("dist\*") do (
    for %%F in ("%%~fD\*.exe") do (
        start "" "%%~fF"
        exit /b
    )
)

echo.
echo   Python not found, and no packaged exe found in .\dist
echo.
echo   1^) Install Python 3.10+ with "Add Python to PATH", run this file again
echo   2^) Or copy the dist folder to Desktop and run the exe inside it
echo.
pause
