# Verification Suite Guide

This folder contains the standalone 100% pure-standard-library Python verification suite for:

> *Prescribed-Block Short-Interval Smooth Mirsky–Estermann Squarefree-Shifted Prime Goldbach*

## Requirements

- **Python 3.10+** (100% pure standard library only — zero third-party packages, zero `PIL`/`numpy`/`scipy`; runs cleanly under `python -I`).
- **Lean 4.36.0** (`lean` on `PATH`) for live kernel verification of `../lean/PrescribedBlockSmoothMirskyEstermannGoldbach.lean`.
- Optional network access for live Crossref DOI verification of every peer-reviewed entry in `../paper/refs.bib` (pass `--offline` to skip network queries while keeping all local algebraic, numerical, high-precision `Decimal`, static, zero-PII, and Lean 4 checks active).

## Running Verification

From the repository root:

```bash
python -I python/verify_prescribed_block_smooth_mirsky_estermann_goldbach.py
```

Or run the Lean 4 kernel certificate directly:

```bash
lean lean/PrescribedBlockSmoothMirskyEstermannGoldbach.lean
```

## Scope and Checks Performed

All checks below verify finite algebraic identities, bounded numerical instances, 50-digit `Decimal` inequality margins in `paper/main.tex`, static integrity, and the finite Lean 4.36.0 kernel certificate. They complement—and do not replace—the infinite analytic proofs in `paper/main.tex`.

1. **Inner Major-Arc Pruning, Artin Shift Densities & Zero-Thinning Thresholds (R1)**: Verifies Mirsky–Estermann shifted-prime counts up to $H = 10^5$ across 5 shifts $a \in \{+1, -1, +2, -2, +6\}$ (`3,572`, `3,598`, `7,191`, `7,174`, `8,614`), verifies exact Artin density convergence ($\mathbf{A} = 0.37396$, $2\mathbf{A} = 0.74791$, $\frac{12}{5}\mathbf{A} = 0.89749$), checks Parseval $L^2$ scaling $\sum (\log p)^2 \asymp \mathbf{A}(a) H \log H$, verifies inner-arc $\tau(r)$ vs. outer-arc primorial divisor growth, and certifies zero thinning ($\delta = 0$, $\eta_{\min}^{\mathrm{bin}} = 0.45 < \frac{1}{2}$, $\eta_{\min}^{\mathrm{tern}} = 0.60$).
2. **Exact Non-Squarefree $q^2$-Modulus Coupled Singular Series & $q^2 = 9$ Dip (R2)**: Verifies the closed-form binary and ternary $q^2$-coupled singular-series master formulas against direct mod-$q^2$ probabilistic expectation across $q \in \{2, 3, 5, 7\}$ and $\alpha_1 \in \{0.75, 0.85, 0.95, 0.99\}$ (exact match `< 1e-13`, exact unit-mean conservation `< 1e-14`, strict positivity across all 4 congruence cases) and reproduces the empirical $q^2 = 9$ suppression dip for $a = +2$ on $200$-smooth $s \le 10^4$ (`317.70 / 342.46 = 0.9277`).
3. **Odd-Shift vs. Even-Shift $2$-Adic Dichotomy & All-4 Mod-4 Positivity (R3)**: Certifies `100%` $p \equiv 1 \pmod 4$ lock for $a = +1$, `100%` $p \equiv 3 \pmod 4$ lock for $a = -1$, and balanced `50/50` split for $a = \pm 2, +6$; certifies strict positivity across all four mod-4 residue classes for $a = +1$ binary smooth Goldbach on $200$-smooth $s \le 10^4$ (`[502490, 786005, 503412, 590080]`, even ratio `1.0018x`, odd ratio `1.3320x`) and verifies exact $2$-adic density conservation and monotone convergence $\frac{1}{2^{\alpha_1}-1} \to 1^+$ on VK.
4. **Zero-Saddle-Shift VK Parseval Closure & $q / q^2$-Modulus Siegel Clearance (R4)**: Verifies unshifted VK margins (`75.70x` at $\log X = 10^{12}$, `652.08x` at $\log X = 10^{18}$), complete multiplicativity of $\mathbf{1}_{P^+(s)\le y}$ on $10{,}000$ pairs vs. non-multiplicativity of $\mu^2(n+a)$, and `210` brute-force local Siegel character-sum cases (`90` $q$-level cases with `max_ratio = 1.000000` plus `120` $q^2$-level squarefree-shifted cases confirming immediate clearance at $p_{\mathrm{clear}} = 3$).
5. **High-Precision 50-Digit `Decimal` Manuscript Audit**: Independently audits 16 numerical constants, Artin ratios, $q^2$-coupled factors, $2$-adic ratios, Siegel thresholds, and VK margins in `paper/main.tex` using 50-digit `decimal.Decimal` arithmetic.
6. **Static LaTeX, BibTeX, Live Crossref, Blacklist & Split-Literal Zero-PII Audit**: Verifies `0` undefined refs/cites, `0` unused bib keys, balanced environments, synced citation count (`69`), `100%` live Crossref `200 OK` peer-reviewed DOIs (`0` preprints, `0` blacklisted references), and `0` raw PII hits across all 9 package files.
7. **Live Lean 4.36.0 Literally Zero-Axiom Kernel Check**: Compiles `lean/PrescribedBlockSmoothMirskyEstermannGoldbach.lean` in `< 15s` and verifies `EXIT=0`, 8/8 theorems, zero forbidden tokens (including `omega`, `rw`, `simp`, `sorry`, `native_decide`, `import`), and literally `does not depend on any axioms` on every theorem.
