# Prescribed-Block Short-Interval Smooth Mirsky–Estermann Squarefree-Shifted Prime Goldbach

Self-contained ArXiv manuscript, 100% pure-standard-library Python verification suite, and standalone zero-axiom Lean 4.36.0 kernel certificate establishing **100% unconditional prescribed-block short-interval full asymptotics** for smooth binary Goldbach representations
$$N = p + s \qquad \bigl(p \le H = X^\eta,\; \mu^2(p + a) = 1,\; s \in \mathcal{S}(X, y)\bigr)$$
over connected macroscopic blocks $N \in [X, X + X^\theta]$ across **all four residue classes $N \bmod 4$** for every nonzero integer shift $a \in \mathbb{Z} \setminus \{0\}$, together with **pointwise short-interval ternary asymptotics** $N = p_1 + p_2 + s$ ($p_1, p_2 \le N^\eta$, $\mu^2(p_i + a) = 1$) valid for *every* sufficiently large integer $N$ (zero exceptional set), uniformly across the Vinogradov–Korobov smoothness range $\exp(C_0(\log X)^{2/3}(\log\log X)^{4/3}) \le y \le 2X$.

**Zero unrefereed dependencies**: every analytic input in `paper/refs.bib` is strictly peer-reviewed (100% live Crossref `200 OK` journal/book DOIs, zero preprints in `paper/refs.bib`).

## Main Theorems

1. **Inner Major-Arc Pruning & Bombieri–Vinogradov $\tau(q)$ Hazard Resolution (Theorem 1.1 & Section 2)**:
   - Expands $\mu^2(p + a) = \sum_{d^2 \mid (p+a)} \mu(d)$ with Bombieri–Vinogradov truncation $d \le D = H^{1/4-\varepsilon}$ strictly on pruned **inner major arcs** $r \le R := (\log X)^C$ where $\tau(r) \ll (\log X)^\varepsilon$ and $\mathrm{lcm}(r, d^2) \le r D^2 \le H^{1/2-\varepsilon}$ stays safely inside the unconditional Bombieri–Vinogradov range.
   - Folds the entire intermediate annulus $(\log X)^C < r \le Q_0 = \exp(c_1\sqrt{\log X})$ cleanly into the minor arcs via unweighted smooth $r^{-\alpha_1}$ decay paired with elementary Parseval $L^2$ decoupling of $S_{\mathrm{sqf},a}(H; \alpha)$ ($\int_0^1 |S_{\mathrm{sqf},a}(H; \alpha)|^2\,d\alpha \ll H\log H$), yielding **100% unconditional full asymptotics** with **zero polynomial thinning ($\delta = 0$)**, **strictly sub-$\sqrt{X}$ binary threshold $\eta_{\min}^{\mathrm{bin}} = 0.45 < \frac{1}{2}$**, and **pointwise ternary threshold $\eta_{\min}^{\mathrm{tern}} = 0.60$** at $(\theta, v) = (\frac{3}{4}, 10)$.

2. **Exact Non-Squarefree $q^2$-Modulus Coupled Singular Series (Theorem 1.2 & Section 3)**:
   - Breaks the classical $\mu(q^2) = 0$ vanishing of prime exponential sums on non-squarefree moduli: for every prime $q \nmid a$, the single excluded residue class $p \equiv -a \pmod{q^2}$ yields non-vanishing $q^2$-level major-arc weight $\tau_{p,a}(b/q^2) = -e(-ba/q^2)/(q^2 - q - 1)$, coupling to the $q^2$-level smooth weight $q^{-\alpha_1}\mu_{\mathrm{unw}}(q; \alpha_1)$.
   - Derives the exact closed-form local singular factor
     $$\sigma_{q,a}^{\mathrm{bin}}(N; \alpha_1) = 1 - \frac{\mu_{\mathrm{unw}}(q; \alpha_1)}{q^2 - q - 1}\Bigl(q\,c_q(N) + c_q(N + a) + q^{-\alpha_1}\,c_{q^2}(N + a)\Bigr)$$
     (and its exact ternary analogue), distinguishing $q \mid a$, $q \mid N$, $q \nmid N(N+a)$, $q \parallel (N+a)$, and $q^2 \mid (N+a)$, explaining the measurable $q^2 = 9$ suppression dip when $9 \mid (N + 2)$ (`317.70` vs. `342.46`, ratio `0.9277`), and proving strict positivity across all admissible $N$ (via the exact algebraic factorization $q - 2 + x - (q-1)x^2 = (1-x)((q-1)x + q - 2) > 0$) and exact unit-mean conservation over $N \bmod q^2$.

3. **Odd-Shift vs. Even-Shift $2$-Adic Dichotomy & All-4 Mod-4 Positivity (Theorem 1.3 & Section 4)**:
   - Rigorously separates **odd shifts $a$**—density $\mathbf{A}(a) = \mathbf{A}\prod_{q \mid a}(1 - \frac{1}{q(q-1)})^{-1}$ containing the $2$-adic factor $\frac{1}{2}$ ($\mathbf{A} \approx 0.37396$) and enforcing a `100%` $p \equiv 2 - a \pmod 4$ lock (`3,572` primes for $a = +1$ all $\equiv 1 \pmod 4$; `3,598` for $a = -1$ all $\equiv 3 \pmod 4$ up to $H = 10^5$), where unweighted smooth $s \in \mathcal{S}(X, y)$ preserves strict positivity across **all four** residue classes $N \bmod 4$ (`[502490, 786005, 503412, 590080]` on $200$-smooth $\le 10^4$, even balance `1.0018x`, odd ratio `1.3320x` matching $\frac{1}{2^{\alpha_1}-1} \to 1^+$ on VK)—from **even shifts $a$** (doubled density $2\mathbf{A}(a)$, e.g. $2\mathbf{A} \approx 0.74791$ for $a = \pm 2$ and $\frac{12}{5}\mathbf{A} \approx 0.89749$ for $a = +6$, with zero mod-4 lock and balanced `50/50` primes mod 4).

4. **Zero-Saddle-Shift VK Parseval Closure & $q^2$-Modulus Siegel Clearance (Theorem 1.4, Proposition 5.1 & Section 5)**:
   - Establishes that placing $\mu^2(p + a) = 1$ strictly on the full initial prime channel $[1, H]$ preserves complete multiplicativity of $\mathbf{1}_{P^+(s)\le y}$ (contrasted against strict non-multiplicativity of $\mu^2(n + a)$) and leaves $\alpha_1(X, y)$ completely unshifted, preserving the full **`75.70x`** Vinogradov–Korobov Parseval margin at $\log X = 10^{12}$ and **`652.08x`** at $\log X = 10^{18}$.
   - Extends unweighted smooth local Siegel clearance at **$p_{\mathrm{clear}} = 3$** cleanly across **both** $q$-level ($B_{\mathrm{unw}}(q; \alpha_1) = \frac{q(q^{1-\alpha_1}-1)}{(q-1)^2}$) and $q^2$-level ($B_{\mathrm{sqf}}(q; \alpha_1) = \frac{\mu_{\mathrm{unw}}(q;\alpha_1)}{q^2-q-1}(q^2 + (q-1)(1+q^{1-\alpha_1}))$) local character twists, both tending to $0 < \frac{1}{2}$ on VK (`B_unw(3; 0.99) = 0.00829`, `B_sqf(3; 0.99) = 0.01439`, certified across `120` brute-force $q^2$-Siegel cases + `90` classical $q$-Siegel cases).

## Strict Scope Separation: Machine Checks vs. Analytic Proofs

| Layer | Exact Scope Checked / Proved | Explicitly Outside Scope |
| :--- | :--- | :--- |
| **`lean/PrescribedBlockSmoothMirskyEstermannGoldbach.lean`** | Standalone Lean 4.36.0 (`0` imports, `0` Mathlib, `0` `sorry`, `0` `omega`/`rw`/`simp`, literally `[]` zero axioms on all 8 theorems): certifies exact zero-thinning sub-$\sqrt{X}$ binary/ternary exponents ($\eta_{\min}^{\mathrm{bin}} = \frac{9}{20} < \frac{1}{2}$, $\eta_{\min}^{\mathrm{tern}} = \frac{3}{5}$), Bombieri–Vinogradov truncation $D = H^{1/4-\varepsilon}$ with strict BV margin and $\tau(120)=16$ / primorial divisor hazard; exact Artin local factors and shift multipliers ($\mathbf{A}(\pm 2)/\mathbf{A} = 2$, $\mathbf{A}(\pm 6)/\mathbf{A} = \frac{12}{5}$) matching $H = 10^5$ counts; exact non-squarefree $q^2$-modulus coupled singular-series unit-mean conservation, factored Case-4 strict positivity, and $q^2 = 9$ suppression dip at $q \in \{3, 5, 7\}$; exhaustive odd-shift vs. even-shift mod-4 dichotomy on all odd primes $\le 250$ plus exact $2$-adic density conservation and odd ratio $\frac{1}{2^{\alpha_1}-1} \to 1$; unshifted VK Parseval margins (`> 75.69x` at $10^{12}$, `> 652.07x` at $10^{18}$); both $q$-level and $q^2$-level Siegel clearance at $p_{\mathrm{clear}} = 3$; complete multiplicativity of $\mathbf{1}_{P^+(s)\le 11}$ across $576$ pairs vs. non-multiplicativity of $\mu^2(n+a)$; and finite smooth binary (`13`-smooth for $a=+1$, `11`-smooth for $a=+2$) and ternary (`7`-smooth) Goldbach positivity across all four mod-4 classes on $[20, 180]$ / $[25, 180]$. | Does **not** formalize infinite asymptotics ($X, N \to \infty$), Bombieri–Vinogradov / Siegel–Walfisz error estimates, Hildebrand–Tenenbaum saddle asymptotics, Guth–Maynard large-value bounds, or circle-method integrals. |
| **`python/verify_prescribed_block_smooth_mirsky_estermann_goldbach.py`** | 100% pure-stdlib (`python -I`, zero third-party packages, zero `PIL`): verifies Mirsky–Estermann Artin densities across 5 shifts $a \in \{+1, -1, +2, -2, +6\}$ up to $H = 10^5$ (`3,572`, `3,598`, `7,191`, `7,174`, `8,614`), inner-arc $\tau(r)$ vs. outer-arc primorial growth, and Parseval $L^2$ scaling; verifies the exact $q^2$-modulus coupled binary & ternary master formulas against direct mod-$q^2$ probabilistic expectation across $q \in \{2, 3, 5, 7\}$ (`err < 1e-13`) plus empirical $q^2 = 9$ dip (`0.9277`); verifies odd-shift `100%` mod-4 lock vs. even-shift `50/50` balance and all-4-class mod-4 smooth Goldbach counts (`[502490, 786005, 503412, 590080]`, even `1.0018x`, odd `1.3320x`); verifies unshifted VK margins (`75.70x` at $10^{12}$, `652.08x` at $10^{18}$), complete multiplicativity on $10{,}000$ pairs, and `210` brute-force $q$- and $q^2$-Siegel cases (`90` $q$-level + `120` $q^2$-level); runs `16` independent 50-digit `Decimal` manuscript audits; runs static LaTeX/BibTeX/live-Crossref (`69/69` DOIs)/zero-preprint/zero-blacklist/zero-PII audits across all 9 files; and executes live Lean 4.36.0 kernel verification. | Bounded finite computations do **not** prove universal analytic statements for arbitrary $X, N \to \infty$. |
| **`paper/main.tex`** | Contains all complete, unconditional human-readable analytic proofs of Theorems 1.1–1.4 and Proposition 5.1 built exclusively on the 69 strictly peer-reviewed references in `paper/refs.bib`. | External analytic theorems are cited from peer-reviewed journals/books; unrefereed preprints are excluded from `paper/refs.bib`. |

## Repository Layout

- `README.md` — Package overview, main theorems, strict scope separation, and reproduction commands
- `CITATION.cff` — Standard CFF 1.2.0 citation metadata
- `LICENSE` — MIT License
- `.gitignore` — Clean build/cache ignore rules
- `paper/main.tex` — Complete self-contained ArXiv LaTeX manuscript
- `paper/refs.bib` — 69 strictly peer-reviewed BibTeX entries (100% live Crossref `200 OK` DOIs, zero preprints)
- `lean/PrescribedBlockSmoothMirskyEstermannGoldbach.lean` — Standalone zero-Mathlib Lean 4.36.0 kernel certificate (8/8 theorems, `< 15s`, literally `[]` zero axioms)
- `python/verify_prescribed_block_smooth_mirsky_estermann_goldbach.py` — 100% pure-stdlib Python verifier
- `python/README.md` — Verification suite guide

## Quick Reproduction

```bash
lean lean/PrescribedBlockSmoothMirskyEstermannGoldbach.lean
python -I python/verify_prescribed_block_smooth_mirsky_estermann_goldbach.py
```
