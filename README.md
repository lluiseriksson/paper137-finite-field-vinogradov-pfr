# Small-Characteristic Collapse, Composite-Degree Stabilizer Defects, Exact Discrete Phase Sharpening, and Strict PFR-Flattening Optimization for Finite-Field Vinogradov Systems

**Author:** Lluis Eriksson  
**License:** MIT (code & formalization) / CC-BY-4.0 (manuscript)

## Overview

Extending Mark Lewko's breakthrough on finite-field Vinogradov systems and two-source extractors (`arXiv:2611.34837v1`, November 2026), this repository establishes four sharp, machine-checked results backed by 20 constructive Lean 4.36.0 theorems (zero `sorry`, zero `Classical.choice`, zero warnings), an AST-audited zero-float exact-rational verifier emitting 16 SHA-256 certificates, and 56 adversarial tests:

1. **Small-Characteristic Vinogradov Collapse & Trace Nullification:** Proves universal characteristic-2 collapse from $\rho = \frac{1}{k+1}$ up to $\rho = \frac{1}{2}$ for *every* $k \ge 1$ (even and odd), exact small-$p$ thresholds $\rho_p^*(k) > \frac{1}{k+1}$ ($\rho_3^*(3) = 1/2$, $\rho_3^*(4) = 1/3$, $\rho_3^*(5) = 3/14$, $\rho_3^*(6) = 1/3$), and exact Frobenius trace collapse $\Lambda_{p,k,j}(\lambda)$ with total nullification $\operatorname{Tr}(z + z^2) \equiv 0$ on $\mathbb{F}_{2^n}$ and cubic annihilation in $\mathbb{F}_9$.
2. **Exact Discrete Phase Sharpening & Composite-$n$ Stabilizer Defect:** Proves exact closed-form $2R(k,h,n) = m(m+1)(h-1) + 2m + 2(k-m)n$, halving Lewko's endpoint error from $+k$ to the sharp ceiling $+k/2$, proves $\operatorname{lcm}$-closure of the coprime auxiliary field $b_{\mathrm{coprime}}$, and isolates the exact Hou–Leung–Xiang stabilizer defect $(j-1)(m-1) > 0$ on $U = \operatorname{span}_{\mathbb{F}_{p^m}}\{1, \theta, \dots, \theta^{h'-1}\}$ in the unsaturated regime $1 + j(h-1) \le n$ (plus subfield barrier $\rho \le 1/p_{\min}(n)$).
3. **Strict Decoupled PFR-Flattening Optimization:** Decoupling $(a, \delta, \varepsilon_0) = (\frac{k}{2} + \frac{5}{8}D\gamma_0, \frac{1}{4}\gamma_0, \frac{1}{8}\gamma_0)$ simultaneously increases $\eta$ ($\eta_{\mathrm{opt}} = \frac{5D-2}{8}\gamma_0 > \eta_{\mathrm{Lewko}}$, giving $[\frac{13}{48}, \frac{5}{16})$ at $\gamma_0 = \frac{1}{2D}$ and $> \frac{13}{64} > \frac{3}{16}$ at Lewko's finite-$p$ threshold vs. Lewko's $1/8$ floor) AND halves $t$ ($t_{\mathrm{opt}} \le \lceil t_{\mathrm{Lewko}}/2\rceil$), reducing $s = 2^t$ to $O(\sqrt{s_{\mathrm{Lewko}}})$ and $s^2 = 4^t$ to $O(s_{\mathrm{Lewko}})$.
4. **Characteristic-2 Affine-Span Defect & Sharpened 4-Term TV Bridge:** Proves $\dim_{\mathbb{F}_2}\operatorname{aff}(P_2(I_h \times I_h)) \le \min(n-1, 3h-2) < \min(n, 4h-3)$ (exact dimensions $(0, 2, 4, 4, 4)$ in $\mathbb{F}_{2^5}$) alongside exact finite-difference breakdown and the sharpened 4-term signed Lemma 23 TV lower bound with factor $(2 - |A|/N)(2 - |B|/N) \le 4$.

## Quick Verification

```bash
lean -DwarningAsError=true lean/VinogradovSmallCharPFR.lean
python verification/verify_vinogradov_pfr.py
pytest -q tests/test_adversarial.py
```
