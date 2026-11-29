# Charged Horizon AdS Inequality

A mathematical proof of the negative-cosmological-constant case of the Gabach Clément–Reiris–Simon area–angular momentum–charge conjecture.

## Main Result

For stable, axisymmetric spherical horizons satisfying the charged dominant energy condition,

$$
J^2+\frac{Q^4}{4}\leq
\frac{A^2}{64\pi^2}
\left[
\left(1-\frac{\Lambda A}{4\pi}\right)
\left(1-\frac{\Lambda A}{12\pi}\right)
-\frac{2\Lambda Q^2}{3}
\right],
\qquad \Lambda\leq0.
$$

Equality is attained by extremal Kerr–Newman–AdS horizons.

## Mathematical Approach

The proof combines horizon stability, an exact gravitational calibration, and an electromagnetic transformation that converts the signed angular momentum contribution into a nonnegative derivative square.

The argument covers arbitrary admissible horizon profiles and determines the intrinsic equality geometry.

## Repository Contents

- `ChargedHorizonAdS_Paper-2.pdf` — Research manuscript
- `ChargedHorizonAdS(1).lean` — Lean formalization

## Formal Verification

The Lean source was compiled successfully with Lean 4.24.0 and Mathlib, without `sorry` or additional axioms.

It verifies the electromagnetic integral estimate, normalized horizon-profile inequality, and equality ODE identity. The geometric reduction is established in the accompanying manuscript.

To verify the source within a compatible Mathlib project:

    lake env lean ChargedHorizonAdS(1).lean

## Research Status

Complete analytical proof submitted for independent mathematical review. No claim of peer-reviewed acceptance or priority is made.

## References

- Gabach Clément, Reiris and Simon (2015):
  https://arxiv.org/abs/1501.07243
- Hennig (2014):
  https://arxiv.org/abs/1402.5198
