module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.Exp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.AF.Matrix

/-!
# FP approximation calculus

Back-end for constructing approximation procedures in Volume/Recovery problems.

These lemmas are **not** aiming at fine-grained complexity. Rather, which
mathematical operations in a proposed procedure should we be happy employing as
"black boxes" due to the existence of a polynomial-time approximator? We have lots
of flexibility on the exact choice of approximator and the exact polynomial (we can
even use constants we know are FP-approximable but with no explicit code or bound on the
polynomial!). But care is needed e.g. around poles and for expansions of determinants.

Here polynomial time means *in the
[grammar for exact data](../../../../../BSDSpec/FP/FP.lean)*.
Translation **from** that grammar to Turing polynomial time is external
and has not been formalized. The bit-cost argument proceeds by induction
on the grammar, encoding naturals in unary and reduced fractions as
pairs of binary integers. In bounded recursion the step count is unary,
one algorithm handles all steps, and clipping bounds the bit length
of each integer prepended to the list. To compute a characteristic
polynomial of degree n, evaluate `det(XI − A)` at n+1 consecutive
integers and interpolate. Exact elimination with pivoting uses ratios
of minors of polynomial bit length.

This file tours the FP approximation techniques; there is
no appeal here to naive closure of polynomial-time computation under analysis —
the closure properties are proved in Lean from this grammar on exact data.

* In [Basic](../../../../../BSDSpec/FP/Basic.lean),
  `AR`, `AC` mean polynomial-time approximation to precision requested
  in **unary**, absolute error 2^(-n). Check input encodings; this is a very
  specific form of uniformity. Compare `FR`, `FC` (exact rationals / Gaussian rationals).
  `FE.af` moves from exact to approx. To prove approximability by reducing to
  an approximation scheme, `AF.limit`. To extract an approximation scheme,
  `AF.approx` (or destruct approximability to get it on coded types).
* Unary bounds can be large *polynomials*. `AF.size`: FP computation at
  coarse precision yields a unary budget function b bounding the magnitude
  by 2^b. This lets us form products even of variable length by budgeting
  more precision.
  For instance see [Matrix](../../../../../BSDSpec/FP/AF/Matrix.lean):
  determinant, variable dimension.
* [Bisect](../../../../../BSDSpec/FP/Bisect.lean):
  approximate a real by inexact comparisons with a rational midpoint
  (two-sided error controlled), using bounded recursion on an integer state.
  Also `bracket`/`bracketLinear` for robust real tests on rational brackets.
  Square root (no hypotheses). Regularize reciprocal, exact outside a tiny disk.
* [Constants](../../../../../BSDSpec/FP/AF/Constants.lean):
  algebraics by this bisection, individually.
* [Exp](../../../../../BSDSpec/FP/Exp.lean):
  complex exponential via Taylor on half-disk, extending to polynomial
  bounds on argument by powering, then negative real axis via truncation and
  imaginary axis via reduction mod 2π (we only need a rough quotient, no
  branching on exact floors of real variables). Logarithm via bisection with
  slope bound. For totality: "Clip" functions help separate approximation
  from use on a region. Also unclipped rules like `expC`, from a bound.
* Separate imports: [Sinhc](../../../../../BSDSpec/FP/Sinhc.lean) for sinhc and sinc.
  [Median](../../../../../BSDSpec/FP/Median.lean) for eigenvalue median.

## Automation

Usually `with_reducible_and_instances fun_prop`. No general rule for constants:
for algebraic constants have the fact manually. For local constants use
`asConst` to help with possible changes of input type. Use `dsimp only` first to
avoid let bindings involving uncoded data. If exact→approx automated transition
fails at some higher-order function, it may help to do this transition manually.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSDSpec.FP

example (d : ℚ → ℕ) (hd : F d) (w : ℚ → ℂ) (hw : AC w)
    (c : ℂ) (hc : AC (fun _ : ℕ => c)) :
    AC (fun x => c * detN (d x) fun i j =>
      w x + Complex.exp c / Real.pi * expI (x * i * j)) := by
  have := hc.asConst
  with_reducible_and_instances fun_prop

end OAI.NumberTheory.BirchSwinnertonDyer
