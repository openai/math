module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Prime.Basic

/-!
# Prime-weight Dirichlet series: analytic interface

Following the reduction chapter "A persistent excess of primes".

Convention: `w p` **includes** all weights, in particular
`(p - 1) / p ^ 2 * log p`. Thus our basic Dirichlet series is

`D(z) = ∑ p, w p * p ^ (1-z)`.

It is enough to continue this to the open half-plane `1/2 < re z`.
We need no growth estimates at infinity; we will shift only across
bounded rectangles.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

/-- The residue function `r` of a prime-weight Dirichlet series in
the half-plane of interest. More precisely, we exhibit a meromorphic
continuation `F` with at most simple poles. At poles `F` returns the
regular part (constant term); this convention is convenient for
taking linear combinations. -/
def HasResidues (w : Nat.Primes → ℂ) (r : ℂ → ℂ) : Prop :=
  ∃ F : ℂ → ℂ,
    (∀ z : ℂ, 1 / 2 < z.re → AnalyticAt ℂ (fun s => F s - r z / (s - z)) z) ∧
    (∀ z : ℂ, 1 < z.re → r z = 0 ∧
      HasSum (fun p => w p * Complex.exp ((1 - z) * ↑(Real.log p.val))) (F z))

open scoped Classical in
/-- Analytic properties of prime weights. The main term on the
boundary is normalized here with the field degree `d`. -/
structure PrimeAnalytic (w : Nat.Primes → ℝ) (r : ℂ → ℂ) (d : ℕ) : Prop where
  hasResidues : HasResidues (fun p => w p) r
  boundary (z : ℂ) (hz : z.re = 1) : r z = if z = 1 then 1 / (d : ℂ) else 0
  nonneg (p) : 0 ≤ w p
  le (p) : w p ≤ Real.log p.val / p.val

/-- The numerical weight `d_p log p` from the local tensor estimate. -/
def dLog (p : Nat.Primes) : ℝ := ((p.val : ℝ) - 1) / p.val ^ 2 * Real.log p.val

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
