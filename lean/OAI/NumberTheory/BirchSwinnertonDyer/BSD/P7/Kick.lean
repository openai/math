module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Data.Matrix.Basic


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7

/-- Weighted test on all primes (input zero at excluded ones). -/
def primeTest (v : Nat.Primes → ℂ) (X : ℝ) (ψ : ℝ → ℂ) : ℂ :=
  ∑ᶠ p : Nat.Primes, ((Real.log (p : ℝ) / (p : ℝ) : ℝ) : ℂ) *
    v p * ψ (Real.log ((p : ℝ) / X))

variable {u : ℕ}

/-- Conditions on response data.
`w` parametrizes digit allocations; `s` parametrizes response strengths.
`Q` inverse of coefficient matrix `P`.
Translation scale d = 1/R. No response needed on inactive rows. -/
structure TestData (real : Prop) (w s : Fin u → ℝ) (X R C : ℝ)
    (L : (ℝ → ℂ) → ℂ) (P Q : Matrix (Fin u) (Fin u) ℂ)
    (ψ : Fin u → ℝ → ℂ) : Prop where
  mul : P * Q = 1
  inv : Q * P = 1
  norm_P (i j) : ‖P i j‖ ≤ C
  norm_Q (i j) : ‖Q i j‖ ≤ C
  real_P : real → ∀ i j, (P i j).im = 0

  real_Q : real → ∀ i j, (Q i j).im = 0
  real_ψ : real → ∀ i t, (ψ i t).im = 0
  support (i) : Function.support (ψ i) ⊆ Set.Icc (-C) C
  sup (i t) : ‖ψ i t‖ ≤ C * Real.sqrt R
  integral (i) : ∫ t, ‖ψ i t‖ ^ 2 ≤ C
  lip (i x y) : dist (ψ i x) (ψ i y) ≤ C * (Real.sqrt R * R) * dist x y
  response : ∀ i, 0 < w i → ∀ t : ℝ, |t| ≤ 1 →
    ‖X ^ (-s i) • L (fun r => ψ i (r - Real.log (1 + t / R))) -
      ∑ j, P i j * (t : ℂ) ^ j.val‖ ≤ C * X ^ (-(2 : ℝ))

def Kicks (real : Prop) (w s : Fin u → ℝ) (X R C : ℝ)
    (L : (ℝ → ℂ) → ℂ) : Prop :=
  ∃ P Q ψ, TestData real w s X R C L P Q ψ

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7
