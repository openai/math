module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1

open MeasureTheory
open scoped ContDiff

variable {J E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure HasDecay (a : ℝ) (f : J → ℝ → E) : Prop where
  smooth (j : J) : ContDiff ℝ ∞ (f j)
  bound (k : ℕ) : ∃ C : ℝ, ∀ (j : J) (x : ℝ),
    Real.exp (a * |x|) * ‖iteratedDeriv k (f j) x‖ ≤ C

/-- The corresponding norm, for functions of decay `a`. -/
def decayNorm (a : ℝ) (k : ℕ) (f : J → ℝ → E) : ℝ :=
  sSup (insert 0 {r | ∃ l ≤ k, ∃ (j : J) (x : ℝ),
    Real.exp (a * |x|) * ‖iteratedDeriv l (f j) x‖ = r})

def laplace (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ x : ℝ, Complex.exp (z * x) * f x

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
