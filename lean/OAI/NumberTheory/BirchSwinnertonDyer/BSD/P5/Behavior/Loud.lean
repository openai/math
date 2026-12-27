module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Defs

/-!
# Translated disk growth
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior

open P3.Potential MeasureTheory Filter Set Metric Real

/-- Sharp disk bounds for the total variation of the curvature
and the integral of absolute value, in the atomic case. -/
def Loud (f : ℂ → ℝ) : Prop :=
  ∃ (d : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ y R : ℝ,
    C * (1 + log (1 + log (2+|y|))) ^ d ≤ R →
      (∑ᶠ z ∈ closedBall (Complex.I * y) R, |residue f z|) ≤
        C * R * (R + (1 + log (2+|y|))) ∧
      (∫ z in closedBall (Complex.I * y) R, |f z|) ≤
        C * R^3 * (R + (1 + log (2+|y|)))

/-- Disk bound for the number of points supporting curvature. -/
def DiscsCubic (f : ℂ → ℝ) : Prop :=
  ∃ (d : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ y R : ℝ, C * (1 + log (2+|y|)) ^ d ≤ R →
    ((closedBall (Complex.I * y) R ∩ Function.support (residue f)).ncard : ℝ) ≤ C * R^3

structure Full (f : ℂ → ℝ) : Prop where
  atomic : Atomic f
  loud : Loud f
  cubic : DiscsCubic f

def Seed (L : ℂ → ℂ) : Prop :=
  ∃ f, Full f ∧ AEOn f (fun z => log ‖L z‖) {z | 1/2 < z.re}

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior
