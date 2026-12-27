module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Exponential
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EllDefs
public import Mathlib.NumberTheory.NumberField.Basic

/-!
# Witnesses to period ratios
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Ratio
open Common Module

variable {K : Type} [Field K]

/-- Period coordinate of an elliptic lattice. -/
def PeriodAt (E : EC K) (b : Basis (Fin 1) K E.Lie)
    (σ : K →+* ℂ) (z : ℂ) : Prop :=
  z • E.lieBaseChange σ (b 0) ∈ (E.toGS.bc σ).lattice

/-- Witness that t is the ratio: a real period times i t is a period. -/
def RatioWitness (t : ℝ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (E : EC K)
    (σ : K →+* ℂ) (b : Basis (Fin 1) K E.Lie) (u : ℝ),
    (starRingEnd ℂ).comp σ = σ ∧ u ≠ 0 ∧
    PeriodAt E b σ u ∧ PeriodAt E b σ ((u : ℂ) * t * Complex.I)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Ratio
