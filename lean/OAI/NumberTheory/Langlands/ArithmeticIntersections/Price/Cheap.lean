module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Slots
public import OAI.NumberTheory.Langlands.GField
public import OAI.NumberTheory.Langlands.GaloisMeasurableSpace
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic

/-!
# Uniform strip bound

Numeric envelope version of the band upper bound, useful in passage to
limits. The constant 100 is generous.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

variable {R : Arith}

/-- Intercept bound for log-band length `ℓ`. -/
def rate (F : GField) (ℓ : ℝ) : ℝ :=
  Real.log (NumberField.rootDiscr F) / 2 + 100 * Real.log (2 / ℓ)

/-- Quantitative `WeakCheap`. -/
def Cheap (F : GField) (X : R.Bundle) (r w : ℝ) (P : Profile F.G → X.Cut) : Prop :=
  ∀ ℓ, 0 < ℓ → ℓ ≤ 0.54 → StripBound X r w P ℓ (rate F ℓ)

lemma Cheap.weakCheap {F : GField} {X : R.Bundle} {r w : ℝ} {P : Profile F.G → X.Cut}
    (h : Cheap F X r w P) : WeakCheap X r w P :=
  fun ℓ h₁ h₂ => ⟨_, h ℓ h₁ h₂⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
