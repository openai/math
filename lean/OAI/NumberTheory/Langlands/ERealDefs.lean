module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Signed integrals with values in EReal

For Lovász extensions of supermodular degrees (Paper 1) and related
purposes. We use `EReal` arithmetic; the value for ∞ - ∞ is ⊥.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open MeasureTheory

variable {α : Type*} [MeasurableSpace α]

/-- Signed Lebesgue integral in `EReal`, via positive and negative parts. -/
def eIntegral (μ : Measure α) (f : α → EReal) : EReal :=
  ↑(∫⁻ x, (f x).toENNReal ∂μ) - ↑(∫⁻ x, (-f x).toENNReal ∂μ)

/-- Measurable (a.e.) with integrable positive part. -/
def UpperIntegrable (f : α → EReal) (μ : Measure α := by volume_tac) : Prop :=
  AEMeasurable f μ ∧ (∫⁻ x, (f x).toENNReal ∂μ) < ⊤

/-- Measurable (a.e.) with integrable negative part. -/
def LowerIntegrable (f : α → EReal) (μ : Measure α := by volume_tac) : Prop :=
  AEMeasurable f μ ∧ (∫⁻ x, (-f x).toENNReal ∂μ) < ⊤

end OAI.NumberTheory.Langlands
