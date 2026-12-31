module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Multiplicative convolution (definitions)

Uses the order `y⁻¹ * x`.
-/

@[expose] public section
noncomputable section

namespace OAI.Analysis.Langlands
open MeasureTheory

variable {G E : Type*} [MeasurableSpace G] [Group G]

/-- Left convolution with a measure. -/
def measConv [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure G) (f : G → E)
    (x : G) : E :=
  ∫ y, f (y⁻¹ * x) ∂μ

/-- Convolution of functions (against the specified measure). -/
def mulConv [NormedRing E] [NormedSpace ℝ E] (μ : Measure G) (f g : G → E) (x : G) : E :=
  ∫ y, f y * g (y⁻¹ * x) ∂μ

end OAI.Analysis.Langlands
