module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# L² norm and compact smooth fields
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open MeasureTheory ContDiff

/-- Real-valued L² norm. Uses norm squared only; zero when this integrand
itself is not integrable. -/
def norm2 {α E : Type*} [MeasurableSpace α] [Norm E] (μ : Measure α) (f : α → E) : ℝ :=
  Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ)

abbrev n2 {α E : Type*} [MeasureSpace α] [Norm E] (f : α → E) : ℝ :=
  norm2 volume f

/-- Smooth compactly supported. -/
structure Cpt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) : Prop where
  smooth : ContDiff ℝ ∞ f
  supp : HasCompactSupport f

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
