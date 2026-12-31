module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LinBasic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LImpl.LinFormula

-- internal

/-!
# Ribbon linear algorithms

Internal deterministic formulas (see `Formula` for definitions;
here exposed only by signature to control unfolding).
Estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon

set_option autoImplicit false

public noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- One Edge-parametrix step: (metric response h, slow error q, Neumann error e).
For input f aim L h = f + q + e up to negligible cutoff errors. -/
def Lin.step [FiniteDimensional ℝ E] (L : Lin E) (s : Span) (g : Grades E) (f : X 4 → E) :
    (X 4 → E) × (X 4 → E) × (X 4 → E) := /-impl-/
  LImpl.Edge.ans s g L f

/-- Paraxial retarded solve on oscillatory parts: start-time data h0 and forcing f. -/
def Lead.solve [FiniteDimensional ℝ E] (H : Lead E) (s : Span) (h0 : X 3 × ℝ → E)
    (f : X 4 × ℝ → E) : X 4 × ℝ → E := /-impl-/
  LImpl.Para.Datum.solve ⟨H, s, h0, f⟩

/-- Positive fundamental, propagated from any fixed cut (including start/waist). -/
def Lead.chief (H : Lead ℂ) (s : Span) (r : ℝ) (b : X 3 → ℂ) : X 4 → ℂ := /-impl-/
  LImpl.Para.chief H s r b

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon
