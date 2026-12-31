module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBasic

/-!
# Uniform coordinate Cᵏ bounds
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

/-- Ordinary C^k bound by coordinate derivatives on a whole space. -/
structure CBd {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) (f : E → F) (r : ℝ) : Prop where
  reg : ContDiff ℝ k f
  bound (w : List ι) (hw : w.length ≤ k) (x : E) : ‖pds w f x‖ ≤ r

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
