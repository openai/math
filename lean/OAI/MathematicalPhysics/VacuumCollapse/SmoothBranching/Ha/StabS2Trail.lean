module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.StabS2API

/-! Isolate the stitching input to chamber stability theory. -/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha

set_option autoImplicit false

public class TrailAPI : Prop where
  zero_iff {I : Type} [Fintype I] {l : Machine I} {c : Shop} {P s α : ℝ}
      (h : l.Stationary c P) (hw : l.Can c s Set.univ) (hs : 20 ≤ s) :
    l.Zero c P s α ↔ l.NoTrail c s α

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha
