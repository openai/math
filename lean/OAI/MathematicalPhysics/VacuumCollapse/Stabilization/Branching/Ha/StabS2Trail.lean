module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabS2API
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

/-! Isolate the stitching input to chamber stability theory. -/

set_option autoImplicit false

open SmoothBranching SmoothBranching.Ha

public class TrailAPI : Prop where
  zero_iff {I : Type} [Fintype I] {l : Machine I} {c : Shop} {P s α : ℝ}
      (h : l.Stationary c P) (hw : l.Can c s Set.univ) (hs : 20 ≤ s) :
    l.Zero c P s α ↔ l.NoTrail c s α

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha
