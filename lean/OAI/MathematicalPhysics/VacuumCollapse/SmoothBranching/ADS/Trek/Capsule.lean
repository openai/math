module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APIBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Arena

/-!
# Exterior estimates in exit range

Stating the conormal estimates and negligible radiation for
the exterior itself (e.g. in agreement collars for exit).
All the scalar comparison points are in core units.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Trek

set_option autoImplicit false

@[expose] public section

open Set Ultra Align Exit
open scoped ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

class Capsule [Request] [Design] [Scene] [Arenas] : Prop where
  estimates (u : Use) (b : Band) (R : Hy ℝ) (hr : GoodR R)
      (p : Hy (V 4)) (hp : Ev (p 0 ∈ Icc R (4 * R) ∧ b.early ≤ ret p))
      (hc : ret p ≲ 1) :
    ExitBounds ∞ b R (arena.corePhy u) p ∧
    ClearSignal ∞ b (arena.corePhy u) 0 p ∧
    ‖screenSignal (arena.corePhy u) p‖ ≺[Launch.bh] 1

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Trek
