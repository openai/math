module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge.Feed
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient.Defs

/-!
# Ancient solutions in the exterior gauge

The driver law leaves no kernel even on the **error** variables
(connection and Weyl errors, parameter rate) and on an open
cylinder.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge

set_option autoImplicit false
noncomputable section

open SmoothBranching.CEFE Kerr.Thread SmoothBranching.CEFE.Thread
open Filter Set
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed Topology ContDiff

open Ancient

/-- Rigidity with gauge fixed. -/
class KillAPI [Ctrl] : Prop where
  zero {T b : ℝ} {a w v}
    (lo : 1/2 < b) (hi : b ≤ 2/3)
    (eqn : Error T b a w v) (inner : InnerBound T b a) (outer : OuterBound T b w)
    (drive : ∀ t, IsTick t → OnBeat (dom T b) a v t) :
    ∀ z ∈ dom T b, a z = 0 ∧ w z = 0 ∧ v (z 0) = 0

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge
