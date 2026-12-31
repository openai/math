module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Ore

/-!
# Sharper approximation on the main belt

Affineness with enough precision for the curvature test on the
main lane.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Gold

set_option autoImplicit false
public section

open ZoomCalc

variable [Request] [Design] [Block] [Ridge] [Loop]

class Dense [Gold] : Prop where
  zero {θ z} : θ ∈ knobs → z ∈ (Belt.base .main).box →
    Price (0.989 * hVal) ((Belt.base .main).met (Gold.g θ) z - keta 4)
  affine {θ} : θ ∈ knobs →
    ∃ c : KMat 4 4, ∀ z ∈ (Belt.base .main).box,
      Price (1.989 * hVal)
        ((Belt.base .main).met (Gold.g θ) z - c -
          ((Belt.base .main).len * K.real (2/(3*√3)) * z 0) • keta 4)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Gold
