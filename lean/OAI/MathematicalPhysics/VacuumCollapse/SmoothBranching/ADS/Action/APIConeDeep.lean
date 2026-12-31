module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyDefs

/-!
# Deep locality of cone multipliers

The dispersion and the cone cutoffs are deeply local on the
periodic cylinder (as ensured in the choice of scales).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false

@[expose] public section

open RM

variable [Request] [Design] [Scene]

class ConeDeep : Prop where
  deep_opD : Deep opD
  deep_cone {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    Deep (coneBump a b)
  deep_ttCone {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    Deep (projectTT ⊚ coneBump a b)

export ConeDeep (deep_opD deep_cone deep_ttCone)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action
