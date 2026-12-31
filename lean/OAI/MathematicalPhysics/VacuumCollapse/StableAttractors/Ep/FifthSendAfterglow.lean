module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendAfterglowCore
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendAfterglowCore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneGatePatch -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Twist.Kit -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.CircuitPricing -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthTwistGateProof -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthTwistSlideProof

-- internal

/-!
# Caps and fixed-point plots after removal

Generic assembly.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open scoped Tactic.Generic

/-- Sharp caps and fixed-point plots after removal, at sender gates and print. -/
public theorem afterglow : Usually Afterglow := /-impl-/ by
  generic ep =>
    exact @AG.result _ (demand% Twist.kit) (demand% gatePatches)
      (demand% Fifth.priceCells) (demand% gateTwist) (demand% slideKit)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
