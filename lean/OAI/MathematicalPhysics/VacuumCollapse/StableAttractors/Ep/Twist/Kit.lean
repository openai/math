module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthTwistInvariant
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamOKAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdLensDuctGeoAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdLensDuctAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic

-- internal

/-!
# Generic ingredients for twist propagation

Kept separate so we needn't import all proofs of these ingredients
while developing with the kit.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Twist

set_option autoImplicit false

open scoped Tactic.Generic

public theorem kit : Usually Kit := /-impl-/ by
  generic ep =>
    exact {
      toBeamOK := demand% beamOK
      toDuctRegions := demand% ductRegions
      toGoodDucts := demand% goodDucts
    }

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Twist
