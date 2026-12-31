module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundryReadPatch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketHumAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI

-- internal

/-!
# Sensor ticks in the reading patch

This little bridge isolates the dependence on actual sensor placement
from the main scale channel API.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open scoped Tactic.Generic
open ER Set

/-- All echo translates of the sensor region also live in the reading patch. -/
public theorem onSensor_sub : Usually (∀ i, onSensor i ⊆ readPatch) := /-impl-/ by
  generic e =>
    have hs := demand% flatStation_safePatch
    have hp := hs.periodic
    rw [demand% flatStation_period] at hp
    intro i x hx
    exact ((hp.int_mul i).sub_eq x).mp (interior_subset (hs.sensor hx))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
