module
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneInterface -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthTwistGatePhase -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Twist.Free -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Twist.Kit -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthTwistPlant
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthTwistPrint
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthTwistSingle

/-!
# Fine plant and singleton rules (via `Free`)
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public section
noncomputable section

open scoped Tactic.Generic

theorem plantTwist : Usually PlantTwist := /-impl-/ by
  generic ep =>
    have := demand% Twist.kit
    have := demand% gatePatches
    have := demand% gateInterfaces
    exact Twist.free.plantTwist Twist.free.pump

theorem printTwist : Usually PrintTwist := /-impl-/ by
  generic ep =>
    have := demand% Twist.kit
    exact Twist.printing

theorem singleTwist : Usually SingleTwist := /-impl-/ by
  generic ep =>
    have := demand% Twist.kit
    exact Twist.single

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
