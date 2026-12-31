module
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneInterface -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthTwistBare
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthTwistDetune
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Twist.Window -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Twist.Kit -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic

-- internal

/-!
# Pared row twist and detuning (via `Window`)
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public section
noncomputable section

open scoped Tactic.Generic

theorem bareTwist : Usually BareTwist := /-impl-/ by
  generic ep =>
    have := demand% Twist.kit
    have := demand% gatePatches
    have := demand% gateInterfaces
    exact Twist.bare

theorem detune : Usually Detune := /-impl-/ by
  generic ep =>
    have := demand% Twist.kit
    have := demand% gatePatches
    have := demand% gateInterfaces
    exact Twist.detune

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
