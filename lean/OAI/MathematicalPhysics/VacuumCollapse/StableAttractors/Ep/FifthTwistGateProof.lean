module
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneInterface -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthTwistGatePhase -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthTwistGate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Twist.Window -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Twist.Kit -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.CircuitPricing

-- internal

/-!
# Gate twist and relay twist (via `Window`)
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public section
noncomputable section

open scoped Tactic.Generic

theorem gateTwist : Usually GateTwist := /-impl-/ by
  generic ep =>
    have := demand% Twist.kit
    have := demand% gatePatches
    have := demand% gateInterfaces
    have := demand% Fifth.priceCells
    exact Twist.gateTwist

theorem relayTwist : Usually RelayTwist := /-impl-/ by
  generic ep =>
    have := demand% Twist.kit
    have := demand% gatePatches
    have := demand% gateInterfaces
    exact Twist.relay

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
