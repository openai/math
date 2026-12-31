module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneTuned
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTransmitReading
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneSimultaneous

-- internal

/-!
# The simultaneous tuning (Thread.3): output for transmission

The internal Simultaneous module proves simultaneous tuning by an approximate
fixed point argument. Here we export the part for transmission: negligible
transmission readings. (The output about gate jets will go into GateBase.)
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public theorem tuned_tx : Usually (K.Negl (txReading tuned)) := /-impl-/
  tuned_transmission

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
