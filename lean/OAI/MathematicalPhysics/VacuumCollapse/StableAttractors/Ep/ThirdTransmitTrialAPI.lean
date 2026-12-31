module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTransmitTrial
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit.Workbench

-- internal

/-!
# Trial wire theorem
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

theorem txTrials : Usually TxTrials := /-impl-/
  Transmit.live.mono fun _ => Transmit.trials

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
