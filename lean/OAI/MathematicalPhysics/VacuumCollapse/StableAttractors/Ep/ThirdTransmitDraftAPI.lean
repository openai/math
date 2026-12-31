module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTransmitDraft
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit.Prep -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit.Backing

-- internal

/-!
# Preliminary wire theorem
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

theorem txPrep : Usually TxPrep := /-impl-/
  Transmit.txBase.mono fun _ => Transmit.prepared

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
