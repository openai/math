module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTransmitReading
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTransmitReading -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit.TestDesk

-- internal

/-!
# Reading estimates for simultaneous tuning
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

structure TxReady [Epoch] : Prop where
  small {k : ℋ Knob} : Ev (‖k‖ ≤ 1) → Ev (‖k.1 - txReading k‖ ≤ 1)
  stable {k l : ℋ Knob} :
    Ev (‖k‖ ≤ 1) → Ev (‖l‖ ≤ 1) → K.Negl (k - l) → K.Negl (txReading k - txReading l)

/-- Estimates used in simultaneous tuning. -/
theorem txReady : Usually TxReady := /-impl-/
  Transmit.desk.mono fun _ => ⟨Transmit.small, Transmit.stable⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
