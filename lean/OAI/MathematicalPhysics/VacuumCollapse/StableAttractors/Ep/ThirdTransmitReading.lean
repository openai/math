module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneKnob
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit.Sounder

-- internal

/-!
# Optical readings for simultaneous tuning

Downstream of uncut geometry and sills, upstream of `Ep.tuned`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public section
noncomputable section

/-- Wire readings in knob units. Padding coordinates passed through. -/
def txReading [Epoch] : ℋ (Knob → TxKnob) := /-impl-/
  Transmit.sound

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
