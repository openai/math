module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTransmitKnob
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTransmitLeg
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBoard
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit.Console

-- internal

/-!
# Optical wires for trial controls

Downstream of the nominal `Ep.wire`. Move each cell's controls
to prescribe the cell readings on scale `txScale`; in particular
unmatched ray inputs are part of the trial data, and the wire times
stay fixed.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

def txWire [Epoch] : ℋ (TxKnob → Port → Wire) := /-impl-/
  fun k p => (Transmit.trial p k).wire

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
