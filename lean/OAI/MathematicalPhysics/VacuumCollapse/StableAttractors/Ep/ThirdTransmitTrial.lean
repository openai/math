module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitInstalledWire
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTransmitWireOn
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTransmitDraft
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTransmitScales

/-!
# Trial wires

Based on restored nominal wires, before actual tuning.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] section

variable [Epoch]

structure TxTrial (k : ℋ TxKnob) (p : ℋ Port) : Prop where
  stride : TxStride p (txWire k p)
  n : Ev ((txWire k p).n = (wire p).n)
  near {i : ℋ ℕ} : Ev (i < (wire p).n) →
    Leg.Stable ((txWire k p).leg i) ((wire p).leg i) txScale

/-- Trial wires stay regular and vary at scale `txScale` over the knob cube. -/
class TxTrials : Prop where
  nominal {p : ℋ Port} : Ev (board.IsWire p) → TxDraft p (wire p)
  trial {k : ℋ TxKnob} {p : ℋ Port} :
    Ev (‖k‖ ≤ 1) → Ev (board.IsWire p) → TxTrial k p
  stable {k k' : ℋ TxKnob} {p : ℋ Port} {i : ℋ ℕ} :
    Ev (‖k‖ ≤ 1) → Ev (‖k'‖ ≤ 1) → Ev (board.IsWire p) → Ev (i < (wire p).n) →
    Leg.Stable ((txWire k p).leg i) ((txWire k' p).leg i) (txScale * ‖k - k'‖)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
