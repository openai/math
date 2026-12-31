module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneSolved -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTransmitTrial
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneTuned
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit.TestDesk -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTransmitReading -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic

-- internal

/-!
# The tuned displacement

Even though the cube for degree tuning allows wider displacement,
the actual solution changes leg data only on the shutter scale.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open scoped Tactic.Generic

class TxTrim [Epoch] : Prop where
  size : K.g.Dom (txScale * ‖tuned.1‖) shutter
  near {p : ℋ Port} {i : ℋ ℕ} :
    Ev (board.IsWire p) → Ev (i < (wire p).n) →
    Leg.Stable ((txWire tuned.1 p).leg i) ((wire p).leg i) (txScale * ‖tuned.1‖)

theorem txTrim : Usually TxTrim := /-impl-/ by
  generic e =>
    have := demand% Transmit.desk
    have s := Transmit.Desk.trial (Ev.all tuned_norm)
    exact ⟨Transmit.trim s.unit (demand% tuned_tx), fun hp hi =>
      (Transmit.TxBase.active hp).trim s.fst hi .refl⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
