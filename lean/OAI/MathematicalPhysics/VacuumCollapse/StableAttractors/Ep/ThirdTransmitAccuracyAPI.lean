module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTransmitAccuracy
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneLowAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit.Completion -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit.Sounder

-- internal

/-!
# Wire transmission theorem (Kit.4)
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

theorem txOffset_phase [Epoch] [Cur] (p : Port) :
    ∃ n : ℤ, K.val * txOffset p 2 = n * (2 * Real.pi) := /-impl-/
  Transmit.offset_phase p

theorem txOffset_error [Epoch] [Cur] (p : Port) :
    ‖txOffset p - H.val⁻¹ • (optic.tx p).d‖ ≤ 2 * Real.pi / K.val := /-impl-/
  Transmit.offset_error p

theorem txAccurateAll : Usually TxAccurateAll := /-impl-/
  Transmit.accuracyResult (lowBook.mono fun _ => LowBook.periodic)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
