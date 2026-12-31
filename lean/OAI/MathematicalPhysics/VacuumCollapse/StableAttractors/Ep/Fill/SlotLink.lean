module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Nominal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketBurstSpark
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Cavity.Finish -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Nominal

-- internal

/-!
# Link from nominal to slot clipping (EFill)
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill

set_option autoImplicit false

public section
noncomputable section

open Cyl ER Filter Topology

/-- Comparison with forecast slot acceleration on the full work zone, and
with the metric clipping on the wedge. -/
structure SlotLink [Epoch] : Prop where
  error : (View.of K (work 60)).Low (root + 140) (-100 * theta)
    ((station.law .inner).F gStar - flare)
  wedge : Ev (Set.EqOn gRaw gClip (wedge 60))
  punct : Ev (∀ x ∈ Wpunct 60, gRaw =ᶠ[𝓝 x] gClip)
  change : (View.of K (Ep.wedge 60)).Null (gStar - gClip)

theorem slotLink : Usually SlotLink := /-impl-/
  Cavity.conclude ⟨Cavity.slot_error, Cavity.wedge_clip, Cavity.punct_clip, Cavity.change⟩

/-- Also, the analogous vacuum quality to `Nominal.vacf` without the
(negligible) feedback force. (For constraints it is the identical field.) -/
theorem vacuum_local : Usually ((View.of K uncut).Null
    ((⟨((station.law .inner).freeze gStar).a, 0, 0⟩ : Frozen).F gStar)) := /-impl-/
  Cavity.conclude Cavity.vac_local

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill
