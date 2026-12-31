module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BurstStage
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BurstCP
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketSplice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutDrafts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.BirthSchedule.ThirdPacketBurstSchedule

-- internal

/-!
# The clipped field on the wedge

Clipping the nominal (periodic) wave content to get a smooth
metric near the axis. Defined by splicing: decrease radius, and
where there's room for the high accuracy cusp expansion, transition
from the uncut metric to one given by the regular geometry and
the clipped pulses. The clipping flashes forecast acceleration.

These are Eulerian fields except when specified.

See EClip; message results in `Shelf`
(slow cusp decomposition and ribbon bijection); pulse estimates
in `Coal`; for assembly and results see also `NomClip`, `Patch`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public section
noncomputable section

open Packet ER

/-- Nominal message per birth. -/
def letter [Epoch] : ℋ (BID → CMsg) := /-impl-/
  BirthSchedule.page

@[expose] section

variable [Epoch]

/-- Stage for the nominal construction. -/
def hearth : ℋ Stage where
  fr := (station.law .inner).base
  g := gPartOn tuned
  slots := (uDraftOn tuned).slots
  amp := 1

/-- Clipped field. -/
def gClip : ℋ TenF :=
  splice hearth.g gU
    (fun x => fold fun i => realPair (hearth.fire (birth i) (letter i) 0 x))

/-- Flashes evaluated at comoving arguments. -/
def spark : ℋ (BID → CLight) :=
  fun i => hearth.flash (birth i) (letter i) 0 ∘ chart ∘ (birth i).com

/-- Forecast acceleration. -/
def flare : ℋ TenF := chorus spark

/-- Regular comparison field for the axis patch. -/
def gClipReg : ℋ TenF :=
  splice hearth.g (uRemOn tuned ∘ chartInv) 0

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
