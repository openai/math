module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutTapes
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutTuned
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Stitch.ThirdRibbonMatchCode

/-!
# Tuned ribbon messages

Application of `Ribbon.Match.Code` at each lens of the tuned solution.
The stage used in the definition is the future `hearth`.
See `TicketAPI` for validity and `Match` for the replay conditions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

open Packet Stitch

variable [Epoch]

/-- Nominal ticket, assigned to a lens of the tuned uncut metric. -/
def ticket : ℋ (Kit.Lens → Ticket) :=
  let S : Stage := {
    fr := (station.law .inner).base, g := gPartOn tuned,
    slots := (uDraftOn tuned).slots, amp := 1 }
  fun l =>
    { s := (album l).s
      seed := uSeedOn tuned l
      spot := dot S ((album l).s.lo + l.t)
      inc := uIncOn tuned l }

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
