module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutTicket
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutPlanBook -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutTapesAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonMatchScroll -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Stitch.ThirdRibbonMatchPolarizations -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.WaistTheorems

-- internal

/-!
# Tuned ribbon messages

The initially prescribed data encoded at each lens yield
actual packets (`Scroll`, `Polarizations`), respecting echoes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public section
noncomputable section

open Ribbon -- internal

open Packet Stitch

/-- Tuned tickets give legitimate ribbon messages. -/
theorem tickets : Usually (∀ l : ℋ Kit.Lens, Ev l.Ok →
    Invoice l (ticket l) ∧ Ev (∀ j, ticket (l.shift j) = ticket l) ∧
    Shape (ticket l).parcel ∧ Put (ticket l).parcel (ticket l).letter freight) := /-impl-/ by
  unfold Usually
  filter_upwards [ladder, tapeBook, planBook, rollup] with e he tape plans roll l ok
  have bound : Ev (‖tuned‖ ≤ 1) := Ev.all tuned_norm
  have B := tape tuned bound
  have P := plans tuned bound l ok
  -- Invoice: polarization and half-support from PlanBook.
  have invoice : Invoice l (ticket l) := by
    have seed := (B.full.seed ok).base
    have inc := P.inc
    change Ev ((ticket l).inc = _) at inc
    refine ⟨Ev.all rfl, P.sound, seed, B.full.inc ok, ?_, ?_, roll l _ ok seed⟩
    · evt [inc, P.lift] with inc key
      rw [inc, key]
      exact ⟨rfl, fun _ _ => rfl⟩
    · evt [inc]
      rw [inc]
      have hr : 0 < (album l).s.r := Real.rpow_pos_of_pos H.pos _
      exact fun _ h => Ann.early_zero _ _ hr h
  refine ⟨invoice, ?_, invoice.roll.shape, invoice.letter⟩
  evt [ok, B.echo, P.spot] with ok echo spot
  intro j
  rw [ticket, Ticket.mk.injEq]
  obtain ⟨se, inc, _⟩ := echo l ok j
  exact ⟨rfl, se, spot j, inc⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
