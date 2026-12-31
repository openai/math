module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glazing.API
import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.TicketClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glazing.Decisive
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Density
import OAI.NumberTheory.Langlands.LatticeModifications.Narrow
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast

/-!
# Glazing wiring
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glazing

open LatticeModifications
attribute [local instance] haveCanvasLaw haveCastLaw DayLaw.proved

theorem Law.proved : Law := by
  have : Shuttle.TicketLaw := Shuttle.ticketLaw
  have noon : Noon := by
    intro _ _ _ _ _ _ _ _ _ _ _ h m c a
    obtain ⟨_,_,hz,t⟩ := h.narrow m c a (show 0 < half by unfold half; norm_num)
    rw [show half - 1 = -half by unfold half; norm_num]
    exact ⟨_,hz,t⟩
  constructor
  intro I K _ _ T x U p s d F m age
  exact Glazing.decisive noon age.gift age.prod.plank age.prod.valid.works
    (fun _ => age.prod.valid.ready.regular .direct)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glazing
