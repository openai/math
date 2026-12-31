module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.Golden
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Each
import OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS.Embark.Funding
import OAI.NumberTheory.Langlands.LatticeModifications.Day.CargoDay
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Festival
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Reign
import OAI.NumberTheory.Langlands.LatticeModifications.Day.ApplauseDay
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.MoneyKit.CloseMoney
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Cumulus.ShiftPay.BasculeClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Spinner
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.BroadcastClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.CloseVacuum
import OAI.NumberTheory.Langlands.LatticeModifications.TicketClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Beat
import OAI.NumberTheory.Langlands.Staging

/-!
# Era activation

Wage missions for a common contact system with two final donors.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay

open _root_.Filter LatticeModifications
open scoped AG.Concrete Concrete

theorem golden [Zenith] [MintLaw] [Probe.PricingAPI] [DG.RoofLaw] :
    ∀ᶠ t in season, t.Each (Estate.Golden (W := t.W)) := by
  have := Mountain.MoneyKit.proved
  have := ticketKit
  have := Supply.Vacuum.VacuumKit.proved
  let := Wall.OnPeak.vent
  filter_upwards [
    tendsto_day.eventually (Day.eventually_r Closure.broadcasts),
    eventually_festival, sale, tendsto_day.eventually Day.applause, tendsto_day.eventually Day.cargoAuth
  ] with t hc festival sale applause cargo
  obtain ⟨z, empire, sales⟩ := sale
  intro y b e
  refine VHS.Riches.golden
    (D := t.d) (y := y) (z := Iris.broadcast t.g.setup t.c)
    ⟨festival, fun _ _ => t.g.slotNest_spun _,
      hc _ t.r.flowsInto_citrus _, Rush.tempo_valid Supply.standardLaw.main_valid, ?_⟩
  intro S h hs I U q deq pay sail
  have strong := t.g.strong _ q.hd
  have applauded : q.Recital y (Iris.broadcast t.g.setup t.c) := by
    unfold VHS.Embark.Recital
    rw [deq]
    exact applause _ strong _ _ (y.warranty _ _) _
  obtain ⟨T, lit, sold⟩ := sales y q.d q.hd
  exact ⟨applauded, pay.bascule q.pol, sail.funded e applauded sold lit
    (cargo _ strong _ _ (y.warranty _ _) z empire)⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
