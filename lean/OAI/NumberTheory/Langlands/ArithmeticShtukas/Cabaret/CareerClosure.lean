module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabaret.GProgram
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Lodge
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabaret.GActivation
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.CausewayClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold.RuleClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Promotion
import OAI.NumberTheory.Langlands.LatticeModifications.Day.AtriumDay
import OAI.NumberTheory.Langlands.LatticeModifications.Day.LoggiaClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.HasDonors
import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.HourClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Spinner
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabaret.Day

/-!
# Era government

Closure.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabaret

open LatticeModifications _root_.Filter
open scoped AG.Concrete Concrete

variable [Zenith]

theorem stroll (t : HalfDay) : t.W.Stroll := by
  have := t.g.hasDonors t.W.T.K
  exact t.W.strollReady

theorem club : ∀ᶠ t in HalfDay.season, Club t.d t.W.good := by
  filter_upwards [HalfDay.tendsto_day.eventually Day.solarium, HalfDay.tendsto_day.eventually Day.ecology]
    with t sol eco
  exact ⟨Almanac.hourLaw _ _, sol.treaty.weaken t.W.really,
    eco.guide _ t.W.really, t.W.playhouse _ t.W.really⟩

theorem government : ∀ᶠ t in HalfDay.season, Government t.d t.W.toPallas := by
  filter_upwards [club] with t k
  have desk : ClimateDesk t.W.good := by
    refine ⟨fun _ => t.g.slotNest_shines _, fun _ _ h => Dawnfold.slotRule ?_⟩
    obtain ⟨_,_⟩ := h
    exact ⟨inferInstance,⟨inferInstance⟩⟩
  exact ⟨fun _ => governsR_deck k desk, governsG (stroll t) k desk⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabaret
