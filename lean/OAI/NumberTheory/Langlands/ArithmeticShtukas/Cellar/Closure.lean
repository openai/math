module

public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cellar.Eve
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cellar.Concert
import OAI.NumberTheory.Langlands.LatticeModifications.Day.CafeClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold.RuleClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.BalladClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.LoggiaClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Twilight.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.HourClosure

/-! # Era duet law for parterre meetings -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cellar

open LatticeModifications
open scoped AG.Concrete Concrete

theorem duetEvening [DayKit] : ∀ᶠ t in Day.daytime, DuetEvening t.d t.W.good := by
  have := Twilight.vesper
  filter_upwards [Day.cafe, Day.duetLaw, Day.solarium] with t h song sol
  refine duet ⟨h.1, h.2, sol.treaty, song⟩
    ⟨Almanac.hourLaw _ _, sol.treaty, h.1.plainGuide, h.2.plainPlayhouse⟩ ?_
  intro _ _ g
  obtain ⟨p, e⟩ := g.2
  exact Dawnfold.slotRule (o := t.W.o p e) ⟨inferInstance, ⟨inferInstance⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cellar
