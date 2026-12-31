module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.YearReady
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Promenade
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Passport
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Wood
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.YearClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.CausewayClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Promenade.Gateway
import OAI.NumberTheory.Langlands.LatticeModifications.Outpost.ShakeClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.HasDonors
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Strong
import OAI.NumberTheory.Langlands.LatticeModifications.Day.AtriumDay
import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Promotion
import OAI.NumberTheory.Langlands.RankQuotClosure

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay

open LatticeModifications _root_.Filter
open scoped AG.Concrete Concrete

variable [Zenith]

theorem yearReady : ∀ᶠ t in season, t.W.YearReady := by
  filter_upwards [tendsto_day.eventually Day.ecology] with t eco
  exact t.W.yearReady (eco.guide _ t.W.really)

theorem promenade : ∀ᶠ t in season, t.W.Promenade := by
  filter_upwards [yearReady, tendsto_day.eventually Day.ecology] with t y eco
  have := t.g.hasDonors t.W.T.K
  exact t.W.promenadeReady y fun d hd => eco.income (t.W.really (.mk d hd))

theorem passport : ∀ᶠ t in season, t.W.Passport t.W.grove := by
  filter_upwards [promenade] with t walk
  have := t.g.hasDonors t.W.T.K
  exact walk.passport fun d hd =>
    let h := t.W.member d.p d.eval
    (t.W.o d hd).shakes _ h.vocal h.choir

end OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
