module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gozz.Speaker
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gozz.Sing
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.AbbeyClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.MarketDay
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.HubClosure

/-!
# Speaker at HalfDay
 -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay

open LatticeModifications _root_.Filter
open scoped AG.Concrete Concrete

attribute [local instance] Pair.ValueAPI.proved Pair.PlotAPI.proved

theorem speaker [Zenith] [DG.Db.Law] :
    ∀ᶠ t in season, Gozz.Speak t.W.toPalace t.d t.r := by
  filter_upwards [tendsto_day.eventually Plaza.marketplace,
    tendsto_day.eventually Solo.haveNativity] with t m b
  have : Solo.Abbey t.W.toPalace := b.1
  intro I U
  exact Gozz.sing (fun {_ _ H} _ h =>
    b.2.bench h.viable h.attained h.ci H.nonemptyX h.toSite.fitsX) m

end OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
