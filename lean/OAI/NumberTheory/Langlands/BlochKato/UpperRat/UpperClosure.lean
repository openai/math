module

public import OAI.NumberTheory.Langlands.BlochKato.Order
public import OAI.NumberTheory.Langlands.LocalWD.Canonical.GeoClosure
public import OAI.NumberTheory.Langlands.Period.Closure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveBase
import OAI.NumberTheory.Langlands.FundamentalCurve.TowerClosure
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.SpineClosure
import OAI.NumberTheory.Langlands.BlochKato.AnalyticOrders.NormalizationClosure
import OAI.NumberTheory.Langlands.BlochKato.SR.RoyaltiesClosure
import OAI.NumberTheory.Langlands.BlochKato.SR.Closing
import OAI.NumberTheory.Langlands.BlochKato.SR.Royalties.Upper

/-!
# Supply rational upper bound

-/

public section

open scoped OAI.NumberTheory.Langlands.Period.Canonical OAI.NumberTheory.Langlands.LocalWD.Canonical

namespace OAI.NumberTheory.Langlands.BlochKato

open FundamentalCurve

attribute [local instance]
  HaveTower.proved _root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.spine AnalyticOrders.proved

theorem UpperRat.proved : UpperRat := by
  obtain ⟨B,hB⟩ := HaveBase.valid
  obtain ⟨T,hT⟩ := HaveTower.valid B
  exact SR.Royalties.upper (K := T.K) (SR.Royalties.proved T) SR.closing

end OAI.NumberTheory.Langlands.BlochKato
