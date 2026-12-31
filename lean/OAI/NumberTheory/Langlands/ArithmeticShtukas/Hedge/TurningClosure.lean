module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge.Bond
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge.Turning
import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI.TowerAPIClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelClosureArtin
import OAI.NumberTheory.Langlands.FundamentalCurve.CoverRealizationAPI.RealizeClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge.SailClosure

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge

open ArithmeticIntersections Arith FundamentalCurve

public theorem exists_bond {B E : Base} [B.Valid] [E.Valid] {r : Reversal B.R E.R}
    (h : B.Dual E r) (T : Tower B) [T.Valid] : ∃ ξ, Bond r T ξ := by
  have := TowerAPI.proved
  have := artinLevelAPI
  have := CoverRealizationAPI.proved
  have := haveGroupingKit
  exact sail.tower_turn h T

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge
