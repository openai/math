module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.DisjSpec
public import OAI.NumberTheory.Langlands.RankAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DisjTheorem
import OAI.NumberTheory.Langlands.ActionA.RestrictCoherent

/-! Conditional closure for consumption with upstream APIs. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map

open scoped Ac

public theorem specAPI [RankGenerationAPI] : SpecAPI := by
  exact ⟨fun m _ _ _ => m.exists_spec (m.rawGood.toCoherent.restrict _)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map
