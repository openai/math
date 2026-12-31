module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitSpecAPI.SpecAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.SpecProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodModelClosure

/-! # LimitSpecAPI closure -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

public theorem LimitSpecAPI.proved : LimitSpecAPI := by
  have := GoodModelAPI.proved
  exact {
    spec := PlaceBridge.exists_spec
    tight := fun br s _ t _ _ _ q => br.win_sp_of_tight s t q
    dense := PlaceBridge.spec_of_dense
  }

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
