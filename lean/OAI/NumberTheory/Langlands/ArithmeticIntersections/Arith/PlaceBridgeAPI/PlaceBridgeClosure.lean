module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridgeAPI.PlaceAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.PlacePair
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.PlaceBasics
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodModelClosure

/-! # PlaceBridgeAPI closure -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

public theorem PlaceBridgeAPI.proved : PlaceBridgeAPI := by
  have := GoodModelAPI.proved
  exact {
    paired := PlaceBridge.paired
    unique := PlaceBridge.unique
    coprime := PlaceBridge.coprime
  }

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
