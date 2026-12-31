module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.API
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Sprout
import OAI.NumberTheory.Langlands.RepeatClosure
import OAI.NumberTheory.Langlands.BT.CAT
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.ClosureRawPG
import OAI.NumberTheory.Langlands.Tensor.ScoresClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.TriClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Routing
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.SymDyadic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.WireClosure

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

public theorem seedAPI : SeedAPI := by
  let := repDescent
  let := Tensor.scoreAPI
  let := volAPI
  let := volXAPI
  let := rawXPG
  let := wireAPI
  let := routingAPI
  let := symPowerAPI
  exact Sprout.prove

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
