module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HullAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReflectionAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UltraConeAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeckBridge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ECClosure.SaturationClosure

/-!
# EC existence from reflection and ultracone
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ECClosure

public theorem existsECAPI [ReflectionAPI] [UltraConeAPI] : ExistsECAPI := by
  exact DeckBridge.existsECAPI restriction

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ECClosure
