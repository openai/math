module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HullAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ECClosure.DeckClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ECClosure.SaturationClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReflectionClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UltraConeAPI.UltraConeClosure

/-! # EC and hull closure -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

public theorem ExistsECAPI.proved : ExistsECAPI := by
  exact @ECClosure.existsECAPI ReflectionAPI.proved UltraConeAPI.proved

public theorem HullAPI.proved : HullAPI := by
  exact @ECClosure.hullAPI ReflectionAPI.proved

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
