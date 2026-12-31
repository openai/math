module

public import OAI.NumberTheory.Langlands.ResolutionRegular
import OAI.NumberTheory.Langlands.ResolutionRegularProof

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

public theorem RegularResolutionAPI.proved : RegularResolutionAPI :=
  ⟨fun h v => v.good h⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
