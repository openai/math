module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SignAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sign
import OAI.NumberTheory.Langlands.Explicit.Uniqueness
import OAI.NumberTheory.Langlands.ExplicitResidue

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

public theorem signAPI : SignAPI := by
  have := Explicit.uniqueness
  have := EulerData.residueTheory
  exact SignAPI.of_theories

end OAI.NumberTheory.Langlands.ArithmeticIntersections
