module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TrimIsoAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Trim.TrimIso

/-!
# Extending comparison: closure

-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

instance TrimIsoAPI.proved : TrimIsoAPI := by
  exact Trim.isoAPI

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
