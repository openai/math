module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EnvelopeAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EnvelopeProof
import OAI.CategoryTheory.Langlands.Closure
import OAI.CategoryTheory.Langlands.TensorResolveClosure

/-! Closure of the arithmetic envelope theorem (algebraic existence). -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open CategoryTheory.Langlands

theorem envelopeAPI : EnvelopeAPI :=
  @proveEnvelopeAPI exRegAPI tensorResolveAPI

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
