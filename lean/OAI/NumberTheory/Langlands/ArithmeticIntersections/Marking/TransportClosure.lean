module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking.FlueAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking.FlueProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodModelClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking.TransportProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalConvolution.EvalConvClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SampleAPI.SampleClosure
import OAI.NumberTheory.Langlands.Jensen.PrimitiveClosure

/-!
# Closure for marking transport
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking

theorem flueAPI : FlueAPI := by
  let := Arith.GoodModelAPI.proved
  exact flue

theorem transportAPI : TransportAPI := by
  let := flueAPI
  let := Arith.EvalConvolution.proved
  let := Arith.SampleAPI.proved
  let := Jensen.primitiveWorks.{0,0}
  exact transport

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking
