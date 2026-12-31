module
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Torsion

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExistAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitsProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TrimClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EnvelopeClosure
import OAI.NumberTheory.Langlands.Serre.AbelClosure

/-! # LimitsAPI closure -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

public theorem LimitsAPI.proved : LimitsAPI := by
  have := envelopeAPI
  have := FormTorsionCompleteAPI.proved
  exact existsLimits (fun _ _ => FormTorsionCompleteAPI.complete _)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
