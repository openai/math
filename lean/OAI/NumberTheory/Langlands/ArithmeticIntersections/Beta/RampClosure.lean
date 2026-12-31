module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.RampAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.RampProof
import OAI.NumberTheory.Langlands.LMS.CompletionExists
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.ArithmeticGeometry.Langlands.BranchClosure
import OAI.NumberTheory.Langlands.Rack.TransferClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Finish.Quotients
import OAI.NumberTheory.Langlands.Study.LineFacts

/-! # Closure for the chamber ramps -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta

open ArithmeticGeometry.Langlands

attribute [local instance]
  LMS.completionTheory Arith.HaveCanSpec.proved Arith.EvalRank.proved
  boxBranchAPI Rack.natTransferWorks Mixed.Finish.quotientsAPI

public theorem rampAPI : RampAPI := by
  exact rampAPIProof fun _ _ => (Study.lineFacts _).admissible

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
