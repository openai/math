module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Quotients
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Exit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Finish.Line
import OAI.NumberTheory.Langlands.Rack.TransferClosure
import OAI.ArithmeticGeometry.Langlands.BranchClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.HighResult

/-!
# Quotients closure
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Finish

open ArithmeticGeometry.Langlands

theorem quotientsAPI : Flow.QuotientsAPI := by
  let := Arith.HaveCanSpec.proved
  let := Arith.EvalRank.proved
  let := withLine
  let := Rack.natTransferWorks.{0,0}
  let := boxBranchAPI
  let := highAPI
  exact Mixed.quotientsAPI

end Finish

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
