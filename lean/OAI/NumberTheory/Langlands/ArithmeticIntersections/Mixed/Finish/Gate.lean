module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Gate.SimultaneousAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Gate.SimultaneousProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking.TransportClosure
import OAI.NumberTheory.Langlands.Digit.Closure
import OAI.NumberTheory.Langlands.Digit.MovesPresentation
import OAI.ArithmeticGeometry.Langlands.BranchClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Finish.Line
import OAI.NumberTheory.Langlands.Rack.DeleteClosure
import OAI.NumberTheory.Langlands.Rack.Law
import OAI.NumberTheory.Langlands.Rack.TransferClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodModelClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalConvolution.EvalConvClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SampleAPI.SampleClosure
import OAI.NumberTheory.Langlands.Jensen.PrimitiveClosure

/-!
# Gate closure
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Finish

open ArithmeticGeometry.Langlands

theorem gateAPI : Gate.API := by
  let := Marking.flueAPI
  let := Digit.api
  let := boxBranchAPI
  let := withLine
  let := Rack.deleteAPI.{0,0}
  let := Rack.transferAPI.{0,0}
  let := Rack.natTransferWorks.{0,0}
  let := Arith.GoodModelAPI.proved
  let := Arith.haveGroupingKit
  let := Arith.EvalRank.proved
  let := Arith.EvalConvolution.proved
  let := Arith.SampleAPI.proved
  let := Jensen.primitiveWorks.{0,0}
  have : Gate.ShowsAPI :=
    ⟨fun gen hb h => gen.showsOn (fun z hz => (h z hz).2) le_rfl hb⟩
  exact Gate.api

end Finish

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
