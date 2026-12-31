module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.TrialTransfer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.CuspTrial
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SampleAPI.SampleClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Finish.SimultaneousTransfer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking.TransportClosure
import OAI.ArithmeticGeometry.Langlands.BranchClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitSpecAPI.LimitSpecClosure

/-!
# Relay closure
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Finish

open ArithmeticGeometry.Langlands

theorem trialTransfer : TrialTransfer := by
  let := Arith.SampleAPI.proved
  let := hubTransferAPI
  let := Marking.flueAPI
  let := boxBranchAPI
  let := Arith.HaveCanSpec.proved
  let := Arith.LimitSpecAPI.proved
  exact Mixed.trialTransfer

theorem relayAPI : Flow.RelayAPI := by
  let := trialTransfer
  let := Arith.HaveCanSpec.proved
  exact Mixed.relayAPI

end Finish

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
