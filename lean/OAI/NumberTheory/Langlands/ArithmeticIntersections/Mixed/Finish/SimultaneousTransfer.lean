module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.SimultaneousTransfer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.TransferHub
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.TransferSpindle
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.WinClose
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitSpecAPI.LimitSpecClosure

/-!
# Transfer closure
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Finish

theorem hubTransferAPI : HubTransferAPI := by
  let := Arith.LimitSpecAPI.proved
  let := windowAPI
  exact Mixed.hubTransferAPI

theorem spindleTransferAPI : SpindleTransferAPI := by
  let := hubTransferAPI
  exact Mixed.spindleTransferAPI

end Finish

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
