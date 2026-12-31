module

public import OAI.NumberTheory.Langlands.ED.ExactKernel
public import OAI.NumberTheory.Langlands.ED.PencilExtension
import OAI.NumberTheory.Langlands.ED.Mix.PipeExact
import OAI.NumberTheory.Langlands.ED.Mix.PlainBill

/-! # Proof of the exact test price -/

public section

namespace OAI.NumberTheory.Langlands.ED.Mix

theorem ExactKernelAPI.proved [Division] [Division.Laws] [PencilExtension.{0}] :
    ExactKernelAPI where
  formula hs _ _ ha hb _ t := by
    have h := ha.product_cross hs hb
    rw [Test.rank, Test.degree]
    have eq := (t.cut_plain _ _).symm.trans ((lone h).plain_graph t.pattern rfl (fun _ => rfl))
    rw [eq]
    exact lone_bill hs ha hb h t

end OAI.NumberTheory.Langlands.ED.Mix
