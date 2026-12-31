module

public import OAI.NumberTheory.Langlands.FullSub.TensorFullSub
public import OAI.NumberTheory.Langlands.TensorSb
import OAI.NumberTheory.Langlands.AFExact

/-! # Exactness of tensor restricted to a full subcategory -/

public section

namespace OAI.NumberTheory.Langlands.FullSub

open CategoryTheory.Langlands

variable {C : Ac} [Abel C] [SemTensor C] (P : FullSub C) [P.Stable] [P.MulClosed]

instance [TensorExact C] : TensorExact P.cat where
  tLeft_exact X := by
    refine AF.Exact.of_seq ?_ P.incl_faithful
    exact P.incl_exact.seq (tLeft_exact (P.incl X))
  tRight_exact Y := by
    refine AF.Exact.of_seq ?_ P.incl_faithful
    exact P.incl_exact.seq (tRight_exact (P.incl Y))

instance [TensorRightExact C] : TensorRightExact P.cat where
  tLeft_rightExact X := by
    refine AF.RightExact.of_seq ?_ P.incl_faithful
    exact P.incl_exact.rightExact.seq (tLeft_rightExact (P.incl X))
  tRight_rightExact Y := by
    refine AF.RightExact.of_seq ?_ P.incl_faithful
    exact P.incl_exact.rightExact.seq (tRight_rightExact (P.incl Y))

end OAI.NumberTheory.Langlands.FullSub
