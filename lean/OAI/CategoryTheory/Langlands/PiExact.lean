module

public import OAI.NumberTheory.Langlands.PiCat
public import OAI.NumberTheory.Langlands.TensorSb
public import OAI.NumberTheory.Langlands.PiAbel
import OAI.NumberTheory.Langlands.AFExact

/-! # Exactness of pointwise tensor -/

public section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

variable {I : Type*} {C : I → Ac} [∀ i, Abel (C i)] {D : Ac} [Abel D]

private theorem exact_of_eval (F : AF D (Ac.pi C))
    (h : ∀ i, (F.seq (Ac.eval C i)).Exact) : F.Exact :=
  fun _ _ _ _ _ e => (ShortExactA.pi_iff ..).mpr fun i => h i e

private theorem rightExact_of_eval (F : AF D (Ac.pi C))
    (h : ∀ i, (F.seq (Ac.eval C i)).RightExact) : F.RightExact :=
  fun _ _ _ _ _ e p => ⟨(ExactA.pi_iff ..).mpr (fun i => (h i e p).1),
    (Mor.epic_pi_iff _).mpr fun i => (h i e p).2⟩

variable [∀ i, SemTensor (C i)]

instance [∀ i, TensorExact (C i)] : TensorExact (Ac.pi C) where
  tLeft_exact X := exact_of_eval _ fun i =>
    (Ac.eval_exact C i).seq (tLeft_exact (X i))
  tRight_exact Y := exact_of_eval _ fun i =>
    (Ac.eval_exact C i).seq (tRight_exact (Y i))

instance [∀ i, TensorRightExact (C i)] : TensorRightExact (Ac.pi C) where
  tLeft_rightExact X := rightExact_of_eval _ fun i =>
    (Ac.eval_exact C i).rightExact.seq (tLeft_rightExact (X i))
  tRight_rightExact Y := rightExact_of_eval _ fun i =>
    (Ac.eval_exact C i).rightExact.seq (tRight_rightExact (Y i))

end OAI.CategoryTheory.Langlands
