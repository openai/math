module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Classes
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.PiTensor

namespace AlgebraicGeometry.Scheme.TC

variable {X : Scheme.{0}}

@[simp] public lemma cls_tprod {ι : Type} [Fintype ι] [DecidableEq ι]
    {i : ι → Type} [∀ a, Fintype (i a)] [∀ a, DecidableEq (i a)]
    (A : ∀ a, X.TB (i a)) :
    (TB.tprod A).cls = ∏ a, (A a).cls := by
  cases isEmpty_or_nonempty ι with
  | inl h =>
    rw [TB.tprod_empty, Fintype.prod_empty]
    let e : (∀ a, i a) ≃ Unit := Equiv.equivPUnit _
    rw [← TB.cls_reindex _ e, TB.reindex_one, cls_one]
  | inr h =>
    obtain ⟨a⟩ := h
    have : Fintype.card {b // b ≠ a} < Fintype.card ι :=
      Fintype.card_subtype_lt (x := a) (fun h => h rfl)
    rw [TB.tprod_split A a, TB.cls_reindex, cls_tensor, cls_tprod]
    exact (Fintype.prod_eq_mul_prod_subtype_ne (fun a => (A a).cls) a).symm
termination_by Fintype.card ι

end AlgebraicGeometry.Scheme.TC
