module

public import OAI.CategoryTheory.Langlands.TensorAll
import OAI.NumberTheory.Langlands.CohNat

@[expose] public section

noncomputable section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Tensor C] {I J K : Type*} [Finite I] [Finite J] [Finite K]

namespace tAll

def split (e : J ⊕ K ≃ I) :
    Ctx.Iso (ctx I)
      (((ctx J).relabel (fun j => e (.inl j))).pair ((ctx K).relabel (fun k => e (.inr k)))) :=
  .symm ⟨((Equiv.sumCongr (index J) (index K)).trans e).trans (index I).symm, by
    rintro (j|k)
    · exact (index I).apply_symm_apply (e (.inl (index J j)))
    · exact (index I).apply_symm_apply (e (.inr (index K k)))⟩

end tAll

def tAllSplit (X : I → C) (e : J ⊕ K ≃ I) :
    IsoA (tAll X) ((tAll fun j => X (e (.inl j))) ⊗ₒ (tAll fun k => X (e (.inr k)))) :=
  (tAll.split e).coh X

lemma tAllSplit_nat {X Y : I → C} (f : ∀ i, Mor (X i) (Y i)) (e : J ⊕ K ≃ I) :
    tAllMap f ≫ₐ (tAllSplit Y e).hom = (tAllSplit X e).hom ≫ₐ
      tAllMap (fun j => f (e (.inl j))) ⊗ₐ tAllMap (fun k => f (e (.inr k))) :=
  (tAll.split e).coh_nat f

end OAI.CategoryTheory.Langlands
