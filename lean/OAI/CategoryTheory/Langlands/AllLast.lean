module

public import OAI.CategoryTheory.Langlands.AllBasic

import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-! Convenience peel isomorphisms putting a marked position last. -/

@[expose] public section

noncomputable section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Tensor C] {I : Type*} [Finite I]

abbrev tRest (Y : I → C) (i : I) := tAll fun k : {k // k ≠ i} => Y k

def tLast (Y : I → C) (i : I) : IsoA (tAll Y) (tRest Y i ⊗ₒ Y i) :=
  (tAllPeel Y i).trans (tBraid ..)

def tLastWith (X : C) (Y : I → C) (i : I) :
    IsoA (X ⊗ₒ tAll Y) ((X ⊗ₒ tRest Y i) ⊗ₒ Y i) :=
  ((IsoA.refl X).tensor (tLast Y i)).trans (tAssoc ..).symm

variable {X X' : C} {Y Y' : I → C}

lemma tLast_nat (f : ∀ i, Mor (Y i) (Y' i)) (i : I) :
    tAllMap f ≫ₐ (tLast Y' i).hom =
      (tLast Y i).hom ≫ₐ tAllMap (fun k : {k // k ≠ i} => f k) ⊗ₐ f i := by
  unfold tLast
  rw [IsoA.trans_hom, IsoA.trans_hom, ← Mor.seq_assoc, tAllPeel_nat,
    Mor.seq_assoc, Mor.seq_assoc, tBraid_nat]

lemma tLastWith_nat (g : Mor X X') (f : ∀ i, Mor (Y i) (Y' i)) (i : I) :
    g ⊗ₐ tAllMap f ≫ₐ (tLastWith X' Y' i).hom =
      (tLastWith X Y i).hom ≫ₐ (g ⊗ₐ tAllMap (fun k : {k // k ≠ i} => f k)) ⊗ₐ f i := by
  apply (tAssoc ..).hom_isIso.cancel_right.mp
  simp only [tLastWith, IsoA.trans_hom, IsoA.symm_hom, IsoA.tensor_hom,
    IsoA.refl_hom, Mor.seq_assoc, tAssoc_nat, IsoA.inv_hom_seq, IsoA.inv_hom,
    Mor.seq_aid, tMap_seq_tMap, Mor.aid_seq, tLast_nat]

end OAI.CategoryTheory.Langlands
