module

public import OAI.NumberTheory.BSD.Cat.Tensor
public import OAI.NumberTheory.BSD.Cat.Exact

/-!
# Distributing tensor over biproducts

`piTens`, `tensPi`, `prodTens`, `tensProd` are the canonical isos.
They are definitionally the `AddFun.piIso` / `prodIso` for tensoring on
one side; we offer wrappers written with the usual tensor notation.

`piTens_ext` / `piTens_coext` etc: ext principles for maps into / out of such a
tensor product.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Stage

open Obj

variable {C D : Stage} {ι : Type} [Finite ι]

namespace Obj

variable [C.Tensor]

/-- Distributing over a finite product in the first argument. -/
def piTens (X : ι → C.Obj) (Y : C.Obj) :
    C.pi X ⊗ₒ Y ≅ₒ C.pi (fun i => X i ⊗ₒ Y) :=
  Y.tensRight.piIso X

/-- Distributing over a finite product in the second argument. -/
def tensPi (X : C.Obj) (Y : ι → C.Obj) :
    X ⊗ₒ C.pi Y ≅ₒ C.pi (fun i => X ⊗ₒ Y i) :=
  X.tensLeft.piIso Y

/-- Distributing over a binary product in the first argument. -/
def prodTens (X Y Z : C.Obj) : (X ×ₒ Y) ⊗ₒ Z ≅ₒ X ⊗ₒ Z ×ₒ Y ⊗ₒ Z :=
  Z.tensRight.prodIso X Y

/-- Distributing over a binary product in the second argument. -/
def tensProd (X Y Z : C.Obj) : X ⊗ₒ (Y ×ₒ Z) ≅ₒ X ⊗ₒ Y ×ₒ X ⊗ₒ Z :=
  X.tensLeft.prodIso Y Z

end Obj

namespace AddFun

variable (F : AddFun C D)
variable {X Y : C.Obj} {A : ι → C.Obj} {Z : D.Obj}

/-- Detecting equality after projection. -/
lemma pi_ext {f g : Z ⟶ₒ F.obj (C.pi A)}
    (h : ∀ i, F.map (eval A i) ∘ₒ f = F.map (eval A i) ∘ₒ g) : f = g :=
  Hom.ext fun z => (F.piIso A).injective <|
    funext fun i => DFunLike.congr_fun (h i) z

/-- Detecting equality after projection. -/
lemma prod_ext {f g : Z ⟶ₒ F.obj (X ×ₒ Y)}
    (h : F.map (fst X Y) ∘ₒ f = F.map (fst X Y) ∘ₒ g)
    (k : F.map (snd X Y) ∘ₒ f = F.map (snd X Y) ∘ₒ g) : f = g :=
  Hom.ext fun z => (F.prodIso X Y).injective <|
    Prod.ext (DFunLike.congr_fun h z) (DFunLike.congr_fun k z)

lemma pi_coext [DecidableEq ι] {f g : F.obj (C.pi A) ⟶ₒ Z}
    (h : ∀ i, f ∘ₒ F.map (single A i) = g ∘ₒ F.map (single A i)) : f = g := by
  cases nonempty_fintype ι
  have e : (C.pi A).id = ∑ i, single A i ∘ₒ eval A i := by
    symm
    exact Hom.ext fun x => by rw [Hom.sum_apply]; exact sum_single x
  suffices f ∘ₒ F.map (C.pi A).id = g ∘ₒ F.map (C.pi A).id by simpa
  rw [e, F.map_sum, Hom.comp_sum, Hom.comp_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [F.map_comp, ← Hom.assoc, h i, Hom.assoc]

lemma prod_coext {f g : F.obj (X ×ₒ Y) ⟶ₒ Z}
    (h : f ∘ₒ F.map (inl X Y) = g ∘ₒ F.map (inl X Y))
    (k : f ∘ₒ F.map (inr X Y) = g ∘ₒ F.map (inr X Y)) : f = g := by
  have e : (X ×ₒ Y).id = inl X Y ∘ₒ fst X Y + inr X Y ∘ₒ snd X Y := by
    symm
    exact Hom.ext fun _ => Prod.ext (add_zero _) (zero_add _)
  suffices f ∘ₒ F.map (X ×ₒ Y).id = g ∘ₒ F.map (X ×ₒ Y).id by simpa
  rw [e, F.map_add]
  simp only [F.map_comp, Hom.comp_add, ← Hom.assoc, h, k]

lemma piIso_map_single [DecidableEq ι] (A : ι → C.Obj) (i : ι) :
    (F.piIso A).hom ∘ₒ F.map (single A i) = single (fun j => F.obj (A j)) i := by
  apply Hom.ext
  intro x
  funext j
  change (F.map (eval A j) ∘ₒ F.map (single A i)) x = _
  rw [← F.map_comp]
  by_cases h : j = i
  · subst j
    have e : eval A i ∘ₒ single A i = (A i).id := Hom.ext fun _ => single_apply_same ..
    rw [e, F.map_id, single_apply_same]; rfl
  · have e : eval A j ∘ₒ single A i = 0 := Hom.ext (single_apply_of_ne h)
    rw [e, F.map_zero, single_apply_of_ne h]; rfl

lemma prodIso_map_inl (X Y : C.Obj) :
    (F.prodIso X Y).hom ∘ₒ F.map (inl X Y) = inl _ _ := by
  apply Hom.ext
  intro x
  apply Prod.ext
  · change (F.map (fst X Y) ∘ₒ F.map (inl X Y)) x = x
    rw [← F.map_comp, show fst X Y ∘ₒ inl X Y = X.id from rfl, F.map_id]; rfl
  · change (F.map (snd X Y) ∘ₒ F.map (inl X Y)) x = 0
    rw [← F.map_comp, show snd X Y ∘ₒ inl X Y = 0 from rfl, F.map_zero]; rfl

lemma prodIso_map_inr (X Y : C.Obj) :
    (F.prodIso X Y).hom ∘ₒ F.map (inr X Y) = inr _ _ := by
  apply Hom.ext
  intro x
  apply Prod.ext
  · change (F.map (fst X Y) ∘ₒ F.map (inr X Y)) x = 0
    rw [← F.map_comp, show fst X Y ∘ₒ inr X Y = 0 from rfl, F.map_zero]; rfl
  · change (F.map (snd X Y) ∘ₒ F.map (inr X Y)) x = x
    rw [← F.map_comp, show snd X Y ∘ₒ inr X Y = Y.id from rfl, F.map_id]; rfl

end AddFun

namespace Obj

variable {X Y Z W : C.Obj}
variable {A : ι → C.Obj}

private lemma moveLeft (e : X ≅ₒ Y) {f : W ⟶ₒ X} {g : W ⟶ₒ Y}
    (h : e.hom ∘ₒ f = g) : e.symm.hom ∘ₒ g = f := by
  rw [← h, ← Hom.assoc, Iso.symm_hom_comp, Hom.id_comp]

private lemma moveRight (e : X ≅ₒ Y) {f : Y ⟶ₒ W} {g : X ⟶ₒ W}
    (h : f ∘ₒ e.hom = g) : g ∘ₒ e.symm.hom = f := by
  rw [← h, Hom.assoc, Iso.hom_symm_comp, Hom.comp_id]

variable [C.Tensor]

lemma piTens_ext {f g : W ⟶ₒ C.pi A ⊗ₒ X}
    (h : ∀ i, eval A i ⊗ₕ X.id ∘ₒ f = eval A i ⊗ₕ X.id ∘ₒ g) :
    f = g :=
  X.tensRight.pi_ext h

lemma piTens_coext [DecidableEq ι] {f g : C.pi A ⊗ₒ X ⟶ₒ W}
    (h : ∀ i, f ∘ₒ single A i ⊗ₕ X.id = g ∘ₒ single A i ⊗ₕ X.id) :
    f = g :=
  X.tensRight.pi_coext h

lemma eval_piTens (A : ι → C.Obj) (X : C.Obj) (i : ι) :
    eval (fun j => A j ⊗ₒ X) i ∘ₒ (piTens A X).hom = eval A i ⊗ₕ X.id := rfl

lemma eval_piTens_symm (A : ι → C.Obj) (X : C.Obj) (i : ι) :
    eval A i ⊗ₕ X.id ∘ₒ (piTens A X).symm.hom = eval (fun j => A j ⊗ₒ X) i :=
  moveRight _ (eval_piTens A X i)

lemma piTens_single [DecidableEq ι] (A : ι → C.Obj) (X : C.Obj) (i : ι) :
    (piTens A X).hom ∘ₒ single A i ⊗ₕ X.id = single (fun j => A j ⊗ₒ X) i :=
  X.tensRight.piIso_map_single A i

lemma piTens_symm_single [DecidableEq ι] (A : ι → C.Obj) (X : C.Obj) (i : ι) :
    (piTens A X).symm.hom ∘ₒ single (fun j => A j ⊗ₒ X) i = single A i ⊗ₕ X.id :=
  moveLeft _ (piTens_single A X i)

lemma tensPi_ext {f g : W ⟶ₒ X ⊗ₒ C.pi A}
    (h : ∀ i, X.id ⊗ₕ eval A i ∘ₒ f = X.id ⊗ₕ eval A i ∘ₒ g) :
    f = g :=
  X.tensLeft.pi_ext h

lemma tensPi_coext [DecidableEq ι] {f g : X ⊗ₒ C.pi A ⟶ₒ W}
    (h : ∀ i, f ∘ₒ X.id ⊗ₕ single A i = g ∘ₒ X.id ⊗ₕ single A i) :
    f = g :=
  X.tensLeft.pi_coext h

lemma eval_tensPi (X : C.Obj) (A : ι → C.Obj) (i : ι) :
    eval (fun j => X ⊗ₒ A j) i ∘ₒ (tensPi X A).hom = X.id ⊗ₕ eval A i := rfl

lemma eval_tensPi_symm (X : C.Obj) (A : ι → C.Obj) (i : ι) :
    X.id ⊗ₕ eval A i ∘ₒ (tensPi X A).symm.hom = eval (fun j => X ⊗ₒ A j) i :=
  moveRight _ (eval_tensPi X A i)

lemma tensPi_single [DecidableEq ι] (X : C.Obj) (A : ι → C.Obj) (i : ι) :
    (tensPi X A).hom ∘ₒ X.id ⊗ₕ single A i = single (fun j => X ⊗ₒ A j) i :=
  X.tensLeft.piIso_map_single A i

lemma tensPi_symm_single [DecidableEq ι] (X : C.Obj) (A : ι → C.Obj) (i : ι) :
    (tensPi X A).symm.hom ∘ₒ single (fun j => X ⊗ₒ A j) i = X.id ⊗ₕ single A i :=
  moveLeft _ (tensPi_single X A i)

lemma prodTens_ext {f g : W ⟶ₒ (X ×ₒ Y) ⊗ₒ Z}
    (h : fst X Y ⊗ₕ Z.id ∘ₒ f = fst X Y ⊗ₕ Z.id ∘ₒ g)
    (k : snd X Y ⊗ₕ Z.id ∘ₒ f = snd X Y ⊗ₕ Z.id ∘ₒ g) :
    f = g :=
  Z.tensRight.prod_ext h k

lemma prodTens_coext {f g : (X ×ₒ Y) ⊗ₒ Z ⟶ₒ W}
    (h : f ∘ₒ inl X Y ⊗ₕ Z.id = g ∘ₒ inl X Y ⊗ₕ Z.id)
    (k : f ∘ₒ inr X Y ⊗ₕ Z.id = g ∘ₒ inr X Y ⊗ₕ Z.id) :
    f = g :=
  Z.tensRight.prod_coext h k

lemma fst_prodTens (X Y Z : C.Obj) :
    fst _ _ ∘ₒ (prodTens X Y Z).hom = fst X Y ⊗ₕ Z.id := rfl

lemma fst_prodTens_symm (X Y Z : C.Obj) :
    fst X Y ⊗ₕ Z.id ∘ₒ (prodTens X Y Z).symm.hom = fst _ _ :=
  moveRight _ (fst_prodTens X Y Z)

lemma snd_prodTens (X Y Z : C.Obj) :
    snd _ _ ∘ₒ (prodTens X Y Z).hom = snd X Y ⊗ₕ Z.id := rfl

lemma snd_prodTens_symm (X Y Z : C.Obj) :
    snd X Y ⊗ₕ Z.id ∘ₒ (prodTens X Y Z).symm.hom = snd _ _ :=
  moveRight _ (snd_prodTens X Y Z)

lemma prodTens_inl (X Y Z : C.Obj) :
    (prodTens X Y Z).hom ∘ₒ inl X Y ⊗ₕ Z.id = inl _ _ :=
  Z.tensRight.prodIso_map_inl X Y

lemma prodTens_symm_inl (X Y Z : C.Obj) :
    (prodTens X Y Z).symm.hom ∘ₒ inl _ _ = inl X Y ⊗ₕ Z.id :=
  moveLeft _ (prodTens_inl X Y Z)

lemma prodTens_inr (X Y Z : C.Obj) :
    (prodTens X Y Z).hom ∘ₒ inr X Y ⊗ₕ Z.id = inr _ _ :=
  Z.tensRight.prodIso_map_inr X Y

lemma prodTens_symm_inr (X Y Z : C.Obj) :
    (prodTens X Y Z).symm.hom ∘ₒ inr _ _ = inr X Y ⊗ₕ Z.id :=
  moveLeft _ (prodTens_inr X Y Z)

lemma tensProd_ext {f g : W ⟶ₒ X ⊗ₒ (Y ×ₒ Z)}
    (h : X.id ⊗ₕ fst Y Z ∘ₒ f = X.id ⊗ₕ fst Y Z ∘ₒ g)
    (k : X.id ⊗ₕ snd Y Z ∘ₒ f = X.id ⊗ₕ snd Y Z ∘ₒ g) :
    f = g :=
  X.tensLeft.prod_ext h k

lemma tensProd_coext {f g : X ⊗ₒ (Y ×ₒ Z) ⟶ₒ W}
    (h : f ∘ₒ X.id ⊗ₕ inl Y Z = g ∘ₒ X.id ⊗ₕ inl Y Z)
    (k : f ∘ₒ X.id ⊗ₕ inr Y Z = g ∘ₒ X.id ⊗ₕ inr Y Z) :
    f = g :=
  X.tensLeft.prod_coext h k

lemma fst_tensProd (X Y Z : C.Obj) :
    fst _ _ ∘ₒ (tensProd X Y Z).hom = X.id ⊗ₕ fst Y Z := rfl

lemma fst_tensProd_symm (X Y Z : C.Obj) :
    X.id ⊗ₕ fst Y Z ∘ₒ (tensProd X Y Z).symm.hom = fst _ _ :=
  moveRight _ (fst_tensProd X Y Z)

lemma snd_tensProd (X Y Z : C.Obj) :
    snd _ _ ∘ₒ (tensProd X Y Z).hom = X.id ⊗ₕ snd Y Z := rfl

lemma snd_tensProd_symm (X Y Z : C.Obj) :
    X.id ⊗ₕ snd Y Z ∘ₒ (tensProd X Y Z).symm.hom = snd _ _ :=
  moveRight _ (snd_tensProd X Y Z)

lemma tensProd_inl (X Y Z : C.Obj) :
    (tensProd X Y Z).hom ∘ₒ X.id ⊗ₕ inl Y Z = inl _ _ :=
  X.tensLeft.prodIso_map_inl Y Z

lemma tensProd_symm_inl (X Y Z : C.Obj) :
    (tensProd X Y Z).symm.hom ∘ₒ inl _ _ = X.id ⊗ₕ inl Y Z :=
  moveLeft _ (tensProd_inl X Y Z)

lemma tensProd_inr (X Y Z : C.Obj) :
    (tensProd X Y Z).hom ∘ₒ X.id ⊗ₕ inr Y Z = inr _ _ :=
  X.tensLeft.prodIso_map_inr Y Z

lemma tensProd_symm_inr (X Y Z : C.Obj) :
    (tensProd X Y Z).symm.hom ∘ₒ inr _ _ = X.id ⊗ₕ inr Y Z :=
  moveLeft _ (tensProd_inr X Y Z)

end Obj
end OAI.NumberTheory.ShaFiniteness.Stage
