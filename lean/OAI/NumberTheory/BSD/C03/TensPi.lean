module

public import OAI.NumberTheory.BSD.C03.TensorMaps
public import OAI.NumberTheory.BSD.C03.Ops
public import OAI.NumberTheory.BSD.Cat.TensPi

/-!
# Distributing tensor over biproducts, for bundles

Lifts `OAI.NumberTheory.BSD.Cat.TensPi` distribution isos and their basic API.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.AC.Bundle
open ShaFiniteness Stage
variable {C : AC} [C.Tensor]
variable {ι : Type} [Finite ι]
variable {X Y Z W : C.Bundle} {A : ι → C.Bundle}

def piTens (X : ι → C.Bundle) (Y : C.Bundle) :
    pi X ⊗ᵦ Y ≅ᵦ pi (fun i => X i ⊗ᵦ Y) where
  obj := Obj.piTens (fun i => (X i).obj) Y.obj
  fiber := Obj.piTens (fun i => (X i).fiber) Y.fiber
  comm := (Hom.pi fun i => eval X i ⊗ₕᵦ Y.id).comm

def tensPi (X : C.Bundle) (Y : ι → C.Bundle) :
    X ⊗ᵦ pi Y ≅ᵦ pi (fun i => X ⊗ᵦ Y i) where
  obj := Obj.tensPi X.obj (fun i => (Y i).obj)
  fiber := Obj.tensPi X.fiber (fun i => (Y i).fiber)
  comm := (Hom.pi fun i => X.id ⊗ₕᵦ eval Y i).comm

def prodTens (X Y Z : C.Bundle) :
    (X ×ᵦ Y) ⊗ᵦ Z ≅ᵦ X ⊗ᵦ Z ×ᵦ Y ⊗ᵦ Z where
  obj := Obj.prodTens X.obj Y.obj Z.obj
  fiber := Obj.prodTens X.fiber Y.fiber Z.fiber
  comm := ((fst X Y ⊗ₕᵦ Z.id).prod (snd X Y ⊗ₕᵦ Z.id)).comm

def tensProd (X Y Z : C.Bundle) :
    X ⊗ᵦ (Y ×ᵦ Z) ≅ᵦ X ⊗ᵦ Y ×ᵦ X ⊗ᵦ Z where
  obj := Obj.tensProd X.obj Y.obj Z.obj
  fiber := Obj.tensProd X.fiber Y.fiber Z.fiber
  comm := ((X.id ⊗ₕᵦ fst Y Z).prod (X.id ⊗ₕᵦ snd Y Z)).comm

@[simp] lemma piTens_obj (X : ι → C.Bundle) (Y : C.Bundle) :
    (piTens X Y).obj = Obj.piTens (fun i => (X i).obj) Y.obj := rfl

@[simp] lemma piTens_fiber (X : ι → C.Bundle) (Y : C.Bundle) :
    (piTens X Y).fiber = Obj.piTens (fun i => (X i).fiber) Y.fiber := rfl

@[simp] lemma tensPi_obj (X : C.Bundle) (Y : ι → C.Bundle) :
    (tensPi X Y).obj = Obj.tensPi X.obj (fun i => (Y i).obj) := rfl

@[simp] lemma tensPi_fiber (X : C.Bundle) (Y : ι → C.Bundle) :
    (tensPi X Y).fiber = Obj.tensPi X.fiber (fun i => (Y i).fiber) := rfl

@[simp] lemma prodTens_obj (X Y Z : C.Bundle) :
    (prodTens X Y Z).obj = Obj.prodTens X.obj Y.obj Z.obj := rfl

@[simp] lemma prodTens_fiber (X Y Z : C.Bundle) :
    (prodTens X Y Z).fiber = Obj.prodTens X.fiber Y.fiber Z.fiber := rfl

@[simp] lemma tensProd_obj (X Y Z : C.Bundle) :
    (tensProd X Y Z).obj = Obj.tensProd X.obj Y.obj Z.obj := rfl

@[simp] lemma tensProd_fiber (X Y Z : C.Bundle) :
    (tensProd X Y Z).fiber = Obj.tensProd X.fiber Y.fiber Z.fiber := rfl

lemma piTens_ext {f g : W ⟶ᵦ pi A ⊗ᵦ X}
    (h : ∀ i, eval A i ⊗ₕᵦ X.id ∘ᵦ f = eval A i ⊗ₕᵦ X.id ∘ᵦ g) :
    f = g :=
  Hom.ext
    (Obj.piTens_ext (A := fun i => (A i).obj) (X := X.obj)
      (fun i => congrArg Hom.obj (h i)))

lemma piTens_coext [DecidableEq ι] {f g : pi A ⊗ᵦ X ⟶ᵦ W}
    (h : ∀ i, f ∘ᵦ single A i ⊗ₕᵦ X.id = g ∘ᵦ single A i ⊗ₕᵦ X.id) :
    f = g :=
  Hom.ext
    (Obj.piTens_coext (A := fun i => (A i).obj) (X := X.obj)
      (fun i => congrArg Hom.obj (h i)))

lemma eval_piTens (A : ι → C.Bundle) (X : C.Bundle) (i : ι) :
    eval (fun j => A j ⊗ᵦ X) i ∘ᵦ (piTens A X).hom = eval A i ⊗ₕᵦ X.id :=
  Hom.ext (Obj.eval_piTens (fun i => (A i).obj) X.obj i)

lemma eval_piTens_symm (A : ι → C.Bundle) (X : C.Bundle) (i : ι) :
    eval A i ⊗ₕᵦ X.id ∘ᵦ (piTens A X).symm.hom = eval (fun j => A j ⊗ᵦ X) i :=
  Hom.ext (Obj.eval_piTens_symm (fun i => (A i).obj) X.obj i)

lemma piTens_single [DecidableEq ι] (A : ι → C.Bundle) (X : C.Bundle) (i : ι) :
    (piTens A X).hom ∘ᵦ single A i ⊗ₕᵦ X.id = single (fun j => A j ⊗ᵦ X) i :=
  Hom.ext (Obj.piTens_single (fun i => (A i).obj) X.obj i)

lemma piTens_symm_single [DecidableEq ι] (A : ι → C.Bundle) (X : C.Bundle) (i : ι) :
    (piTens A X).symm.hom ∘ᵦ single (fun j => A j ⊗ᵦ X) i = single A i ⊗ₕᵦ X.id :=
  Hom.ext (Obj.piTens_symm_single (fun i => (A i).obj) X.obj i)

lemma tensPi_ext {f g : W ⟶ᵦ X ⊗ᵦ pi A}
    (h : ∀ i, X.id ⊗ₕᵦ eval A i ∘ᵦ f = X.id ⊗ₕᵦ eval A i ∘ᵦ g) :
    f = g :=
  Hom.ext
    (Obj.tensPi_ext (A := fun i => (A i).obj) (X := X.obj)
      (fun i => congrArg Hom.obj (h i)))

lemma tensPi_coext [DecidableEq ι] {f g : X ⊗ᵦ pi A ⟶ᵦ W}
    (h : ∀ i, f ∘ᵦ X.id ⊗ₕᵦ single A i = g ∘ᵦ X.id ⊗ₕᵦ single A i) :
    f = g :=
  Hom.ext
    (Obj.tensPi_coext (A := fun i => (A i).obj) (X := X.obj)
      (fun i => congrArg Hom.obj (h i)))

lemma eval_tensPi (X : C.Bundle) (A : ι → C.Bundle) (i : ι) :
    eval (fun j => X ⊗ᵦ A j) i ∘ᵦ (tensPi X A).hom = X.id ⊗ₕᵦ eval A i :=
  Hom.ext (Obj.eval_tensPi X.obj (fun i => (A i).obj) i)

lemma eval_tensPi_symm (X : C.Bundle) (A : ι → C.Bundle) (i : ι) :
    X.id ⊗ₕᵦ eval A i ∘ᵦ (tensPi X A).symm.hom = eval (fun j => X ⊗ᵦ A j) i :=
  Hom.ext (Obj.eval_tensPi_symm X.obj (fun i => (A i).obj) i)

lemma tensPi_single [DecidableEq ι] (X : C.Bundle) (A : ι → C.Bundle) (i : ι) :
    (tensPi X A).hom ∘ᵦ X.id ⊗ₕᵦ single A i = single (fun j => X ⊗ᵦ A j) i :=
  Hom.ext (Obj.tensPi_single X.obj (fun i => (A i).obj) i)

lemma tensPi_symm_single [DecidableEq ι] (X : C.Bundle) (A : ι → C.Bundle) (i : ι) :
    (tensPi X A).symm.hom ∘ᵦ single (fun j => X ⊗ᵦ A j) i = X.id ⊗ₕᵦ single A i :=
  Hom.ext (Obj.tensPi_symm_single X.obj (fun i => (A i).obj) i)

lemma prodTens_ext {f g : W ⟶ᵦ (X ×ᵦ Y) ⊗ᵦ Z}
    (h : fst X Y ⊗ₕᵦ Z.id ∘ᵦ f = fst X Y ⊗ₕᵦ Z.id ∘ᵦ g)
    (k : snd X Y ⊗ₕᵦ Z.id ∘ᵦ f = snd X Y ⊗ₕᵦ Z.id ∘ᵦ g) :
    f = g :=
  Hom.ext
    (Obj.prodTens_ext (X := X.obj) (Y := Y.obj) (Z := Z.obj)
      (congrArg Hom.obj h) (congrArg Hom.obj k))

lemma prodTens_coext {f g : (X ×ᵦ Y) ⊗ᵦ Z ⟶ᵦ W}
    (h : f ∘ᵦ inl X Y ⊗ₕᵦ Z.id = g ∘ᵦ inl X Y ⊗ₕᵦ Z.id)
    (k : f ∘ᵦ inr X Y ⊗ₕᵦ Z.id = g ∘ᵦ inr X Y ⊗ₕᵦ Z.id) :
    f = g :=
  Hom.ext
    (Obj.prodTens_coext (X := X.obj) (Y := Y.obj) (Z := Z.obj)
      (congrArg Hom.obj h) (congrArg Hom.obj k))

lemma fst_prodTens (X Y Z : C.Bundle) :
    fst _ _ ∘ᵦ (prodTens X Y Z).hom = fst X Y ⊗ₕᵦ Z.id :=
  Hom.ext (Obj.fst_prodTens X.obj Y.obj Z.obj)

lemma fst_prodTens_symm (X Y Z : C.Bundle) :
    fst X Y ⊗ₕᵦ Z.id ∘ᵦ (prodTens X Y Z).symm.hom = fst _ _ :=
  Hom.ext (Obj.fst_prodTens_symm X.obj Y.obj Z.obj)

lemma snd_prodTens (X Y Z : C.Bundle) :
    snd _ _ ∘ᵦ (prodTens X Y Z).hom = snd X Y ⊗ₕᵦ Z.id :=
  Hom.ext (Obj.snd_prodTens X.obj Y.obj Z.obj)

lemma snd_prodTens_symm (X Y Z : C.Bundle) :
    snd X Y ⊗ₕᵦ Z.id ∘ᵦ (prodTens X Y Z).symm.hom = snd _ _ :=
  Hom.ext (Obj.snd_prodTens_symm X.obj Y.obj Z.obj)

lemma prodTens_inl (X Y Z : C.Bundle) :
    (prodTens X Y Z).hom ∘ᵦ inl X Y ⊗ₕᵦ Z.id = inl _ _ :=
  Hom.ext (Obj.prodTens_inl X.obj Y.obj Z.obj)

lemma prodTens_symm_inl (X Y Z : C.Bundle) :
    (prodTens X Y Z).symm.hom ∘ᵦ inl _ _ = inl X Y ⊗ₕᵦ Z.id :=
  Hom.ext (Obj.prodTens_symm_inl X.obj Y.obj Z.obj)

lemma prodTens_inr (X Y Z : C.Bundle) :
    (prodTens X Y Z).hom ∘ᵦ inr X Y ⊗ₕᵦ Z.id = inr _ _ :=
  Hom.ext (Obj.prodTens_inr X.obj Y.obj Z.obj)

lemma prodTens_symm_inr (X Y Z : C.Bundle) :
    (prodTens X Y Z).symm.hom ∘ᵦ inr _ _ = inr X Y ⊗ₕᵦ Z.id :=
  Hom.ext (Obj.prodTens_symm_inr X.obj Y.obj Z.obj)

lemma tensProd_ext {f g : W ⟶ᵦ X ⊗ᵦ (Y ×ᵦ Z)}
    (h : X.id ⊗ₕᵦ fst Y Z ∘ᵦ f = X.id ⊗ₕᵦ fst Y Z ∘ᵦ g)
    (k : X.id ⊗ₕᵦ snd Y Z ∘ᵦ f = X.id ⊗ₕᵦ snd Y Z ∘ᵦ g) :
    f = g :=
  Hom.ext
    (Obj.tensProd_ext (X := X.obj) (Y := Y.obj) (Z := Z.obj)
      (congrArg Hom.obj h) (congrArg Hom.obj k))

lemma tensProd_coext {f g : X ⊗ᵦ (Y ×ᵦ Z) ⟶ᵦ W}
    (h : f ∘ᵦ X.id ⊗ₕᵦ inl Y Z = g ∘ᵦ X.id ⊗ₕᵦ inl Y Z)
    (k : f ∘ᵦ X.id ⊗ₕᵦ inr Y Z = g ∘ᵦ X.id ⊗ₕᵦ inr Y Z) :
    f = g :=
  Hom.ext
    (Obj.tensProd_coext (X := X.obj) (Y := Y.obj) (Z := Z.obj)
      (congrArg Hom.obj h) (congrArg Hom.obj k))

lemma fst_tensProd (X Y Z : C.Bundle) :
    fst _ _ ∘ᵦ (tensProd X Y Z).hom = X.id ⊗ₕᵦ fst Y Z :=
  Hom.ext (Obj.fst_tensProd X.obj Y.obj Z.obj)

lemma fst_tensProd_symm (X Y Z : C.Bundle) :
    X.id ⊗ₕᵦ fst Y Z ∘ᵦ (tensProd X Y Z).symm.hom = fst _ _ :=
  Hom.ext (Obj.fst_tensProd_symm X.obj Y.obj Z.obj)

lemma snd_tensProd (X Y Z : C.Bundle) :
    snd _ _ ∘ᵦ (tensProd X Y Z).hom = X.id ⊗ₕᵦ snd Y Z :=
  Hom.ext (Obj.snd_tensProd X.obj Y.obj Z.obj)

lemma snd_tensProd_symm (X Y Z : C.Bundle) :
    X.id ⊗ₕᵦ snd Y Z ∘ᵦ (tensProd X Y Z).symm.hom = snd _ _ :=
  Hom.ext (Obj.snd_tensProd_symm X.obj Y.obj Z.obj)

lemma tensProd_inl (X Y Z : C.Bundle) :
    (tensProd X Y Z).hom ∘ᵦ X.id ⊗ₕᵦ inl Y Z = inl _ _ :=
  Hom.ext (Obj.tensProd_inl X.obj Y.obj Z.obj)

lemma tensProd_symm_inl (X Y Z : C.Bundle) :
    (tensProd X Y Z).symm.hom ∘ᵦ inl _ _ = X.id ⊗ₕᵦ inl Y Z :=
  Hom.ext (Obj.tensProd_symm_inl X.obj Y.obj Z.obj)

lemma tensProd_inr (X Y Z : C.Bundle) :
    (tensProd X Y Z).hom ∘ᵦ X.id ⊗ₕᵦ inr Y Z = inr _ _ :=
  Hom.ext (Obj.tensProd_inr X.obj Y.obj Z.obj)

lemma tensProd_symm_inr (X Y Z : C.Bundle) :
    (tensProd X Y Z).symm.hom ∘ᵦ inr _ _ = X.id ⊗ₕᵦ inr Y Z :=
  Hom.ext (Obj.tensProd_symm_inr X.obj Y.obj Z.obj)

end OAI.NumberTheory.BSD.AC.Bundle
