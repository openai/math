module

public import OAI.NumberTheory.BSD.Cat.Pairing
public import OAI.NumberTheory.BSD.Cat.InterchangeMore
import OAI.NumberTheory.BSD.Cat.Link

/-!
# Further tensor permutation isomorphisms and pairings

* `X.exchangeLeft Y Z` swaps the first two slots of X(YZ);
  `exchangeRight` swaps the last two of (XY)Z.
* Pairings for tensoring with parameters (besides the already
  defined `Pairing.tensLeft`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage
variable {C : Stage} [C.Tensor]

namespace Obj

variable {X Y Z X' Y' Z' : C.Obj}

section
variable (X Y Z)

def exchangeLeft : X ⊗ₒ Y ⊗ₒ Z ≅ₒ Y ⊗ₒ X ⊗ₒ Z :=
  (assoc X Y Z).symm.trans (((braid X Y).tens (.refl Z)).trans (assoc Y X Z))

def exchangeRight : (X ⊗ₒ Y) ⊗ₒ Z ≅ₒ (X ⊗ₒ Z) ⊗ₒ Y :=
  (assoc X Y Z).trans (((Iso.refl X).tens (braid Y Z)).trans (assoc X Z Y).symm)

@[simp] theorem exchangeLeft_symm : (exchangeLeft X Y Z).symm = exchangeLeft Y X Z := by
  simp [exchangeLeft, Iso.trans_assoc]

@[simp] theorem exchangeRight_symm : (exchangeRight X Y Z).symm = exchangeRight X Z Y := by
  simp [exchangeRight, Iso.trans_assoc]

end

variable (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') (h : Z ⟶ₒ Z')

theorem exchangeLeft_sq :
    Sq (exchangeLeft X Y Z).hom (exchangeLeft X' Y' Z').hom
      (f ⊗ₕ g ⊗ₕ h) (g ⊗ₕ f ⊗ₕ h) :=
  (assoc_sq f g h).vinv.vert (((braid_sq f g).tens (.vid h)).vert (assoc_sq g f h))

theorem exchangeRight_sq :
    Sq (exchangeRight X Y Z).hom (exchangeRight X' Y' Z').hom
      ((f ⊗ₕ g) ⊗ₕ h) ((f ⊗ₕ h) ⊗ₕ g) :=
  (assoc_sq f g h).vert (((Sq.vid f).tens (braid_sq g h)).vert (assoc_sq f h g).vinv)

theorem exchangeLeft_nat :
    (exchangeLeft X' Y' Z').hom ∘ₒ f ⊗ₕ g ⊗ₕ h =
      g ⊗ₕ f ⊗ₕ h ∘ₒ (exchangeLeft X Y Z).hom := (exchangeLeft_sq f g h).w

theorem exchangeRight_nat :
    (exchangeRight X' Y' Z').hom ∘ₒ (f ⊗ₕ g) ⊗ₕ h =
      (f ⊗ₕ h) ⊗ₕ g ∘ₒ (exchangeRight X Y Z).hom := (exchangeRight_sq f g h).w

end Obj

namespace AddFun.Link

variable {D : Stage} [D.Tensor] {P : AddFun C D} [P.Monoidal]
  {X Y Z : C.Obj} {x y z : D.Obj}
  (a : P.Link X x) (b : P.Link Y y) (c : P.Link Z z)

@[xfer] theorem rel_exchangeLeft :
    (a.tens (b.tens c)).relIso (b.tens (a.tens c))
      (X.exchangeLeft Y Z) (x.exchangeLeft y z) :=
  (a.rel_assoc b c).symm.trans (((a.rel_braid b).tens c.rel_refl).trans (b.rel_assoc a c))

@[xfer] theorem rel_exchangeRight :
    ((a.tens b).tens c).relIso ((a.tens c).tens b)
      (X.exchangeRight Y Z) (x.exchangeRight y z) :=
  (a.rel_assoc b c).trans ((a.rel_refl.tens (b.rel_braid c)).trans (a.rel_assoc c b).symm)

end AddFun.Link

namespace AddFun.Pairing

def tensRightSecond (A : C.Obj) : Pairing A.tensRight (.id C) A.tensRight where
  iso X Y := X.assoc Y A
  nat f g := Obj.assoc_sq f g A.id

def tensLeftSecond (A : C.Obj) : Pairing A.tensLeft (.id C) A.tensLeft where
  iso X Y := A.exchangeLeft X Y
  nat f g := Obj.exchangeLeft_sq A.id f g

def tensRightFirst (A : C.Obj) : Pairing A.tensRight A.tensRight (.id C) where
  iso X Y := X.exchangeRight Y A
  nat f g := Obj.exchangeRight_sq f g A.id

def tensBothLeft (A B : C.Obj) :
    Pairing (A ⊗ₒ B).tensLeft A.tensLeft B.tensLeft where
  iso X Y := A.interchange B X Y
  nat f g := by
    have h := Obj.interchange_sq A.id B.id f g
    rw [Obj.id_tens_id] at h
    exact h

def tensBothRight (A B : C.Obj) :
    Pairing (A ⊗ₒ B).tensRight A.tensRight B.tensRight where
  iso X Y := X.interchange Y A B
  nat f g := by
    have h := Obj.interchange_sq f g A.id B.id
    rw [Obj.id_tens_id] at h
    exact h

end AddFun.Pairing
end OAI.NumberTheory.ShaFiniteness.Stage
