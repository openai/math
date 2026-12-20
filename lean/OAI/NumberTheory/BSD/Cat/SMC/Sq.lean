module
public import OAI.NumberTheory.BSD.Cat.SMC

/-!
# Commutative squares in an SMC
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Cat.SMC
open Obj

variable {C : SMC} {D : SMC} {A B X Y P Q : C.Obj}

/-- A commutative square in a SMC. Order: **left, right, top, bottom**.
```
  A --t-→ B
  |       |
  l       r
  ↓       ↓
  X --b-→ Y
``` -/
structure Sq (l : A ⟶ˢ X) (r : B ⟶ˢ Y) (t : A ⟶ˢ B) (b : X ⟶ˢ Y) : Prop where
  w : r ∘ˢ t = b ∘ˢ l

namespace Sq
variable {l : A ⟶ˢ X} {r : B ⟶ˢ Y} {t : A ⟶ˢ B} {b : X ⟶ˢ Y}

theorem w_assoc (h : Sq l r t b) (f : P ⟶ˢ A) : r ∘ˢ t ∘ˢ f = b ∘ˢ l ∘ˢ f :=
  by simpa using congrArg (· ∘ˢ f) h.w

theorem flip (h : Sq l r t b) : Sq t b l r := ⟨h.w.symm⟩

theorem hid (l : A ⟶ˢ X) : Sq l l A.id X.id := ⟨by simp⟩
theorem vid (t : A ⟶ˢ B) : Sq A.id B.id t t := ⟨by simp⟩

theorem horiz {t' : B ⟶ˢ P} {b' : Y ⟶ˢ Q} {r' : P ⟶ˢ Q}
    (h : Sq l r t b) (h' : Sq r r' t' b') :
    Sq l r' (t' ∘ˢ t) (b' ∘ˢ b) :=
  ⟨by rw [h'.w_assoc, h.w, Hom.assoc]⟩

theorem vert {l' : X ⟶ˢ P} {r' : Y ⟶ˢ Q} {b' : P ⟶ˢ Q}
    (h : Sq l r t b) (h' : Sq l' r' b b') :
    Sq (l' ∘ˢ l) (r' ∘ˢ r) t b' :=
  (h.flip.horiz h'.flip).flip

theorem hinv {t : A ≅ˢ B} {b : X ≅ˢ Y} (h : Sq l r t.hom b.hom) :
    Sq r l t.inv b.inv := by
  constructor
  apply b.cancel_left
  rw [← h.w_assoc, t.hom_inv, Hom.comp_id, b.hom_inv_assoc]

theorem vinv {l : A ≅ˢ X} {r : B ≅ˢ Y} (h : Sq l.hom r.hom t b) :
    Sq l.inv r.inv b t :=
  h.flip.hinv.flip

theorem map (h : Sq l r t b) (F : Fun C D) :
    Sq (F.map l) (F.map r) (F.map t) (F.map b) :=
  ⟨by rw [← F.map_comp, h.w, F.map_comp]⟩

end Sq

variable [C.Tensor] [D.Tensor]
variable {X' Y' Z Z' : C.Obj}

theorem Sq.tens {A A' B B' : C.Obj}
    {l : A ⟶ˢ X} {r : B ⟶ˢ Y} {t : A ⟶ˢ B} {b : X ⟶ˢ Y}
    {l' : A' ⟶ˢ X'} {r' : B' ⟶ˢ Y'} {t' : A' ⟶ˢ B'} {b' : X' ⟶ˢ Y'}
    (h : Sq l r t b) (h' : Sq l' r' t' b') :
    Sq (l ⊗ʰ l') (r ⊗ʰ r') (t ⊗ʰ t') (b ⊗ʰ b') :=
  ⟨by rw [Hom.tens_comp_tens, h.w, h'.w, Hom.tens_comp]⟩

namespace Obj

theorem assoc_sq (f : X ⟶ˢ X') (g : Y ⟶ˢ Y') (h : Z ⟶ˢ Z') :
    Sq (assoc X Y Z).hom (assoc X' Y' Z').hom
      ((f ⊗ʰ g) ⊗ʰ h) (f ⊗ʰ g ⊗ʰ h) :=
  ⟨assoc_nat f g h⟩

theorem braid_sq (f : X ⟶ˢ X') (g : Y ⟶ˢ Y') :
    Sq (braid X Y).hom (braid X' Y').hom (f ⊗ʰ g) (g ⊗ʰ f) :=
  ⟨braid_nat f g⟩

theorem unitLeft_sq (f : X ⟶ˢ X') :
    Sq (unitLeft X).hom (unitLeft X').hom (C.unit.id ⊗ʰ f) f :=
  ⟨unitLeft_nat f⟩

theorem unitRight_sq (f : X ⟶ˢ X') :
    Sq (unitRight X).hom (unitRight X').hom (f ⊗ʰ C.unit.id) f :=
  ⟨unitRight_nat f⟩

end Obj

namespace Fun

variable (F : Fun C D) [F.Monoidal]

theorem tensIso_sq (f : X ⟶ˢ X') (g : Y ⟶ˢ Y') :
    Sq (F.tensIso X Y).hom (F.tensIso X' Y').hom
      (F.map (f ⊗ʰ g)) (F.map f ⊗ʰ F.map g) :=
  ⟨F.tensIso_nat f g⟩

theorem tensIso_assoc (X Y Z : C.Obj) :
    Sq (((F.tensIso X Y).hom ⊗ʰ (F.obj Z).id) ∘ˢ (F.tensIso _ _).hom)
      (((F.obj X).id ⊗ʰ (F.tensIso Y Z).hom) ∘ˢ (F.tensIso _ _).hom)
      (F.map (assoc X Y Z).hom) (assoc (F.obj X) (F.obj Y) (F.obj Z)).hom :=
  ⟨by rw [Hom.assoc]; exact Monoidal.assoc X Y Z⟩

theorem tensIso_braid (X Y : C.Obj) :
    Sq (F.tensIso X Y).hom (F.tensIso Y X).hom
      (F.map (braid X Y).hom) (braid (F.obj X) (F.obj Y)).hom :=
  ⟨Monoidal.braid X Y⟩

theorem tensIso_unitLeft (X : C.Obj) :
    Sq ((F.unitIso.hom ⊗ʰ (F.obj X).id) ∘ˢ (F.tensIso _ _).hom)
      (F.obj X).id
      (F.map X.unitLeft.hom) (F.obj X).unitLeft.hom :=
  ⟨by rw [Hom.id_comp]; exact Monoidal.unitLeft X⟩

theorem tensIso_unitRight (X : C.Obj) :
    Sq (((F.obj X).id ⊗ʰ F.unitIso.hom) ∘ˢ (F.tensIso _ _).hom)
      (F.obj X).id
      (F.map X.unitRight.hom) (F.obj X).unitRight.hom :=
  ⟨by rw [Hom.id_comp]; exact Monoidal.unitRight X⟩

theorem tensIso_nat_assoc (f : X ⟶ˢ X') (g : Y ⟶ˢ Y') {W : D.Obj}
    (h : W ⟶ˢ F.obj (X ⊗ˢ Y)) :
    (F.tensIso X' Y').hom ∘ˢ F.map (f ⊗ʰ g) ∘ˢ h =
      (F.map f ⊗ʰ F.map g) ∘ˢ (F.tensIso X Y).hom ∘ˢ h :=
  (F.tensIso_sq f g).w_assoc h

end Fun
end OAI.NumberTheory.BSD.Cat.SMC
