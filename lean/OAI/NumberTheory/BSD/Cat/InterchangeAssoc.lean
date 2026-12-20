module
public import OAI.NumberTheory.BSD.Cat.Interchange
public import OAI.NumberTheory.BSD.Cat.Sq
import OAI.NumberTheory.BSD.Cat.InterchangeMore
import OAI.NumberTheory.BSD.Cat.Wire.Bridge

/-!
# Associative and commutative splittings and middle-four interchange

In particular componentwise tensor product of two such splittings
is again associative and commutative.
-/

public section

namespace OAI.NumberTheory.ShaFiniteness.Stage

variable {C : Stage} [C.Tensor]

namespace Obj

section Laws
open CategoryTheory MonoidalCategory
open scoped BSD.Cat.Wire.Bridge

private theorem interchange_eq (A B X Y : C.Obj) :
    (interchange A B X Y).hom = tensorμ A B X Y := by
  unfold tensorμ
  simp only [← whiskerLeft_comp_assoc]
  rfl

private theorem aux {D : Type*} [Category* D] [MonoidalCategory D] [SymmetricCategory D]
    (A B X Y : D) :
    tensorμ A B X Y ≫ (β_ _ _).hom =
      ((β_ _ _).hom ⊗ₘ (β_ _ _).hom) ≫ tensorμ B A Y X := by
  simp [tensorμ, SymmetricCategory.braiding_swap_eq_inv_braiding B X, tensorHom_def]

theorem braid_interchange (A B X Y : C.Obj) :
    (braid _ _).hom ∘ₒ (interchange A B X Y).hom =
    (interchange B A Y X).hom ∘ₒ (braid A B).hom ⊗ₕ (braid X Y).hom := by
  rw [interchange_eq, interchange_eq]
  exact aux A B X Y

theorem assoc_interchange (A B D X Y Z : C.Obj) :
    (assoc _ _ _).hom ∘ₒ
      ((interchange A B X Y).hom ⊗ₕ (D ⊗ₒ Z).id) ∘ₒ
      (interchange (A ⊗ₒ B) D (X ⊗ₒ Y) Z).hom =
    ((A ⊗ₒ X).id ⊗ₕ (interchange B D Y Z).hom) ∘ₒ
      (interchange A (B ⊗ₒ D) X (Y ⊗ₒ Z)).hom ∘ₒ
      ((assoc A B D).hom ⊗ₕ (assoc X Y Z).hom) := by
  simp only [interchange_eq]
  exact associator_monoidal A B D X Y Z

theorem interchange_assoc (A B D X Y Z : C.Obj) :
    ((assoc A B D).hom ⊗ₕ (assoc X Y Z).hom) ∘ₒ
      (interchange (A ⊗ₒ B) (X ⊗ₒ Y) D Z).hom ∘ₒ
      ((interchange A X B Y).hom ⊗ₕ (D ⊗ₒ Z).id) =
    (interchange A X (B ⊗ₒ D) (Y ⊗ₒ Z)).hom ∘ₒ
      ((A ⊗ₒ X).id ⊗ₕ (interchange B Y D Z).hom) ∘ₒ
      (assoc _ _ _).hom := by
  simp only [interchange_eq]
  exact tensor_associativity A X B Y D Z

end Laws

theorem interchange_braid (A B X Y : C.Obj) :
    (interchange X Y A B).hom ∘ₒ (braid (A ⊗ₒ B) (X ⊗ₒ Y)).hom =
      (braid A X).hom ⊗ₕ (braid B Y).hom ∘ₒ (interchange A B X Y).hom := by
  have s : Sq _ _ _ _ := ⟨braid_interchange A X B Y⟩
  have h := s.hinv.w
  rw [interchange_symm, interchange_symm] at h
  exact h.symm

end Obj

open Obj

variable {A B D P Q R : C.Obj}
variable {X Y Z U V W : C.Obj}

/-- A test of commutativity for a pair of splittings. -/
structure Cocomm (p : P ⟶ₒ A ⊗ₒ B) (p' : P ⟶ₒ B ⊗ₒ A) : Prop where
  w : (braid A B).hom ∘ₒ p = p'

/-- A test of associativity for four splittings. -/
structure Coassoc (p : P ⟶ₒ A ⊗ₒ B) (s : R ⟶ₒ P ⊗ₒ D)
    (q : Q ⟶ₒ B ⊗ₒ D) (t : R ⟶ₒ A ⊗ₒ Q) : Prop where
  w : (assoc A B D).hom ∘ₒ p ⊗ₕ D.id ∘ₒ s = A.id ⊗ₕ q ∘ₒ t

/-- Componentwise tensor product of splittings. -/
@[expose] noncomputable def Obj.Hom.splitTensor
    (p : P ⟶ₒ A ⊗ₒ B) (u : U ⟶ₒ X ⊗ₒ Y) :
    P ⊗ₒ U ⟶ₒ (A ⊗ₒ X) ⊗ₒ (B ⊗ₒ Y) :=
  (interchange A B X Y).hom ∘ₒ p ⊗ₕ u

section

variable {p : P ⟶ₒ A ⊗ₒ B} {u : U ⟶ₒ X ⊗ₒ Y}
variable {p' : P ⟶ₒ B ⊗ₒ A} {u' : U ⟶ₒ Y ⊗ₒ X}

theorem Cocomm.splitTensor (hp : Cocomm p p') (hu : Cocomm u u') :
    Cocomm (p.splitTensor u) (p'.splitTensor u') := by
  constructor
  unfold Hom.splitTensor
  rw [← Hom.assoc, braid_interchange, Hom.assoc, ← Hom.tens_comp, hp.w, hu.w]

theorem Cocomm.test (hu : Cocomm u u') {f : A ⟶ₒ X} {g : B ⟶ₒ Y} {h : P ⟶ₒ U}
    (e : Sq h (f ⊗ₕ g) p u) (e' : Sq h (g ⊗ₕ f) p' u') :
    g ⊗ₕ f ∘ₒ (braid A B).hom ∘ₒ p = g ⊗ₕ f ∘ₒ p' := by
  rw [(e.horiz (braid_sq f g).flip).w, e'.w, hu.w]

theorem Cocomm.of_iso (hu : Cocomm u u') {f : A ≅ₒ X} {g : B ≅ₒ Y} {h : P ⟶ₒ U}
    (e : Sq h (f.hom ⊗ₕ g.hom) p u) (e' : Sq h (g.hom ⊗ₕ f.hom) p' u') :
    Cocomm p p' :=
  ⟨Hom.ext fun x => (g.tens f).injective (DFunLike.congr_fun (hu.test e e') x)⟩

end

section

variable {p : P ⟶ₒ A ⊗ₒ B} {s : R ⟶ₒ P ⊗ₒ D}
variable {q : Q ⟶ₒ B ⊗ₒ D} {t : R ⟶ₒ A ⊗ₒ Q}
variable {u : U ⟶ₒ X ⊗ₒ Y} {s' : W ⟶ₒ U ⊗ₒ Z}
variable {v : V ⟶ₒ Y ⊗ₒ Z} {t' : W ⟶ₒ X ⊗ₒ V}

theorem Coassoc.test (hu : Coassoc u s' v t')
    {f : A ⟶ₒ X} {g : B ⟶ₒ Y} {h : D ⟶ₒ Z} {i : P ⟶ₒ U} {j : Q ⟶ₒ V} {k : R ⟶ₒ W}
    (ep : Sq i (f ⊗ₕ g) p u) (es : Sq k (i ⊗ₕ h) s s')
    (eq : Sq j (g ⊗ₕ h) q v) (et : Sq k (f ⊗ₕ j) t t') :
    f ⊗ₕ g ⊗ₕ h ∘ₒ (assoc A B D).hom ∘ₒ p ⊗ₕ D.id ∘ₒ s =
    f ⊗ₕ g ⊗ₕ h ∘ₒ A.id ⊗ₕ q ∘ₒ t := by
  have l := ((es.horiz (ep.tens (.hid h))).horiz (assoc_sq f g h).flip).w
  have r := (et.horiz ((Sq.hid f).tens eq)).w
  rw [hu.w] at l
  exact l.trans r.symm

theorem Coassoc.of_iso (hu : Coassoc u s' v t')
    {f : A ≅ₒ X} {g : B ≅ₒ Y} {h : D ≅ₒ Z} {i : P ⟶ₒ U} {j : Q ⟶ₒ V} {k : R ⟶ₒ W}
    (ep : Sq i (f.hom ⊗ₕ g.hom) p u) (es : Sq k (i ⊗ₕ h.hom) s s')
    (eq : Sq j (g.hom ⊗ₕ h.hom) q v) (et : Sq k (f.hom ⊗ₕ j) t t') :
    Coassoc p s q t :=
  ⟨Hom.ext fun x =>
    (f.tens (g.tens h)).injective (DFunLike.congr_fun (hu.test ep es eq et) x)⟩

variable (p s q t u s' v t')

private theorem flattenL :
    (p.splitTensor u) ⊗ₕ (D ⊗ₒ Z).id ∘ₒ s.splitTensor s' =
    ((interchange A B X Y).hom ⊗ₕ (D ⊗ₒ Z).id ∘ₒ
      (interchange (A ⊗ₒ B) D (X ⊗ₒ Y) Z).hom) ∘ₒ
    (p ⊗ₕ D.id ∘ₒ s) ⊗ₕ (u ⊗ₕ Z.id ∘ₒ s') := by
  unfold Hom.splitTensor
  have sq := (interchange_sq p D.id u Z.id).flip
  rw [id_tens_id] at sq
  rw [Hom.tens_comp, Hom.assoc, ← sq.w_assoc, Hom.tens_comp_tens_assoc, Hom.id_comp]

private theorem flattenR :
    (A ⊗ₒ X).id ⊗ₕ (q.splitTensor v) ∘ₒ t.splitTensor t' =
    ((A ⊗ₒ X).id ⊗ₕ (interchange B D Y Z).hom ∘ₒ
      (interchange A (B ⊗ₒ D) X (Y ⊗ₒ Z)).hom) ∘ₒ
    (A.id ⊗ₕ q ∘ₒ t) ⊗ₕ (X.id ⊗ₕ v ∘ₒ t') := by
  unfold Hom.splitTensor
  have sq := (interchange_sq A.id q X.id v).flip
  rw [id_tens_id] at sq
  rw [Hom.tens_comp, Hom.assoc, ← sq.w_assoc, Hom.tens_comp_tens_assoc, Hom.id_comp]

variable {p s q t u s' v t'}

theorem Coassoc.splitTensor (hp : Coassoc p s q t) (hu : Coassoc u s' v t') :
    Coassoc (p.splitTensor u) (s.splitTensor s') (q.splitTensor v) (t.splitTensor t') := by
  constructor
  rw [flattenL, flattenR, ← Hom.assoc, assoc_interchange]
  rw [← hp.w, ← hu.w, Hom.tens_comp (assoc ..).hom]
  rfl

end

theorem Sq.splitTensor
    {p : P ⟶ₒ A ⊗ₒ B} {q : Q ⟶ₒ D ⊗ₒ R}
    {u : U ⟶ₒ X ⊗ₒ Y} {v : V ⟶ₒ Z ⊗ₒ W}
    {a : P ⟶ₒ Q} {b : A ⟶ₒ D} {c : B ⟶ₒ R}
    {x : U ⟶ₒ V} {y : X ⟶ₒ Z} {z : Y ⟶ₒ W}
    (hp : Sq a (b ⊗ₕ c) p q) (hu : Sq x (y ⊗ₕ z) u v) :
    Sq (a ⊗ₕ x) ((b ⊗ₕ y) ⊗ₕ (c ⊗ₕ z)) (p.splitTensor u) (q.splitTensor v) :=
  (hp.tens hu).horiz (interchange_sq b c y z).flip

end OAI.NumberTheory.ShaFiniteness.Stage
