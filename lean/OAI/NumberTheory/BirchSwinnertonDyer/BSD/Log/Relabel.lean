module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Kronecker
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Additive

/-!
# Relabeling and coherence

Relabeling the coordinates is common to the associativity, commutativity,
and unit isomorphisms of external products. This makes coherence statements
simple: a composite of relabelings depends only on what it does to labels.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Log
variable {I : Type*} {R : I → Type*} [∀ i, Ring (R i)] {C D E : Control R}
namespace Proj

/-- Relabeling of coordinates respecting the raw projectors. -/
structure Relabel (X Y : Proj C) where
  e (i : I) : X.n i ≃ Y.n i
  natural (i x y) : Y.e i (e i x) (e i y) = X.e i x y

namespace Relabel
variable {X Y Z : Proj C} (r : Relabel X Y)

@[ext] theorem ext {r s : Relabel X Y} (h : ∀ i x, r.e i x = s.e i x) : r = s := by
  cases r; cases s
  congr
  exact funext (fun i => Equiv.ext (h i))

def refl (X : Proj C) : Relabel X X :=
  ⟨fun _ => Equiv.refl _, fun _ _ _ => rfl⟩

def trans (s : Relabel Y Z) : Relabel X Z :=
  ⟨fun i => (r.e i).trans (s.e i), fun _ _ _ => (s.natural ..).trans (r.natural ..)⟩

def symm : Relabel Y X :=
  ⟨fun i => (r.e i).symm, fun _ _ _ => by rw [← r.natural]; simp⟩

@[simp] theorem trans_symm : r.trans r.symm = refl X :=
  ext fun _ _ => Equiv.symm_apply_apply ..
@[simp] theorem symm_trans : r.symm.trans r = refl Y :=
  ext fun _ _ => Equiv.apply_symm_apply ..

def mat : MF R Y.n X.n :=
  fun i => Matrix.of fun x y => Y.e i x (r.e i y)

def perm := MF.insert R (fun i => (r.e i).toFun)

theorem good_perm : C.Good r.perm := C.good_insert X.size Y.size _

theorem perm_eq_select : r.perm = MF.select R (fun i => (r.e i).symm.toFun) := by
  ext i x y
  simp [perm, Equiv.symm_apply_eq]
  simp [eq_comm]

theorem mat_eq₁ : r.mat = Y.e * r.perm := by
  ext i x y; exact (MF.mul_insert_apply (fun i => r.e i) Y.e i x y).symm

theorem mat_eq₂ : r.mat = r.perm * X.e := by
  ext i x y
  rw [perm_eq_select, MF.select_mul_apply, ← r.natural]
  simp [mat]

def rep : Rep X Y where
  mat := r.mat
  good := by rw [mat_eq₁]; exact Y.good.mul r.good_perm
  right := by rw [mat_eq₂, MF.mul_assoc]; exact X.idem'.mul_left r.good_perm
  left := by rw [mat_eq₁, ← MF.mul_assoc]; exact Y.idem'.mul_right r.good_perm

/-- The induced isomorphism (arrow). -/
def hom : X ⟶ Y := r.rep.arrow

theorem rel_mat_hom : C.Rel r.hom.mat r.mat := r.rep.rel_mat_arrow
@[simp] theorem mat_hom [C.Exact] : r.hom.mat = r.mat := r.rel_mat_hom.eq

@[simp] theorem refl_hom : (refl X).hom = 𝟙 X := rfl

theorem pre_rep (a : Rep Y Z) :
    C.Rel (r.rep.comp a).mat (a.mat * r.perm) := by
  change C.Rel (a.mat * r.mat) _
  rw [mat_eq₁, ← MF.mul_assoc]
  exact a.right.mul_right r.good_perm

theorem post_rep (a : Rep Z X) :
    C.Rel (a.comp r.rep).mat (r.perm * a.mat) := by
  change C.Rel (r.mat * a.mat) _
  rw [mat_eq₂, MF.mul_assoc]
  exact a.left.mul_left r.good_perm

theorem square {X' Y' : Proj C} (s : Relabel X' Y')
    (a : Rep X X') (b : Rep Y Y')
    (h : ∀ i x y, b.mat i (s.e i x) (r.e i y) = a.mat i x y) :
    a.arrow ≫ s.hom = r.hom ≫ b.arrow := by
  have e : s.perm * a.mat = b.mat * r.perm := by
    ext i x y
    rw [s.perm_eq_select, MF.select_mul_apply, ← h, perm, MF.mul_insert_apply]
    simp
  rw [hom, hom, Rep.arrow_comp_arrow, Rep.arrow_comp_arrow, Rep.arrow_eq_iff]
  refine (s.post_rep _).trans ?_
  rw [e]
  exact (r.pre_rep _).symm

theorem hom_comp (s : Relabel Y Z) : r.hom ≫ s.hom = (r.trans s).hom := by
  rw [hom, hom, hom, Rep.arrow_comp_arrow, Rep.arrow_eq_iff]
  exact (r.pre_rep _).trans (.of_eq Z.size X.size (by
    ext i x y; rw [perm, MF.mul_insert_apply]; rfl))

@[simps] def iso : X ≅ Y where
  hom := r.hom
  inv := r.symm.hom
  hom_inv_id := by simp [hom_comp]
  inv_hom_id := by simp [hom_comp]

instance : IsIso r.hom := inferInstanceAs (IsIso r.iso.hom)

section
variable {J : Type*} {f : J → I} {F : Control (fun j => R (f j))} (t : Reindex C f F)

def pull : Relabel (t.functor.obj X) (t.functor.obj Y) :=
  ⟨fun j => r.e (f j), fun _ => r.natural _⟩

theorem pull_hom : t.functor.map r.hom = (r.pull t).hom := t.map_arrow r.rep
end

section
variable (K : Kronecker C D E) {X' Y' : Proj D} (s : Relabel X' Y')

def kron : Relabel (K.obj X X') (K.obj Y Y') where
  e i := Equiv.prodCongr (r.e i) (s.e i)
  natural _ _ _ := congrArg₂ (· * ·) (r.natural ..) (s.natural ..)

theorem kron_hom : K.map r.hom s.hom = (r.kron K s).hom := K.map_arrow r.rep s.rep
end

end Relabel

/-- Standard rank-one object. -/
abbrev one (C : Control R) := free C 1 C.size_one

end Proj

namespace Kronecker
open Proj

section
variable (K : Kronecker C D E) (L : Kronecker D C E)

def braid (X : Proj C) (Y : Proj D) : Relabel (K.obj X Y) (L.obj Y X) where
  e _ := Equiv.prodComm _ _
  natural _ _ _ := (K.commute X.good Y.good ..).symm.eq

@[reassoc] theorem braid_natural {X X' : Proj C} {Y Y' : Proj D} (f : X ⟶ X') (g : Y ⟶ Y') :
    K.map f g ≫ (K.braid L X' Y').hom = (K.braid L X Y).hom ≫ L.map g f := by
  induction f using Hom.induction
  induction g using Hom.induction
  rename_i a b
  rw [map_arrow, map_arrow]
  exact Relabel.square _ _ _ _ (fun _ _ _ => (K.commute a.good b.good ..).symm.eq)
end

section
variable {D₁ D₂ T : Control R} (K : Kronecker C D D₁) (L : Kronecker D₁ E T)
  (M : Kronecker D E D₂) (N : Kronecker C D₂ T)

def assoc (X : Proj C) (Y : Proj D) (Z : Proj E) :
    Relabel (L.obj (K.obj X Y) Z) (N.obj X (M.obj Y Z)) where
  e _ := Equiv.prodAssoc _ _ _
  natural _ _ _ := (mul_assoc ..).symm

@[reassoc] theorem assoc_natural {X X' : Proj C} {Y Y' : Proj D} {Z Z' : Proj E}
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    L.map (K.map f g) h ≫ (K.assoc L M N X' Y' Z').hom =
      (K.assoc L M N X Y Z).hom ≫ N.map f (M.map g h) := by
  induction f using Hom.induction
  induction g using Hom.induction
  induction h using Hom.induction
  simp only [map_arrow]
  exact Relabel.square _ _ _ _ (fun _ _ _ => (mul_assoc ..).symm)
end

section
variable (K : Kronecker C D E) (t : Reindex C (fun i => i) E) (s : Reindex D (fun i => i) E)

def runit (X : Proj C) : Relabel (K.obj X (one D)) (t.functor.obj X) where
  e _ := Equiv.prodPUnit _
  natural i x y := by
    change X.e i x.1 y.1 = X.e i x.1 y.1 * (1 : Matrix Unit Unit (R i)) () ()
    simp

@[reassoc] theorem runit_natural {X X' : Proj C} (f : X ⟶ X') :
    K.map f (𝟙 _) ≫ (K.runit t X').hom =
      (K.runit t X).hom ≫ t.functor.map f := by
  induction f using Hom.induction
  rename_i a
  rw [Proj.id_eq, map_arrow, t.map_arrow]
  apply Relabel.square
  intro i x y
  change a.mat i x.1 y.1 = a.mat i x.1 y.1 * (1 : Matrix Unit Unit (R i)) () ()
  simp

def lunit (Y : Proj D) : Relabel (K.obj (one C) Y) (s.functor.obj Y) where
  e _ := Equiv.punitProd _
  natural i x y := by
    change Y.e i x.2 y.2 = (1 : Matrix Unit Unit (R i)) () () * Y.e i x.2 y.2
    simp

@[reassoc] theorem lunit_natural {Y Y' : Proj D} (g : Y ⟶ Y') :
    K.map (𝟙 _) g ≫ (K.lunit s Y').hom =
      (K.lunit s Y).hom ≫ s.functor.map g := by
  induction g using Hom.induction
  rename_i b
  rw [Proj.id_eq, map_arrow, s.map_arrow]
  apply Relabel.square
  intro i x y
  change b.mat i x.2 y.2 = (1 : Matrix Unit Unit (R i)) () () * b.mat i x.2 y.2
  simp
end

section
variable {J : Type*} {p : J → I} {C' D' E' : Control (fun j => R (p j))}
  (K : Kronecker C D E) (K' : Kronecker C' D' E')
  (r : Reindex C p C') (s : Reindex D p D') (t : Reindex E p E')

theorem reindex_map {X X' : Proj C} {Y Y' : Proj D} (f : X ⟶ X') (g : Y ⟶ Y') :
    t.functor.map (K.map f g) = K'.map (r.functor.map f) (s.functor.map g) := by
  induction f using Hom.induction
  induction g using Hom.induction
  simp only [map_arrow, Reindex.map_arrow]
  rfl
end

/-! Example coherence proof: pentagon. -/

example (K : Kronecker C C C) (X Y Z W : Proj C) :
    (K.assoc K K K (K.obj X Y) Z W).hom ≫ (K.assoc K K K X Y (K.obj Z W)).hom =
      K.map (K.assoc K K K X Y Z).hom (𝟙 W) ≫
      (K.assoc K K K X (K.obj Y Z) W).hom ≫
      K.map (𝟙 X) (K.assoc K K K Y Z W).hom := by
  simp only [← Relabel.refl_hom, Relabel.kron_hom, Relabel.hom_comp]
  apply congrArg Relabel.hom
  ext
  rfl

end Kronecker
end BSD.Log

end OAI.NumberTheory.BirchSwinnertonDyer
