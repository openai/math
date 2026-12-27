module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Category
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-! Lifting operations on raw matrices, such as reindexing. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Log

universe u v u' v'

variable {I : Type u} {R : I → Type v} [∀ i, Ring (R i)] {C : Control R}
  {J : Type u'} {S : J → Type v'} [∀ j, Ring (S j)] {D : Control S}

/-- A transformation of shapes and raw matrices inducing an additive functor.
Like a map of nonunital rings, this need not preserve identity matrices.
`map` is total for convenience; conditions apply only to good matrices. -/
structure Transform (C : Control R) (D : Control S) where
  shape : (I → Shape) → J → Shape
  map {m n} : MF R m n → MF S (shape m) (shape n)
  map_good {m n} {a : MF R m n} : C.Good a → D.Good (map a)
  map_small {m n} {a : MF R m n} : C.Small a → D.Small (map a)
  map_sub {m n} {a b : MF R m n} : C.Good a → C.Good b → D.Rel (map (a-b)) (map a - map b)
  map_mul {m k n} {a : MF R m k} {b : MF R k n} : C.Good a → C.Good b →
    D.Rel (map (a*b)) (map a * map b)

namespace Transform

variable (T : Transform C D) {m n : I → Shape}

theorem size (hm : C.Size m) : D.Size (T.shape m) := (T.map_good (C.good_one hm)).rows

theorem map_rel {a b : MF R m n} (ha : C.Good a) (hb : C.Good b) (h : C.Rel a b) :
    D.Rel (T.map a) (T.map b) := by
  have h0 : D.Rel (T.map (a-b)) 0 := by simpa [Control.Rel] using T.map_small h
  simpa [Control.Rel] using (T.map_sub ha hb).symm.trans h0

theorem map_add {a b : MF R m n} (ha : C.Good a) (hb : C.Good b) :
    D.Rel (T.map (a+b)) (T.map a + T.map b) := by
  have h := T.map_sub (ha.add hb) hb
  rw [add_sub_cancel_right] at h
  simpa using (h.symm.add (.refl (T.map_good hb)))

@[instance_reducible] def obj (X : Proj C) : Proj D where
  n := T.shape X.n
  e := T.map X.e
  good := T.map_good X.good
  idem := (T.map_mul X.good X.good).symm.trans
    (T.map_rel (X.good.mul X.good) X.good X.idem')

open Proj
variable {X Y : Proj C}

def mapRep (a : Rep X Y) : Rep (T.obj X) (T.obj Y) where
  mat := T.map a.mat
  good := T.map_good a.good
  right := (T.map_mul a.good X.good).symm.trans
    (T.map_rel (a.good.mul X.good) a.good a.right)
  left := (T.map_mul Y.good a.good).symm.trans
    (T.map_rel (Y.good.mul a.good) a.good a.left)

def mapHom : (X ⟶ Y) → (T.obj X ⟶ T.obj Y) :=
  Hom.lift (fun a => (T.mapRep a).arrow)
    (fun a b h => (Rep.arrow_eq_iff ..).mpr (T.map_rel a.good b.good h))

theorem mapHom_arrow (a : Rep X Y) : T.mapHom a.arrow = (T.mapRep a).arrow :=
  Hom.lift_arrow ..

@[instance_reducible] def functor : Proj C ⥤ Proj D where
  obj := T.obj
  map := T.mapHom
  map_id X := T.mapHom_arrow (.id X)
  map_comp f g := by
    induction f using Hom.induction
    induction g using Hom.induction
    rename_i a b
    simp only [Rep.arrow_comp_arrow, mapHom_arrow]
    exact (Rep.arrow_eq_iff ..).mpr (T.map_mul b.good a.good)

instance : T.functor.Additive where
  map_add := by
    intros X Y f g
    change T.mapHom _ = T.mapHom f + T.mapHom g
    induction f using Hom.induction
    induction g using Hom.induction
    rename_i a b
    simp only [Rep.arrow_add_arrow, mapHom_arrow]
    exact (Rep.arrow_eq_iff ..).mpr (T.map_add a.good b.good)

@[simp] theorem map_arrow (a : Rep X Y) : T.functor.map a.arrow = (T.mapRep a).arrow :=
  T.mapHom_arrow a

theorem rel_mat_map (f : X ⟶ Y) :
    D.Rel (T.functor.map f).mat (T.map f.mat) := by
  have e := (T.mapRep f.rep).rel_mat_arrow
  rw [← T.map_arrow, Hom.arrow_rep] at e
  exact e

@[simp] theorem mat_map [D.Exact] (f : X ⟶ Y) :
    (T.functor.map f).mat = T.map f.mat :=
  (T.rel_mat_map f).eq

end Transform

/-- Pull a matrix family back along an index map. -/
def MF.pull {m n} (f : J → I) (a : MF R m n) :
    MF (fun j => R (f j)) (fun j => m (f j)) (fun j => n (f j)) :=
  fun j => a (f j)

omit [∀ i, Ring (R i)] in
@[simp] theorem MF.pull_apply {m n} (f : J → I) (a : MF R m n) (j : J) :
    a.pull f j = a (f j) := rfl

/-- A reindexing that respects controls. -/
structure Reindex (C : Control R) (f : J → I)
    (E : Control (fun j => R (f j))) : Prop where
  good {m n} {a : MF R m n} : C.Good a → E.Good (a.pull f)
  small {m n} {a : MF R m n} : C.Small a → E.Small (a.pull f)

namespace Reindex
variable {f : J → I} {E : Control (fun j => R (f j))} (r : Reindex C f E)

@[instance_reducible] def transform : Transform C E where
  shape m j := m (f j)
  map := MF.pull f
  map_good := r.good
  map_small := r.small
  map_sub ha hb := .refl (r.good (ha.sub hb))
  map_mul ha hb := .refl (r.good (ha.mul hb))

include r in theorem size {m} (hm : C.Size m) : E.Size (fun j => m (f j)) := r.transform.size hm

@[instance_reducible] def functor : Proj C ⥤ Proj E := r.transform.functor
instance : r.functor.Additive := inferInstanceAs r.transform.functor.Additive

theorem obj_n (X : Proj C) :
    (r.functor.obj X).n = fun j => X.n (f j) := rfl

theorem obj_e (X : Proj C) :
    (r.functor.obj X).e = X.e.pull f := rfl

open Proj
variable {X Y : Proj C}

def mapRep (a : Rep X Y) : Rep (r.functor.obj X) (r.functor.obj Y) :=
  r.transform.mapRep a

theorem mapRep_mat (a : Rep X Y) : (r.mapRep a).mat = a.mat.pull f := rfl

@[simp] theorem map_arrow (a : Rep X Y) : r.functor.map a.arrow = (r.mapRep a).arrow :=
  r.transform.map_arrow a

theorem rel_mat_map (g : X ⟶ Y) : E.Rel (r.functor.map g).mat (g.mat.pull f) :=
  r.transform.rel_mat_map g

theorem mat_map [E.Exact] (g : X ⟶ Y) : (r.functor.map g).mat = g.mat.pull f :=
  (r.rel_mat_map g).eq

theorem id (C : Control R) : Reindex C (fun i => i) C := ⟨fun h => h, fun h => h⟩

variable {K : Type*} {g : K → J}
  {F : Control (fun k => R (f (g k)))} (s : Reindex E g F)

include r s in
theorem trans : Reindex C (fun k => f (g k)) F :=
  ⟨fun h => s.good (r.good h), fun h => s.small (r.small h)⟩

theorem map_map (a : X ⟶ Y) :
    s.functor.map (r.functor.map a) = (r.trans s).functor.map a := by
  induction a using Hom.induction
  rw [map_arrow, map_arrow, map_arrow]
  rfl

theorem id_map (a : X ⟶ Y) : (id C).functor.map a = a := by
  induction a using Hom.induction
  rw [map_arrow]
  rfl

theorem functor_comp : r.functor ⋙ s.functor = (r.trans s).functor :=
  CategoryTheory.Functor.ext (fun _ => rfl) (by
    intro X Y a
    change s.functor.map (r.functor.map a) = 𝟙 _ ≫ (r.trans s).functor.map a ≫ 𝟙 _
    rw [Category.comp_id, Category.id_comp]
    exact r.map_map s _)

theorem functor_id : (id C).functor = 𝟭 _ :=
  CategoryTheory.Functor.ext (fun _ => rfl) (by
    intro X Y a
    change (id C).functor.map a = 𝟙 _ ≫ a ≫ 𝟙 _
    rw [Category.comp_id, Category.id_comp]
    exact id_map _)

end Reindex
end BSD.Log

end OAI.NumberTheory.BirchSwinnertonDyer
