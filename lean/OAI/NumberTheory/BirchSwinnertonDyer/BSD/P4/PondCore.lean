module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SliceCore

/-!
# Ponds: star systems with branch removals

The `Slice` language, extended by removal operations labeled in M.
Any label can be used wherever the window covers the indicated branch.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P3.Stars

variable {ι M : Type} [DecidableEq ι]
variable {p : Aster ι Unit → Prop}

namespace Slice.Test

/-- The window at j covers attachment at r using w. When the
attachment point is a leaf, x is its time offset relative to
the star center and y is the offset of j relative to r. -/
structure Cover (a b : Test p) (j r : ι) (w : Window) : Prop extends a.Graft b j where
  attach : r ∈ a.face
  atCenter : r = a.center → w ≤ b.wind j
  atLeaf : r ≠ a.center → ∀ x y, 0 < a.wind r x → 0 < w y →
    Real.exp (-y) * a.wind r x + w y ≤ b.wind j (x+y)

namespace Cover

variable {a b : Test p} {j r : ι} {w : Window}

lemma ne (h : a.Cover b j r w) : r ≠ j :=
  ne_of_mem_of_not_mem h.attach h.fresh

lemma leaf (h : a.Cover b j r w) : b.Leaf j :=
  ⟨by change j ∈ b.face; rw [h.face]; exact Finset.mem_insert_self ..,
   by change j ≠ b.center; rw [h.center]; exact Ne.symm (ne_of_mem_of_not_mem a.mem h.fresh)⟩

lemma center_of (g : a.Graft b j) (le : w ≤ b.wind j) :
    a.Cover b j a.center w :=
  ⟨g,a.mem,fun _ => le,fun h => (h rfl).elim⟩


lemma leaf_of (g : a.Graft b j) (hr : a.Leaf r)
    (cov : ∀ x y, 0 < a.wind r x → 0 < w y →
      Real.exp (-y) * a.wind r x + w y ≤ b.wind j (x+y)) :
    a.Cover b j r w :=
  ⟨g,hr.1, fun e => (hr.2 e).elim,fun _ => cov⟩

lemma mono {v : Window} (h : a.Cover b j r w) (le : v ≤ w) :
    a.Cover b j r v :=
  ⟨h.toGraft, h.attach, fun e => le.trans (h.atCenter e), fun e x y hx hy =>
    (add_le_add le_rfl (le _)).trans (h.atLeaf e x y hx (hy.trans_le (le _)))⟩

end Cover
end Slice.Test

open CategoryTheory Slice

universe v u

/-- A slice with branch removal operations. -/
structure Pond (p : Aster ι Unit → Prop) (W : M → Window)
    (C : Type u) [Category.{v} C] extends Slice p C where
  remove (m : M) {a b : Test p} {j r} : a.Cover b j r (W m) → (obj b ⟶ obj a)

namespace Pond

variable {W : M → Window}

/-- Elementary moves of ponds. -/
inductive Step (p : Aster ι Unit → Prop) (W : M → Window) :
    Test p → Test p → Type
  | arr {a b} : a ≤ b → Step p W a b
  | cut {a} (s : Set (ι → ℝ)) : IsSector a.face s → Step p W a a
  | inv {a b} (s : Set (ι → ℝ)) : a.Clip b s → Step p W b a
  | remove {a b} (m : M) (j r) : a.Cover b j r (W m) → Step p W b a

variable {C : Type u} [Category.{v} C] (X : Pond p W C)

@[simp] def step {a b} : Step p W a b → (X.obj a ⟶ X.obj b)
  | .arr h => X.arr h
  | .cut s _ => X.cut a s
  | .inv _ h => X.inv h
  | .remove m _ _ h => X.remove m h

structure Laws [Preadditive C] : Prop extends X.toSlice.Laws where
  section_remove (m : M) {a b : Test p} {j r} (h : a.Cover b j r (W m)) :
    X.arr h.le ≫ X.remove m h = 𝟙 _
  remove_arr (m : M) {a b a' b' : Test p} {j r}
      (h : a.Cover b j r (W m)) (h' : a'.Cover b' j r (W m))
      (f : a ≤ a') (g : b ≤ b') :
    X.remove m h ≫ X.arr f = X.arr g ≫ X.remove m h'
  remove_cut (m : M) {a b : Test p} {j r} (h : a.Cover b j r (W m))
      {s} (hs : IsSector a.face s) :
    X.remove m h ≫ X.cut a s = X.cut b s ≫ X.remove m h
  remove_comm (m n : M) {a b c d : Test p} {j r k t}
      (h : a.Cover b j r (W m)) (h' : c.Cover d j r (W m))
      (f : a.Cover c k t (W n)) (f' : b.Cover d k t (W n)) :
    X.remove m h' ≫ X.remove n f = X.remove n f' ≫ X.remove m h

attribute [reassoc] Laws.section_remove Laws.remove_arr Laws.remove_cut Laws.remove_comm


@[instance_reducible] def map {D : Type*} [Category* D] (F : C ⥤ D) : Pond p W D where
  toSlice := X.toSlice.map F
  remove m _ _ _ _ h := F.map (X.remove m h)

/-- A map commuting with all the operations; no laws required. -/
@[ext] structure Hom (Y : Pond p W C) where
  app (a : Test p) : X.obj a ⟶ Y.obj a
  naturality {a b} (e : Step p W a b) :
    X.step e ≫ app b = app a ≫ Y.step e

attribute [reassoc] Hom.naturality

instance : Category (Pond p W C) where
  Hom := Hom
  id _ :=
    { app := fun _ => 𝟙 _
      naturality := by intros; simp }
  comp f g :=
    { app := fun a => f.app a ≫ g.app a
      naturality := by intros; rw [f.naturality_assoc, g.naturality, Category.assoc] }
  id_comp f := Hom.ext (funext fun _ => Category.id_comp _)
  comp_id f := Hom.ext (funext fun _ => Category.comp_id _)
  assoc f g h := Hom.ext (funext fun _ => Category.assoc ..)

@[simp] theorem id_app (a : Test p) : Hom.app (𝟙 X) a = 𝟙 _ := rfl

variable {X} {Y Z : Pond p W C}

@[simp] theorem comp_app (f : X ⟶ Y) (g : Y ⟶ Z) (a : Test p) :
    Hom.app (f ≫ g) a = f.app a ≫ g.app a := rfl

@[ext] theorem hom_ext {f g : X ⟶ Y} (h : ∀ a, f.app a = g.app a) : f = g :=
  Hom.ext (funext h)

@[instance_reducible] def Hom.slice (f : X ⟶ Y) : X.toSlice ⟶ Y.toSlice where
  app := f.app
  arr h := f.naturality (.arr h)
  cut hs := f.naturality (.cut _ hs)
  inv h := f.naturality (.inv _ h)

variable {D : Type*} [Category* D]

lemma map_step (X : Pond p W C) (F : C ⥤ D) {a b} (e : Step p W a b) :
    F.map (X.step e) = (X.map F).step e := by cases e <;> rfl

@[instance_reducible] def Hom.map (f : X ⟶ Y) (F : C ⥤ D) : X.map F ⟶ Y.map F where
  app a := F.map (f.app a)
  naturality e := by
    rw [← map_step, ← map_step]
    exact (F.map_comp _ _).symm.trans ((congrArg F.map (f.naturality e)).trans (F.map_comp _ _))

@[reassoc] lemma Hom.remove (f : X ⟶ Y) (m : M) {a b : Test p} {j r}
    (h : a.Cover b j r (W m)) :
    X.remove m h ≫ f.app a = f.app b ≫ Y.remove m h :=
  f.naturality (.remove m _ _ h)

end Pond
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
