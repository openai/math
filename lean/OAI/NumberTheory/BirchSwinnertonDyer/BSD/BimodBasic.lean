module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe w v u

namespace BSD

/-- Edge arrows, forming a bimodule (additive profunctor). -/
structure Bimod (C : Type u) [Category.{v} C] [Preadditive C] where
  Hom : C → C → Type w
  [addCommGroup : ∀ X Y, AddCommGroup (Hom X Y)]
  pre : ∀ {X Y Z}, (X ⟶ Y) → Hom Y Z → Hom X Z
  post : ∀ {X Y Z}, Hom X Y → (Y ⟶ Z) → Hom X Z
  id_pre : ∀ {X Y} (a : Hom X Y), pre (𝟙 _) a = a
  post_id : ∀ {X Y} (a : Hom X Y), post a (𝟙 _) = a
  comp_pre : ∀ {W X Y Z} (f : W ⟶ X) (g : X ⟶ Y) (a : Hom Y Z),
    pre (f ≫ g) a = pre f (pre g a)
  pre_post : ∀ {W X Y Z} (f : W ⟶ X) (a : Hom X Y) (g : Y ⟶ Z),
    post (pre f a) g = pre f (post a g)
  post_post : ∀ {W X Y Z} (a : Hom W X) (f : X ⟶ Y) (g : Y ⟶ Z),
    post (post a f) g = post a (f ≫ g)
  add_pre : ∀ {X Y Z} (f g : X ⟶ Y) (a : Hom Y Z), pre (f + g) a = pre f a + pre g a
  add_post : ∀ {X Y Z} (a b : Hom X Y) (f : Y ⟶ Z), post (a + b) f = post a f + post b f
  pre_add : ∀ {X Y Z} (f : X ⟶ Y) (a b : Hom Y Z), pre f (a + b) = pre f a + pre f b
  post_add : ∀ {X Y Z} (a : Hom X Y) (f g : Y ⟶ Z), post a (f + g) = post a f + post a g

namespace Bimod

attribute [instance] addCommGroup
attribute [simp] id_pre post_id comp_pre pre_post post_post add_pre add_post pre_add post_add

variable {C : Type u} [Category.{v} C] [Preadditive C] (B : Bimod.{w} C)
variable {X Y Z W : C}

def preLeft (f : X ⟶ Y) (Z : C) : B.Hom Y Z →+ B.Hom X Z :=
  AddMonoidHom.mk' (B.pre f) (B.pre_add _)

def preRight (X : C) (a : B.Hom Y Z) : (X ⟶ Y) →+ B.Hom X Z :=
  AddMonoidHom.mk' (fun f => B.pre f a) (fun _ _ => B.add_pre ..)

def postLeft (a : B.Hom X Y) (Z : C) : (Y ⟶ Z) →+ B.Hom X Z :=
  AddMonoidHom.mk' (B.post a) (B.post_add _)

def postRight (X : C) (f : Y ⟶ Z) : B.Hom X Y →+ B.Hom X Z :=
  AddMonoidHom.mk' (fun a => B.post a f) (fun _ _ => B.add_post ..)

@[simp] theorem pre_zero (f : X ⟶ Y) :
    B.pre f (0 : B.Hom Y Z) = 0 :=
  map_zero (B.preLeft f Z)

@[simp] theorem pre_neg (f : X ⟶ Y) (g : B.Hom Y Z) :
    B.pre f (-g) = -(B.pre f g) :=
  map_neg (B.preLeft f Z) _

@[simp] theorem pre_sub (f : X ⟶ Y) (g h : B.Hom Y Z) :
    B.pre f (g - h) = B.pre f g - B.pre f h :=
  map_sub (B.preLeft f Z) _ _

@[simp] theorem pre_sum (f : X ⟶ Y) {ι : Type*} (g : ι → (B.Hom Y Z)) (s : Finset ι) :
    B.pre f (∑ i ∈ s, g i) = ∑ i ∈ s, B.pre f (g i) :=
  map_sum (B.preLeft f Z) _ _

@[simp] theorem zero_pre (f : B.Hom Y Z) :
    B.pre (0 : X ⟶ Y) f = 0 :=
  map_zero (B.preRight X f)

@[simp] theorem neg_pre (f : B.Hom Y Z) (g : X ⟶ Y) :
    B.pre (-g) f = -(B.pre g f) :=
  map_neg (B.preRight X f) _

@[simp] theorem sub_pre (f : B.Hom Y Z) (g h : X ⟶ Y) :
    B.pre (g - h) f = B.pre g f - B.pre h f :=
  map_sub (B.preRight X f) _ _

@[simp] theorem sum_pre (f : B.Hom Y Z) {ι : Type*} (g : ι → (X ⟶ Y)) (s : Finset ι) :
    B.pre (∑ i ∈ s, g i) f = ∑ i ∈ s, B.pre (g i) f :=
  map_sum (B.preRight X f) _ _

@[simp] theorem post_zero (f : B.Hom X Y) :
    B.post f (0 : Y ⟶ Z) = 0 :=
  map_zero (B.postLeft f Z)

@[simp] theorem post_neg (f : B.Hom X Y) (g : Y ⟶ Z) :
    B.post f (-g) = -(B.post f g) :=
  map_neg (B.postLeft f Z) _

@[simp] theorem post_sub (f : B.Hom X Y) (g h : Y ⟶ Z) :
    B.post f (g - h) = B.post f g - B.post f h :=
  map_sub (B.postLeft f Z) _ _

@[simp] theorem post_sum (f : B.Hom X Y) {ι : Type*} (g : ι → (Y ⟶ Z)) (s : Finset ι) :
    B.post f (∑ i ∈ s, g i) = ∑ i ∈ s, B.post f (g i) :=
  map_sum (B.postLeft f Z) _ _

@[simp] theorem zero_post (f : Y ⟶ Z) :
    B.post (0 : B.Hom X Y) f = 0 :=
  map_zero (B.postRight X f)

@[simp] theorem neg_post (f : Y ⟶ Z) (g : B.Hom X Y) :
    B.post (-g) f = -(B.post g f) :=
  map_neg (B.postRight X f) _

@[simp] theorem sub_post (f : Y ⟶ Z) (g h : B.Hom X Y) :
    B.post (g - h) f = B.post g f - B.post h f :=
  map_sub (B.postRight X f) _ _

@[simp] theorem sum_post (f : Y ⟶ Z) {ι : Type*} (g : ι → (B.Hom X Y)) (s : Finset ι) :
    B.post (∑ i ∈ s, g i) f = ∑ i ∈ s, B.post (g i) f :=
  map_sum (B.postRight X f) _ _

/-- Commuting square with the verticals edge arrows. -/
def Square (a : B.Hom W Y) (b : B.Hom X Z) (f : W ⟶ X) (g : Y ⟶ Z) : Prop :=
  B.post a g = B.pre f b

/-- Intertwining two actions. -/
abbrev Equivar (f : X ⟶ Y) (a : B.Hom X X) (b : B.Hom Y Y) : Prop :=
  B.Square a b f f

namespace Square

@[simp] theorem id (a : B.Hom X Y) : B.Square a a (𝟙 _) (𝟙 _) := by
  simp [Square]

@[simp] theorem zero (a : B.Hom W Y) (b : B.Hom X Z) : B.Square a b 0 0 := by
  simp [Square]

variable {B} {a : B.Hom W Y} {b : B.Hom X Z} {f f' : W ⟶ X} {g g' : Y ⟶ Z}

theorem post (h : B.Square a b f g) {Z' : C} (i : Z ⟶ Z') :
    B.post a (g ≫ i) = B.pre f (B.post b i) := by
  unfold Square at h
  rw [← post_post, h, pre_post]

theorem comp {X' Z' : C} {c : B.Hom X' Z'} {i : X ⟶ X'} {j : Z ⟶ Z'}
    (h : B.Square a b f g) (k : B.Square b c i j) :
    B.Square a c (f ≫ i) (g ≫ j) := by
  rw [Square, h.post, k, comp_pre]

theorem add (h : B.Square a b f g) (k : B.Square a b f' g') :
    B.Square a b (f + f') (g + g') := by
  rw [Square, post_add, add_pre, h, k]

theorem neg (h : B.Square a b f g) : B.Square a b (-f) (-g) := by
  rw [Square, post_neg, neg_pre, h]

end Square

/-- Mobile objects. -/
structure Mobile where
  obj : C
  act : B.Hom obj obj

namespace Mobile

/-- Group of intertwining arrows. -/
def arrows (X Y : B.Mobile) : AddSubgroup (X.obj ⟶ Y.obj) where
  carrier := { f | B.Equivar f X.act Y.act }
  add_mem' := Square.add
  zero_mem' := Square.zero ..
  neg_mem' := Square.neg

variable (P Q R : B.Mobile)

instance : Category B.Mobile where
  Hom X Y := arrows B X Y
  id _ := ⟨𝟙 _, Square.id ..⟩
  comp f g := ⟨f.1 ≫ g.1, Square.comp f.2 g.2⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc ..)

instance : Preadditive B.Mobile where
  homGroup X Y := inferInstanceAs (AddCommGroup (arrows B X Y))
  add_comp _ _ _ _ _ _ := Subtype.ext (Preadditive.add_comp ..)
  comp_add _ _ _ _ _ _ := Subtype.ext (Preadditive.comp_add ..)

end Mobile

@[instance_reducible] def forget : B.Mobile ⥤ C where
  obj := Mobile.obj
  map f := f.1

instance : B.forget.Additive where
  map_add := by intros; rfl

instance : B.forget.Faithful where
  map_injective := fun h => Subtype.ext h

theorem forget_obj (Q : B.Mobile) : B.forget.obj Q = Q.obj := rfl

theorem equivar {Q R : B.Mobile} (f : Q ⟶ R) :
    B.Equivar (B.forget.map f) Q.act R.act := f.2

end Bimod
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
