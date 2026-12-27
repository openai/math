module
public import Mathlib.CategoryTheory.Functor.Category

/-!
# View of a quiver; maps of views

A small interface, basically functors out of a free category. We keep raw
data for the port construction as such a quiver diagram, so changes of
coefficient, category, support etc. all interface through maps of views.
No relations of the raw quiver are built in at this stage; finite exactness
and coherence conditions will live separately.
-/

@[expose] public section
noncomputable section

universe v v' v'' u u' u''

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open CategoryTheory

structure View (Q : Type) [Quiver.{0} Q] (C : Type u) [Category.{v} C] where
  obj : Q → C
  map {i j} : (i ⟶ j) → (obj i ⟶ obj j)

namespace View

variable {P Q : Type} [Quiver.{0} P] [Quiver.{0} Q] {C : Type u} [Category.{v} C]
  {D : Type u'} [Category.{v'} D] {E : Type u''} [Category.{v''} E]

structure Hom (X Y : View Q C) where
  app (i) : X.obj i ⟶ Y.obj i
  naturality {i j} (f : i ⟶ j) : X.map f ≫ app j = app i ≫ Y.map f

attribute [reassoc] Hom.naturality

variable {X Y Z : View Q C}

theorem ext' {a b : Hom X Y} (h : ∀ i, a.app i = b.app i) : a = b := by
  cases a; cases b; congr; exact funext h

instance : Category.{v} (View Q C) where
  Hom := Hom
  id X := ⟨fun i ↦ 𝟙 (X.obj i), by simp⟩
  comp a b := ⟨fun i ↦ a.app i ≫ b.app i, by
    intro i j f; rw [a.naturality_assoc, b.naturality, Category.assoc]⟩
  id_comp a := ext' (fun _ ↦ Category.id_comp _)
  comp_id a := ext' (fun _ ↦ Category.comp_id _)
  assoc a b c := ext' (fun _ ↦ Category.assoc ..)

@[ext] theorem hom_ext {a b : X ⟶ Y} (h : ∀ i, a.app i = b.app i) : a = b := ext' h

@[simp] theorem id_app (X : View Q C) (i) : (𝟙 X : X ⟶ X).app i = 𝟙 _ := rfl
@[simp] theorem comp_app (a : X ⟶ Y) (b : Y ⟶ Z) (i) :
    (a ≫ b).app i = a.app i ≫ b.app i := rfl

theorem congr_app {a b : X ⟶ Y} (h : a = b) (i) : a.app i = b.app i := by rw [h]

def eval (i : Q) : View Q C ⥤ C where
  obj X := X.obj i
  map a := a.app i

instance (a : X ⟶ Y) [IsIso a] (i) : IsIso (a.app i) :=
  inferInstanceAs (IsIso ((eval i).map a))

theorem isIso (a : X ⟶ Y) (h : ∀ i, IsIso (a.app i)) : IsIso a := by
  let b : Y ⟶ X := ⟨fun i ↦ inv (a.app i), by
    intro i j f
    rw [← cancel_epi (a.app i), ← a.naturality_assoc, IsIso.hom_inv_id_assoc]
    simp⟩
  exact ⟨b, hom_ext fun _ ↦ IsIso.hom_inv_id _, hom_ext fun _ ↦ IsIso.inv_hom_id _⟩

/-- Postcompose a view. -/
abbrev post (X : View Q C) (F : C ⥤ D) : View Q D where
  obj i := F.obj (X.obj i)
  map f := F.map (X.map f)

@[simp] theorem post_obj (X : View Q C) (F : C ⥤ D) (i) :
    (X.post F).obj i = F.obj (X.obj i) := rfl
@[simp] theorem post_map (X : View Q C) (F : C ⥤ D) {i j} (f : i ⟶ j) :
    (X.post F).map f = F.map (X.map f) := rfl

def Hom.post (a : X ⟶ Y) (F : C ⥤ D) : X.post F ⟶ Y.post F where
  app i := F.map (a.app i)
  naturality := by
    intro i j f
    simpa using F.congr_map (a.naturality f)

@[simp] theorem Hom.post_app (a : X ⟶ Y) (F : C ⥤ D) (i) :
    (a.post F).app i = F.map (a.app i) := rfl

theorem Hom.post_id (X : View Q C) (F : C ⥤ D) :
    Hom.post (𝟙 X) F = 𝟙 _ := by ext; simp

theorem Hom.post_comp (a : X ⟶ Y) (b : Y ⟶ Z) (F : C ⥤ D) :
    (a ≫ b).post F = a.post F ≫ b.post F := by ext; simp

def postFunctor (F : C ⥤ D) : View Q C ⥤ View Q D where
  obj X := X.post F
  map a := a.post F
  map_id _ := Hom.post_id _ _
  map_comp _ _ := Hom.post_comp _ _ _

def whisker (X : View Q C) {F G : C ⥤ D} (α : F ⟶ G) : X.post F ⟶ X.post G where
  app i := α.app (X.obj i)
  naturality f := α.naturality (X.map f)

@[simp] theorem whisker_app (X : View Q C) {F G : C ⥤ D} (α : F ⟶ G) (i) :
    (X.whisker α).app i = α.app (X.obj i) := rfl

abbrev pre (X : View Q C) (i : P ⥤q Q) : View P C where
  obj a := X.obj (i.obj a)
  map f := X.map (i.map f)

def Hom.pre (a : X ⟶ Y) (i : P ⥤q Q) : X.pre i ⟶ Y.pre i where
  app j := a.app (i.obj j)
  naturality f := a.naturality (i.map f)

@[simp] theorem pre_obj (X : View Q C) (i : P ⥤q Q) (j) :
    (X.pre i).obj j = X.obj (i.obj j) := rfl
@[simp] theorem pre_map (X : View Q C) (i : P ⥤q Q) {j k} (f : j ⟶ k) :
    (X.pre i).map f = X.map (i.map f) := rfl
@[simp] theorem Hom.pre_app (a : X ⟶ Y) (i : P ⥤q Q) (j) :
    (a.pre i).app j = a.app (i.obj j) := rfl

abbrev preFunctor (i : P ⥤q Q) : View Q C ⥤ View P C where
  obj X := X.pre i
  map a := a.pre i
  map_id _ := rfl
  map_comp _ _ := rfl

end View
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
