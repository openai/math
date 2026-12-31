module

public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Full domain

Ordinary category structure on objects in a predicate, with hom sets
definitionally as in the base category (no wrappers). Used for instance
in P4 with twisted complexes on the full linear category of tester packets
in a high domain.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

open CategoryTheory

universe v w u t

/-- Full domain. -/
structure FullDom {C : Type u} (p : C → Prop) where
  val : C
  ok : p val

namespace FullDom

variable {C : Type u} [Category.{v} C] {p q : C → Prop}

instance : Category.{v} (FullDom p) where
  Hom X Y := X.val ⟶ Y.val
  id X := 𝟙 X.val
  comp f g := f ≫ g
  id_comp := Category.id_comp
  comp_id := Category.comp_id
  assoc := Category.assoc

instance [Preadditive C] : Preadditive (FullDom p) where
  homGroup X Y := inferInstanceAs (AddCommGroup (X.val ⟶ Y.val))
  add_comp X Y Z := Preadditive.add_comp X.val Y.val Z.val
  comp_add X Y Z := Preadditive.comp_add X.val Y.val Z.val

instance (R : Type*) [Semiring R] [Preadditive C] [Linear R C] : Linear R (FullDom p) where
  homModule X Y := inferInstanceAs (Module R (X.val ⟶ Y.val))
  smul_comp X Y Z := Linear.smul_comp X.val Y.val Z.val
  comp_smul X Y Z := Linear.comp_smul X.val Y.val Z.val

/-- Inclusion. -/
@[instance_reducible]
def inc (p : C → Prop) : FullDom p ⥤ C where
  obj := val
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (inc p).Full := ⟨fun f => ⟨f, rfl⟩⟩
instance : (inc p).Faithful := ⟨fun h => h⟩
instance [Preadditive C] : (inc p).Additive := ⟨fun {_ _ _ _} => rfl⟩

variable {D : Type t} [Category.{w} D] (F : D ⥤ C) (h : ∀ X, p (F.obj X))

/-- Lift to full domain. -/
@[instance_reducible]
def lift (h : ∀ X, p (F.obj X)) : D ⥤ FullDom p where
  obj X := ⟨F.obj X, h X⟩
  map := F.map
  map_id := F.map_id
  map_comp := F.map_comp

instance [Preadditive C] [Preadditive D] [F.Additive] : (lift F h).Additive :=
  ⟨fun {_ _ _ _} => F.map_add⟩

theorem lift_inc : lift F h ⋙ inc p = F := rfl

/-- From smaller to larger full domain. -/
@[instance_reducible]
def widen (h : ∀ X, p X → q X) : FullDom p ⥤ FullDom q :=
  lift (inc p) fun X => h X.val X.ok

instance [Preadditive C] (h : ∀ X, p X → q X) : (widen h).Additive :=
  ⟨fun {_ _ _ _} => rfl⟩

theorem widen_inc (h : ∀ X, p X → q X) : widen h ⋙ inc q = inc p := rfl

end FullDom

end OAI.NumberTheory.Langlands.DG
