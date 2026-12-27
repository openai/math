module

public import Mathlib.Algebra.Group.Subgroup.Defs

public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# A tagged monoidal category constructor

Useful for building rigs.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory MonoidalCategory

namespace BSD.H2

universe u v


structure Tags (C : Type*) [Category C] [Preadditive C] [MonoidalCategory C]
    [SymmetricCategory C] where
  fiber : C → Type u
  mul {a b} : fiber a → fiber b → fiber (a ⊗ b)
  unit : fiber (𝟙_ C)
  ok {a b} : fiber a → fiber b → (a ⟶ b) → Prop
  id {a} (x : fiber a) : ok x x (𝟙 _)
  comp {a b c} {x : fiber a} {y : fiber b} {z : fiber c} {f g} :
    ok x y f → ok y z g → ok x z (f ≫ g)
  zero {a b} (x : fiber a) (y : fiber b) : ok x y 0
  add {a b} {x : fiber a} {y : fiber b} {f g} : ok x y f → ok x y g → ok x y (f + g)
  neg {a b} {x : fiber a} {y : fiber b} {f} : ok x y f → ok x y (-f)
  tensor {a b c d} {x : fiber a} {x' : fiber b} {y : fiber c} {y' : fiber d} {f g} :
    ok x x' f → ok y y' g → ok (mul x y) (mul x' y') (f ⊗ₘ g)
  assoc {a b c} (x : fiber a) (y : fiber b) (z : fiber c) :
    ok (mul (mul x y) z) (mul x (mul y z)) (α_ _ _ _).hom ∧
    ok (mul x (mul y z)) (mul (mul x y) z) (α_ _ _ _).inv
  left {a} (x : fiber a) :
    ok (mul unit x) x (λ_ _).hom ∧ ok x (mul unit x) (λ_ _).inv
  right {a} (x : fiber a) :
    ok (mul x unit) x (ρ_ _).hom ∧ ok x (mul x unit) (ρ_ _).inv
  braid {a b} (x : fiber a) (y : fiber b) : ok (mul x y) (mul y x) (β_ _ _).hom

variable {C : Type*} [Category C] [Preadditive C] [MonoidalCategory C]
  [SymmetricCategory C]

structure Tagged (T : Tags C) where
  obj : C
  tag : T.fiber obj

namespace Tagged

variable {T : Tags C}

instance : Category (Tagged T) where
  Hom X Y := { f // T.ok X.tag Y.tag f }
  id _ := ⟨𝟙 _, T.id _⟩
  comp f g := ⟨f.1 ≫ g.1, T.comp f.2 g.2⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc ..)

def homSubgroup (X Y : Tagged T) : AddSubgroup (X.obj ⟶ Y.obj) where
  carrier := { f | T.ok X.tag Y.tag f }
  zero_mem' := T.zero ..
  add_mem' := T.add
  neg_mem' := T.neg

instance : Preadditive (Tagged T) where
  homGroup X Y := inferInstanceAs (AddCommGroup (homSubgroup X Y))
  add_comp := fun _ _ _ _ _ _ => Subtype.ext (Preadditive.add_comp ..)
  comp_add := fun _ _ _ _ _ _ => Subtype.ext (Preadditive.comp_add ..)

def mkIso {X Y : Tagged T} (e : X.obj ≅ Y.obj)
    (h : T.ok X.tag Y.tag e.hom ∧ T.ok Y.tag X.tag e.inv) : X ≅ Y where
  hom := ⟨e.hom, h.1⟩
  inv := ⟨e.inv, h.2⟩
  hom_inv_id := Subtype.ext e.hom_inv_id
  inv_hom_id := Subtype.ext e.inv_hom_id

instance : MonoidalCategory (Tagged T) where
  tensorObj X Y := ⟨_, T.mul X.tag Y.tag⟩
  tensorUnit := ⟨_, T.unit⟩
  tensorHom f g := ⟨_, T.tensor f.2 g.2⟩
  whiskerLeft X _ _ f := ⟨X.obj ◁ f.1, by rw [← id_tensorHom]; exact T.tensor (T.id _) f.2⟩
  whiskerRight f Y := ⟨f.1 ▷ Y.obj, by rw [← tensorHom_id]; exact T.tensor f.2 (T.id _)⟩
  associator _ _ _ := mkIso (α_ _ _ _) (T.assoc ..)
  leftUnitor _ := mkIso (λ_ _) (T.left ..)
  rightUnitor _ := mkIso (ρ_ _) (T.right ..)
  tensorHom_def := by intros; exact Subtype.ext (tensorHom_def ..)
  id_tensorHom_id := by intros; exact Subtype.ext (id_tensorHom_id ..)
  tensorHom_comp_tensorHom := by intros; exact Subtype.ext (tensorHom_comp_tensorHom ..)
  whiskerLeft_id := by intros; exact Subtype.ext (whiskerLeft_id ..)
  id_whiskerRight := by intros; exact Subtype.ext (id_whiskerRight ..)
  associator_naturality := by intros; exact Subtype.ext (associator_naturality ..)
  leftUnitor_naturality := by intros; exact Subtype.ext (leftUnitor_naturality ..)
  rightUnitor_naturality := by intros; exact Subtype.ext (rightUnitor_naturality ..)
  pentagon := by intros; exact Subtype.ext (pentagon ..)
  triangle := by intros; exact Subtype.ext (triangle ..)

open BraidedCategory SymmetricCategory in
instance : SymmetricCategory (Tagged T) where
  braiding _ _ := mkIso (β_ _ _) ⟨T.braid .., by
    rw [← braiding_swap_eq_inv_braiding]; exact T.braid ..⟩
  braiding_naturality_right := by intros; exact Subtype.ext (braiding_naturality_right ..)
  braiding_naturality_left := by intros; exact Subtype.ext (braiding_naturality_left ..)
  hexagon_forward := by intros; exact Subtype.ext (hexagon_forward ..)
  hexagon_reverse := by intros; exact Subtype.ext (hexagon_reverse ..)
  symmetry := by intros; exact Subtype.ext (symmetry ..)

open MonoidalPreadditive in
instance [MonoidalPreadditive C] : MonoidalPreadditive (Tagged T) where
  whiskerLeft_zero := by intros; exact Subtype.ext (whiskerLeft_zero ..)
  whiskerLeft_add := by intros; exact Subtype.ext (whiskerLeft_add ..)
  zero_whiskerRight := by intros; exact Subtype.ext (zero_whiskerRight ..)
  add_whiskerRight := by intros; exact Subtype.ext (add_whiskerRight ..)

variable (T)

def forget : Tagged T ⥤ C where
  obj X := X.obj
  map f := f.1

instance : (forget T).Faithful where map_injective h := Subtype.ext h

instance : (forget T).Additive where

set_option backward.isDefEq.respectTransparency false in
instance : (forget T).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := .refl _
      μIso := fun _ _ => .refl _ }

open Functor.Monoidal in
@[simp] theorem forget_μ (X Y : Tagged T) : μIso (forget T) X Y = Iso.refl _ := rfl

open Functor.Monoidal in
@[simp] theorem forget_ε : εIso (forget T) = Iso.refl _ := rfl

set_option backward.isDefEq.respectTransparency false in
instance : (forget T).Braided where
  braided X Y := by
    change 𝟙 _ ≫ (β_ X.obj Y.obj).hom = (β_ X.obj Y.obj).hom ≫ 𝟙 _
    simp

/-! ## Lifting a functor -/

variable {D : Type*} [Category D] (F : D ⥤ C)

structure Lift where
  tag (X : D) : T.fiber (F.obj X)
  map_ok {X Y} (f : X ⟶ Y) : T.ok (tag X) (tag Y) (F.map f)

namespace Lift

variable {T F} (L : Lift T F)

def lift : D ⥤ Tagged T where
  obj X := ⟨_, L.tag X⟩
  map f := ⟨_, L.map_ok f⟩
  map_id _ := Subtype.ext (F.map_id _)
  map_comp _ _ := Subtype.ext (F.map_comp ..)

instance [Preadditive D] [F.Additive] : L.lift.Additive where
  map_add := by intros; exact Subtype.ext (F.map_add ..)

variable [MonoidalCategory D]

section
variable [F.Monoidal]

open Functor.Monoidal

class Strong : Prop where
  μ (X Y : D) : T.ok (T.mul (L.tag X) (L.tag Y)) (L.tag (X ⊗ Y)) (μIso F X Y).hom ∧
    T.ok (L.tag (X ⊗ Y)) (T.mul (L.tag X) (L.tag Y)) (μIso F X Y).inv
  ε : T.ok T.unit (L.tag (𝟙_ D)) (εIso F).hom ∧
    T.ok (L.tag (𝟙_ D)) T.unit (εIso F).inv

open Functor.LaxMonoidal

instance [L.Strong] : L.lift.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := mkIso (εIso F) (Strong.ε (L := L))
      μIso := fun X Y => mkIso (μIso F X Y) (Strong.μ (L := L) X Y)
      μIso_hom_natural_left := by intros; exact Subtype.ext (μ_natural_left F ..)
      μIso_hom_natural_right := by intros; exact Subtype.ext (μ_natural_right F ..)
      associativity := by intros; exact Subtype.ext (associativity F ..)
      left_unitality := by intros; exact Subtype.ext (left_unitality F ..)
      right_unitality := by intros; exact Subtype.ext (right_unitality F ..) }

end

instance [BraidedCategory D] [F.Braided] [L.Strong] : L.lift.Braided where
  braided _ _ := Subtype.ext (Functor.LaxBraided.braided (F := F) ..)

end Lift
end Tagged
end BSD.H2

end OAI.NumberTheory.BirchSwinnertonDyer
