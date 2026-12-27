module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.CutMap
public import Mathlib.CategoryTheory.Monoidal.Preadditive
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull

/-!
# Cylinders on a system of array objects
-/

@[expose] public section

noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory BraidedCategory
open SharedCat

variable {R A : Type u}
  [SmallCategory R] [MonoidalCategory R] [SymmetricCategory R]
  [SmallCategory A] [Abelian A]
  {F : R ⥤ A}
  {X Y Z X' Y' Z' : R}

/-- Right spectator actions on cuts of the array objects in `A`. No tensor structure
on `A` is assumed; the labels already form a tensor category. -/
structure Cyl (F : R ⥤ A) where
  left {X : R} (Y : R) : Subobject (F.obj X) → Subobject (F.obj (X ⊗ Y))
  left_bot (X Y : R) : left (X := X) Y ⊥ = ⊥
  left_top (X Y : R) : left (X := X) Y ⊤ = ⊤
  left_inf {X : R} (Y : R) (a b : Subobject (F.obj X)) :
    left Y (a ⊓ b) = left Y a ⊓ left Y b
  left_sup {X : R} (Y : R) (a b : Subobject (F.obj X)) :
    left Y (a ⊔ b) = left Y a ⊔ left Y b
  left_maps {X Y X' Y' : R} {f : X ⟶ X'} (g : Y ⟶ Y') {a b} :
    Subobject.MapsTo (F.map f) a b →
    Subobject.MapsTo (F.map (f ⊗ₘ g)) (left Y a) (left Y' b)
  left_unit {X : R} (a : Subobject (F.obj X)) :
    (left (𝟙_ R) a).push (F.map (ρ_ X).hom) = a
  left_assoc {X : R} (Y Z : R) (a : Subobject (F.obj X)) :
    (left Z (left Y a)).push (F.map (α_ X Y Z).hom) = left (Y ⊗ Z) a

namespace Cyl

variable (c : Cyl F)

attribute [simp] left_bot left_top

omit [SymmetricCategory R] in
lemma left_mono (Y : R) : Monotone (c.left (X := X) Y) := fun _ _ h ↦
  inf_eq_left.mp (by rw [← left_inf, inf_of_le_left h])

omit [SymmetricCategory R] in
/-- Compatibility with pairs of isomorphisms. -/
lemma left_iso (f : X ⟶ X') [IsIso f] (g : Y ⟶ Y') [IsIso g] (a : Subobject (F.obj X)) :
    (c.left Y a).push (F.map (f ⊗ₘ g)) = c.left Y' (a.push (F.map f)) := by
  apply le_antisymm (c.left_maps g (.push _ _)).push_le
  have hinv : Subobject.MapsTo (F.map (inv f)) (a.push (F.map f)) a :=
    Subobject.MapsTo.comp_push.mp (by rw [← F.map_comp, IsIso.hom_inv_id, F.map_id]; exact .id a)
  have le := Subobject.push_mono (f := F.map (f ⊗ₘ g)) (c.left_maps (inv g) hinv).push_le
  rwa [← Subobject.push_comp, ← F.map_comp, tensorHom_comp_tensorHom, IsIso.inv_hom_id,
    IsIso.inv_hom_id, tensorHom_id, id_whiskerRight, F.map_id, Subobject.push_id] at le

omit [SymmetricCategory R] in
lemma left_iso_whiskerLeft (g : Y ⟶ Y') [IsIso g] (a : Subobject (F.obj X)) :
    (c.left Y a).push (F.map (X ◁ g)) = c.left Y' a := by
  simpa using c.left_iso (𝟙 X) g a

omit [SymmetricCategory R] in
lemma left_iso_whiskerRight (f : X ⟶ X') [IsIso f] (Y : R) (a : Subobject (F.obj X)) :
    (c.left Y a).push (F.map (f ▷ Y)) = c.left Y (a.push (F.map f)) := by
  simpa using c.left_iso f (𝟙 Y) a

/-- Cylinder with the spectator to the left. -/
def right (X : R) (b : Subobject (F.obj Y)) : Subobject (F.obj (X ⊗ Y)) :=
  (c.left X b).push (F.map (β_ Y X).hom)

lemma left_braid (Y : R) (a : Subobject (F.obj X)) :
    (c.left Y a).push (F.map (β_ X Y).hom) = c.right Y a := rfl

lemma right_braid (X : R) (b : Subobject (F.obj Y)) :
    (c.right X b).push (F.map (β_ X Y).hom) = c.left X b := by
  rw [right, ← Subobject.push_comp, ← F.map_comp, SymmetricCategory.symmetry, F.map_id,
    Subobject.push_id]

@[simp]
lemma right_bot (X Y : R) : c.right (Y := Y) X ⊥ = ⊥ := by simp [right]

@[simp]
lemma right_top (X Y : R) : c.right (Y := Y) X ⊤ = ⊤ := by
  rw [right, left_top, Subobject.push_top, Subobject.image_eq_top_iff]
  infer_instance

lemma right_inf (X : R) (a b : Subobject (F.obj Y)) :
    c.right X (a ⊓ b) = c.right X a ⊓ c.right X b := by
  simp only [right, left_inf, Subobject.push_inf]

lemma right_sup (X : R) (a b : Subobject (F.obj Y)) :
    c.right X (a ⊔ b) = c.right X a ⊔ c.right X b := by
  simp only [right, left_sup, Subobject.push_sup]

lemma right_mono (X : R) : Monotone (c.right (Y := Y) X) := fun _ _ h ↦
  inf_eq_left.mp (by rw [← right_inf, inf_of_le_left h])

lemma right_maps (f : X ⟶ X') {g : Y ⟶ Y'} {a b} (h : Subobject.MapsTo (F.map g) a b) :
    Subobject.MapsTo (F.map (f ⊗ₘ g)) (c.right X a) (c.right X' b) :=
  (c.left_maps f h).sq_push (by rw [← F.map_comp, ← F.map_comp, braiding_naturality])

lemma right_iso (f : X ⟶ X') [IsIso f] (g : Y ⟶ Y') [IsIso g] (b : Subobject (F.obj Y)) :
    (c.right X b).push (F.map (f ⊗ₘ g)) = c.right X' (b.push (F.map g)) := by
  rw [right, ← Subobject.push_comp, ← F.map_comp, ← braiding_naturality, F.map_comp,
    Subobject.push_comp, left_iso, right]

lemma right_iso_whiskerLeft (X : R) (g : Y ⟶ Y') [IsIso g] (b : Subobject (F.obj Y)) :
    (c.right X b).push (F.map (X ◁ g)) = c.right X (b.push (F.map g)) := by
  simpa using c.right_iso (𝟙 X) g b

lemma right_iso_whiskerRight (f : X ⟶ X') [IsIso f] (b : Subobject (F.obj Y)) :
    (c.right X b).push (F.map (f ▷ Y)) = c.right X' b := by
  simpa using c.right_iso f (𝟙 Y) b

lemma right_unit (a : Subobject (F.obj X)) :
    (c.right (𝟙_ R) a).push (F.map (λ_ X).hom) = a := by
  rw [right, ← Subobject.push_comp, ← F.map_comp, braiding_leftUnitor, left_unit]

omit [SymmetricCategory R] in
lemma left_assoc_inv (Y Z : R) (a : Subobject (F.obj X)) :
    (c.left (Y ⊗ Z) a).push (F.map (α_ X Y Z).inv) = c.left Z (c.left Y a) := by
  rw [← left_assoc, ← Subobject.push_comp, ← F.map_comp, Iso.hom_inv_id, F.map_id,
    Subobject.push_id]

lemma middle_assoc (X Z : R) (b : Subobject (F.obj Y)) :
    (c.left Z (c.right X b)).push (F.map (α_ X Y Z).hom) = c.right X (c.left Z b) := by
  rw [← left_braid c _ (c.left ..), braiding_tensor_left_hom]
  simp only [Functor.map_comp, Subobject.push_comp]
  rw [left_assoc, left_iso_whiskerLeft, left_assoc_inv, left_iso_whiskerRight, left_braid]

lemma right_assoc (X Y : R) (d : Subobject (F.obj Z)) :
    (c.right (X ⊗ Y) d).push (F.map (α_ X Y Z).hom) = c.right X (c.right Y d) := by
  rw [right, braiding_tensor_right_hom]
  simp only [Functor.map_comp, Subobject.push_comp]
  rw [left_assoc_inv, left_iso_whiskerRight, left_braid, middle_assoc, right_iso_whiskerLeft,
    left_braid, ← Subobject.push_comp, ← F.map_comp, Iso.inv_hom_id, F.map_id, Subobject.push_id]

/-- Rectangle (intersection of cylinders). -/
def rect (a : Subobject (F.obj X)) (b : Subobject (F.obj Y)) :
    Subobject (F.obj (X ⊗ Y)) :=
  c.left Y a ⊓ c.right X b

lemma rect_le_left (a : Subobject (F.obj X)) (b : Subobject (F.obj Y)) :
    c.rect a b ≤ c.left Y a := inf_le_left
lemma rect_le_right (a : Subobject (F.obj X)) (b : Subobject (F.obj Y)) :
    c.rect a b ≤ c.right X b := inf_le_right

lemma rect_mono {a a' : Subobject (F.obj X)} {b b' : Subobject (F.obj Y)}
    (ha : a ≤ a') (hb : b ≤ b') : c.rect a b ≤ c.rect a' b' :=
  inf_le_inf (c.left_mono Y ha) (c.right_mono X hb)

@[simp]
lemma rect_bot (a : Subobject (F.obj X)) (Y : R) : c.rect (Y := Y) a ⊥ = ⊥ := by simp [rect]

@[simp]
lemma bot_rect (X : R) (b : Subobject (F.obj Y)) : c.rect (X := X) ⊥ b = ⊥ := by simp [rect]

@[simp]
lemma rect_top (a : Subobject (F.obj X)) (Y : R) : c.rect a ⊤ = c.left Y a := by simp [rect]

@[simp]
lemma top_rect (X : R) (b : Subobject (F.obj Y)) : c.rect ⊤ b = c.right X b := by simp [rect]

lemma rect_inf_rect (a a' : Subobject (F.obj X)) (b b' : Subobject (F.obj Y)) :
    c.rect a b ⊓ c.rect a' b' = c.rect (a ⊓ a') (b ⊓ b') := by
  simp only [rect, left_inf, right_inf]
  ac_rfl

lemma rect_maps {f : X ⟶ X'} {g : Y ⟶ Y'} {a a' b b'}
    (hf : Subobject.MapsTo (F.map f) a a') (hg : Subobject.MapsTo (F.map g) b b') :
    Subobject.MapsTo (F.map (f ⊗ₘ g)) (c.rect a b) (c.rect a' b') :=
  (c.left_maps g hf).inf (c.right_maps f hg)

lemma rect_iso (f : X ⟶ X') [IsIso f] (g : Y ⟶ Y') [IsIso g]
    (a : Subobject (F.obj X)) (b : Subobject (F.obj Y)) :
    (c.rect a b).push (F.map (f ⊗ₘ g)) =
      c.rect (a.push (F.map f)) (b.push (F.map g)) := by
  rw [rect, Subobject.push_inf, left_iso, right_iso, rect]

lemma rect_braid (a : Subobject (F.obj X)) (b : Subobject (F.obj Y)) :
    (c.rect a b).push (F.map (β_ X Y).hom) = c.rect b a := by
  rw [rect, Subobject.push_inf, left_braid, right_braid, rect, inf_comm]

lemma rect_assoc (a : Subobject (F.obj X)) (b : Subobject (F.obj Y))
    (d : Subobject (F.obj Z)) :
    (c.rect (c.rect a b) d).push (F.map (α_ X Y Z).hom) = c.rect a (c.rect b d) := by
  simp only [rect, left_inf, Subobject.push_inf]
  rw [left_assoc, middle_assoc, right_assoc, right_inf, inf_assoc]

def leftCutMap (Y : R) : CutMap F (tensorRight Y ⋙ F) where
  map := c.left Y
  bot X := c.left_bot X Y
  top X := c.left_top X Y
  sup := c.left_sup Y
  inf := c.left_inf Y
  maps {X X' f a b} h := by
    simpa using! c.left_maps (𝟙 Y) h

def rightCutMap (X : R) : CutMap F (tensorLeft X ⋙ F) where
  map := c.right X
  bot Y := c.right_bot X Y
  top Y := c.right_top X Y
  sup := c.right_sup X
  inf := c.right_inf X
  maps {Y Y' g a b} h := by
    simpa using! c.right_maps (𝟙 X) h

variable [Preadditive R] [HasBinaryBiproducts R] [MonoidalPreadditive R] [F.Additive]

omit [SymmetricCategory R] in
lemma left_push (Y : R) (f : X ⟶ X') (a : Subobject (F.obj X)) :
    c.left Y (a.push (F.map f)) = (c.left Y a).push (F.map (f ▷ Y)) :=
  (c.leftCutMap Y).push f a

omit [SymmetricCategory R] in
lemma left_pull (Y : R) (f : X ⟶ X') (a : Subobject (F.obj X')) :
    c.left Y (a.pull (F.map f)) = (c.left Y a).pull (F.map (f ▷ Y)) :=
  (c.leftCutMap Y).pull f a

omit [SymmetricCategory R] in
lemma left_image (Y : R) (f : X ⟶ X') :
    c.left Y (imageSubobject (F.map f)) = imageSubobject (F.map (f ▷ Y)) :=
  (c.leftCutMap Y).image f

omit [SymmetricCategory R] in
lemma left_kernel (Y : R) (f : X ⟶ X') :
    c.left Y (kernelSubobject (F.map f)) = kernelSubobject (F.map (f ▷ Y)) :=
  (c.leftCutMap Y).kernel f

lemma right_push (X : R) (g : Y ⟶ Y') (b : Subobject (F.obj Y)) :
    c.right X (b.push (F.map g)) = (c.right X b).push (F.map (X ◁ g)) :=
  (c.rightCutMap X).push g b

lemma right_pull (X : R) (g : Y ⟶ Y') (b : Subobject (F.obj Y')) :
    c.right X (b.pull (F.map g)) = (c.right X b).pull (F.map (X ◁ g)) :=
  (c.rightCutMap X).pull g b

lemma right_image (X : R) (g : Y ⟶ Y') :
    c.right X (imageSubobject (F.map g)) = imageSubobject (F.map (X ◁ g)) :=
  (c.rightCutMap X).image g

lemma right_kernel (X : R) (g : Y ⟶ Y') :
    c.right X (kernelSubobject (F.map g)) = kernelSubobject (F.map (X ◁ g)) :=
  (c.rightCutMap X).kernel g

end Cyl
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles
