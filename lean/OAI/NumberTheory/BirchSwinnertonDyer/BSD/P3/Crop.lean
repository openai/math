module

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Disjoint

/-!
# Crop systems

Intervals of objects with morphisms projecting to common subintervals and mapping back in.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3

open CategoryTheory Limits Set

universe v v' u u'

/-- A finite additive system of pieces indexed by bounded intervals in ℝ. -/
structure CropSystem (C : Type u) [Category.{v} C] [Preadditive C] where
  /-- Piece on `[a,b)`, allowing empty intervals (`b ≤ a`). -/
  piece : ℝ → ℝ → C
  /-- Crop the interval to another interval, by projecting to the overlap then including. -/
  crop (a b c d : ℝ) : piece a b ⟶ piece c d
  crop_id (a b : ℝ) : crop a b a b = 𝟙 _
  crop_comp {a b c d e f : ℝ} (h : Ico a b ∩ Ico e f ⊆ Ico c d) :
    crop a b c d ≫ crop c d e f = crop a b e f
  crop_zero {a b c d : ℝ} (h : Disjoint (Ico a b) (Ico c d)) : crop a b c d = 0
  cut {a b c : ℝ} (h : a ≤ b) (k : b ≤ c) :
    crop a c a b ≫ crop a b a c + crop a c b c ≫ crop b c a c = 𝟙 _

namespace CropSystem

attribute [simp] crop_id
attribute [reassoc] crop_zero crop_comp cut

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {D : Type u'} [Category.{v'} D] [Preadditive D]
variable (X : CropSystem C)
variable {a b c d e f u v : ℝ}

/-- Image by any additive functor. -/
def map (F : C ⥤ D) [F.Additive] : CropSystem D where
  piece a b := F.obj (X.piece a b)
  crop a b c d := F.map (X.crop a b c d)
  crop_id a b := by simp
  crop_comp h := by rw [← F.map_comp, X.crop_comp h]
  crop_zero h := by rw [X.crop_zero h, F.map_zero]
  cut h k := by rw [← F.map_comp, ← F.map_comp, ← F.map_add, X.cut h k, F.map_id]

theorem isZero (h : b ≤ a) : IsZero (X.piece a b) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  rw [← X.crop_id]
  exact X.crop_zero (by simp [h])

@[reassoc]
theorem crop_comp_id (h : Ico a b ⊆ Ico c d) :
    X.crop a b c d ≫ X.crop c d a b = 𝟙 _ := by
  rw [X.crop_comp (by rwa [inter_self]), X.crop_id]

/-- Contract two consecutive intermediate pieces to a single one on their intersection. -/
@[reassoc]
theorem crop_contract {g h : ℝ}
    (k : Ico c d ∩ Ico e f = Ico u v) :
    X.crop a b c d ≫ X.crop c d e f ≫ X.crop e f g h =
      X.crop a b u v ≫ X.crop u v g h := by
  rw [← X.crop_comp k.subset, Category.assoc, X.crop_comp (a := u), X.crop_comp_assoc]
  · exact inter_subset_right.trans (k.symm.subset.trans inter_subset_left)
  · exact inter_subset_left.trans (k.symm.subset.trans inter_subset_right)

@[reassoc]
theorem crop_comp_inter
    (h : Ico a b ∩ Ico c d ∩ Ico e f = Ico u v) :
    X.crop a b c d ≫ X.crop c d e f = X.crop a b u v ≫ X.crop u v e f := by
  rw [← Category.id_comp (X.crop a b c d ≫ X.crop c d e f), ← X.crop_id,
      X.crop_contract Ico_inter_Ico]
  rw [Ico_inter_Ico] at h
  rw [← X.crop_contract h, X.crop_id, Category.comp_id]

@[reassoc]
theorem crop_comp_zero (h : Ico a b ∩ Ico c d ∩ Ico e f = ∅) :
    X.crop a b c d ≫ X.crop c d e f = 0 := by
  rw [X.crop_comp_inter (h.trans (Ico_self a).symm), X.crop_zero (by simp), zero_comp]

@[reassoc]
theorem crop_comp_congr
    (h : Ico a b ∩ Ico c d ∩ Ico e f = Ico a b ∩ Ico u v ∩ Ico e f) :
    X.crop a b c d ≫ X.crop c d e f = X.crop a b u v ≫ X.crop u v e f := by
  have h' : Ico a b ∩ Ico u v ∩ Ico e f = Ico (a ⊔ u ⊔ e) (b ⊓ v ⊓ f) := by
    rw [Ico_inter_Ico, Ico_inter_Ico]
  rw [X.crop_comp_inter h', X.crop_comp_inter (h.trans h')]

/-- Additivity in an intermediate interval. -/
theorem crop_comp_cut {r : ℝ} (h : c ≤ r) (k : r ≤ d) :
    X.crop a b c r ≫ X.crop c r e f + X.crop a b r d ≫ X.crop r d e f =
      X.crop a b c d ≫ X.crop c d e f := by
  rw [← X.cut_assoc h k (X.crop c d e f), Preadditive.add_comp, Preadditive.comp_add]
  have h₁ := Ico_subset_Ico_right (b := c) k
  have h₂ := Ico_subset_Ico_left (b := d) h
  rw [Category.assoc, X.crop_comp (inter_subset_left.trans h₁),
      X.crop_comp_assoc (inter_subset_right.trans h₁),
      Category.assoc, X.crop_comp (inter_subset_left.trans h₂),
      X.crop_comp_assoc (inter_subset_right.trans h₂)]

end CropSystem

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3
