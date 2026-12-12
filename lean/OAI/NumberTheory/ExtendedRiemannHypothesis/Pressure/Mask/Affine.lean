module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Basic

/-!
# Translating and scaling masks
-/

public noncomputable section

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Mask

variable (M : Mask)

/-!
We prove formulas for profiles pointwise to reuse monotonicity.
-/

@[simp]
lemma shift_headProfile_apply (c : ℝ) (x : Plane) :
    (M.shift c).headProfile x = M.headProfile x + c := by
  simp only [headProfile, PL.finSup_apply]
  rw [monotone_finSup (show Monotone (· + c) from fun _ _ h => add_le_add_left h _)]
  simp

@[simp]
lemma scale_headProfile_apply (r : ℝ) (hr : 0 < r) (x : Plane) :
    (M.scale r hr).headProfile x = r * M.headProfile x := by
  simp only [headProfile, PL.finSup_apply]
  rw [monotone_finSup (show Monotone (r * ·) from
    fun _ _ h => mul_le_mul_of_nonneg_left h hr.le)]
  simp

lemma shift_sideFacet (c : ℝ) (y : M.Y) (j : Option (M.J y)) :
    (M.shift c).sideFacet y j = M.sideFacet y j + ⟨0, c⟩ := by
  cases j <;> rfl

lemma scale_sideFacet (r : ℝ) (hr : 0 < r) (y : M.Y) (j : Option (M.J y)) :
    (M.scale r hr).sideFacet y j = r • M.sideFacet y j := by
  cases j <;> rfl

@[simp]
lemma shift_sideProfile_apply (c : ℝ) (y : M.Y) (x : Plane) :
    (M.shift c).sideProfile y x = M.sideProfile y x + c := by
  simp only [sideProfile, PL.finSup_apply]
  rw [monotone_finSup (show Monotone (· + c) from fun _ _ h => add_le_add_left h _)]
  simp [shift_sideFacet]

@[simp]
lemma shift_clause_apply (c : ℝ) (k : Option M.Y) (x : Plane) :
    (M.shift c).clause k x = M.clause k x + c := by
  cases k with
  | none => exact M.shift_headProfile_apply c x
  | some y => exact M.shift_sideProfile_apply c y x

@[simp]
lemma shift_profile_apply (c : ℝ) (x : Plane) :
    (M.shift c).profile x = M.profile x + c := by
  simp only [profile, PL.finInf_apply]
  rw [monotone_finInf (show Monotone (· + c) from fun _ _ h => add_le_add_left h _)]
  simp

lemma shift_row (c : ℝ) (y : M.Y) :
    (M.shift c).row y = M.row y + ⟨0, c⟩ := rfl

@[simp]
lemma scale_sideProfile_apply (r : ℝ) (hr : 0 < r) (y : M.Y) (x : Plane) :
    (M.scale r hr).sideProfile y x = r * M.sideProfile y x := by
  simp only [sideProfile, PL.finSup_apply]
  rw [monotone_finSup (show Monotone (r * ·) from
    fun _ _ h => mul_le_mul_of_nonneg_left h hr.le)]
  simp [scale_sideFacet]

@[simp]
lemma scale_clause_apply (r : ℝ) (hr : 0 < r) (k : Option M.Y) (x : Plane) :
    (M.scale r hr).clause k x = r * M.clause k x := by
  cases k with
  | none => exact M.scale_headProfile_apply r hr x
  | some y => exact M.scale_sideProfile_apply r hr y x

@[simp]
lemma scale_profile_apply (r : ℝ) (hr : 0 < r) (x : Plane) :
    (M.scale r hr).profile x = r * M.profile x := by
  simp only [profile, PL.finInf_apply]
  rw [monotone_finInf (show Monotone (r * ·) from
    fun _ _ h => mul_le_mul_of_nonneg_left h hr.le)]
  simp

lemma scale_row (r : ℝ) (hr : 0 < r) (y : M.Y) :
    (M.scale r hr).row y = r • M.row y := rfl

lemma dummyProfile_apply (x : Plane) :
    M.dummyProfile x =
      M.headProfile x - M.profile x + ∑ y, (M.sideProfile y x - M.row y x) := by
  simp [dummyProfile]

@[simp]
lemma shift_dummyProfile (c : ℝ) :
    (M.shift c).dummyProfile = M.dummyProfile := by
  ext x
  simp [dummyProfile_apply]

@[simp]
lemma scale_dummyProfile (r : ℝ) (hr : 0 < r) :
    (M.scale r hr).dummyProfile = r • M.dummyProfile := by
  ext x
  simp [dummyProfile_apply, mul_add, mul_sub, Finset.mul_sum]

lemma shift_tapLoc (c : ℝ) (k : M.Tap) :
    (M.shift c).tapLoc k = M.tapLoc k + ⟨0, c⟩ := by
  cases k <;> rfl

lemma scale_tapLoc (r : ℝ) (hr : 0 < r) (k : M.Tap) :
    (M.scale r hr).tapLoc k = r • M.tapLoc k := by
  cases k <;> rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.Mask
