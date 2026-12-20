module

public import OAI.NumberTheory.BSD.C04.Herm.Split

/-! # More on a split axis -/

open Matrix

public section

namespace OAI.NumberTheory.BSD.Herm

variable {ι R : Type*} [Field R] [StarRing R]
variable {A : Herm ι R} {i j : ι} {r s : R}

lemma Split.inv [Finite ι] (h : A.Split i r) (hd : A.det ≠ 0) :
    (A⁻¹).Split i r⁻¹ := by
  classical
  let := Fintype.ofFinite ι
  rw [det_eq] at hd
  have hid : (A⁻¹).mat * A.mat = 1 := by
    rw [mat_inv]
    exact Matrix.nonsing_inv_mul A.mat (isUnit_iff_ne_zero.mpr hd)
  have he (j : ι) : (A⁻¹) j i * r = if j = i then 1 else 0 := by
    have hc := congrArg (fun M : Matrix ι ι R => M j i) hid
    simpa [Matrix.mul_apply, Matrix.one_apply, split_iff.mp h] using hc
  have hi : (A⁻¹) i i * r = 1 := by simpa using he i
  refine split_iff.mpr fun j => ?_
  split_ifs with hji
  · rw [hji]
    exact eq_inv_of_mul_eq_one_left hi
  · apply (mul_eq_zero.mp (show (A⁻¹) j i * r = 0 by simpa [hji] using he j)).resolve_right
    exact right_ne_zero_of_mul_eq_one hi

lemma Split.quad_pair [Finite ι] [DecidableEq ι] (h : A.Split i r)
    (h' : A.Split j s) (hne : i ≠ j) :
    A.quad (Pi.single i 1 + Pi.single j 1) = r + s := by
  let := Fintype.ofFinite ι
  rw [quad_eq, Matrix.mulVec_add, star_add, add_dotProduct]
  simp [split_iff.mp h, split_iff.mp h', hne, Ne.symm hne]

variable [DecidableEq ι] [TrivialStar R]

lemma Split.sub_axis (h : A.Split i r) (t : R) :
    (A - t • outer (Pi.single i 1)).Split i (r - t) := by
  refine split_iff.mpr fun j => ?_
  rw [sub_apply, smul_apply, outer_apply, split_iff.mp h]
  split_ifs with hji <;> simp [hji]

lemma Split.sub_axis_ne (h : A.Split i r) (hne : i ≠ j) (t : R) :
    (A - t • outer (Pi.single j 1)).Split i r := by
  refine split_iff.mpr fun k => ?_
  rw [sub_apply, smul_apply, outer_apply, split_iff.mp h]
  simp [hne]

end OAI.NumberTheory.BSD.Herm
