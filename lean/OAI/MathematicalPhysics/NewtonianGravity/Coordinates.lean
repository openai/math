module

public import OAI.MathematicalPhysics.NewtonianGravity.Orthogonal
import Mathlib.Analysis.Normed.Module.Normalize
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector

/-!
# Coordinate operations

Axis flips, coordinate inclusions and Gram–Schmidt frames.
-/

public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity

open scoped RealInnerProductSpace
open ContinuousLinearMap
open ContinuousLinearMap renaming map_zero → clm_zero, map_add → clm_add,
  map_neg → clm_neg, map_sub → clm_sub, map_smul → clm_smul
attribute [local simp high] clm_zero clm_add clm_neg clm_sub clm_smul

local notation "End" d:arg => V d →L[ℝ] V d

variable {d : ℕ} {R S : End d} {x y : V d}

lemma IsOrth.norm_map (hR : IsOrth R) (x : V d) : ‖R x‖ = ‖x‖ := hR x

/-! ### Unit directions -/

@[simp] lemma unitDir_zero : unitDir (0 : V d) = 0 :=
  NormedSpace.normalize_zero_eq_zero

lemma norm_unitDir (hx : x ≠ 0) : ‖unitDir x‖ = 1 :=
  NormedSpace.norm_normalize hx

lemma unitDir_eq_self (hx : ‖x‖ = 1) : unitDir x = x :=
  NormedSpace.normalize_eq_self_of_norm_eq_one hx

@[simp] lemma norm_smul_unitDir (x : V d) : ‖x‖ • unitDir x = x :=
  NormedSpace.norm_smul_normalize x

@[simp] lemma unitDir_neg (x : V d) : unitDir (-x) = -unitDir x :=
  NormedSpace.normalize_neg x

lemma unitDir_smul {r : ℝ} (hr : 0 < r) (x : V d) : unitDir (r • x) = unitDir x :=
  NormedSpace.normalize_smul_of_pos hr x

lemma IsOrth.unitDir_map (hR : IsOrth R) (x : V d) : unitDir (R x) = R (unitDir x) := by
  simp [unitDir, hR.norm_map]

lemma inner_unitDir_self (x : V d) : ⟪unitDir x, x⟫ = ‖x‖ := by
  by_cases h : x = 0
  · simp [h]
  rw [unitDir, real_inner_smul_left, real_inner_self_eq_norm_mul_norm]
  exact inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr h) _

/-- Simple normalization bound with only the first vector bounded below. -/
lemma norm_unitDir_sub_le (x y : V d) :
    ‖x‖ * ‖unitDir x - unitDir y‖ ≤ 2 * ‖x - y‖ := by
  have hy : ‖unitDir y‖ ≤ 1 := by
    by_cases h : y = 0
    · simp [h]
    · exact (norm_unitDir h).le
  rw [← norm_smul_of_nonneg (norm_nonneg _), smul_sub, norm_smul_unitDir, two_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub x y _).trans (add_le_add le_rfl ?_)
  rw [norm_sub_rev, show ‖x‖ • unitDir y - y = (‖x‖ - ‖y‖) • unitDir y by simp [sub_smul],
    norm_smul, Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) hy).trans (abs_norm_sub_norm_le ..)

/-! ### Flips -/

variable {i j : ℕ}
open InnerProductSpace

lemma flipAxis_apply (i : ℕ) (x : V d) :
    flipAxis d i x = x - (2 * ⟪axis d i, x⟫) • axis d i := by
  simp [flipAxis, rankOne_apply, smul_smul]

@[simp] lemma flipAxis_apply_apply (i : ℕ) (x : V d) (j : Fin d) :
    flipAxis d i x j = if i = j.val then -x j else x j := by
  by_cases h : i = j.val
  · subst i
    simp [flipAxis_apply, inner_axis_left_fin]
    ring
  · simp [flipAxis_apply, h]

lemma flipAxis_of_ge (hi : d ≤ i) : flipAxis d i = 1 := by
  ext x : 1
  simp [flipAxis_apply, axis_of_ge hi]

@[simp] lemma flipAxis_axis (d i j : ℕ) :
    flipAxis d i (axis d j) = if i = j then -axis d j else axis d j := by
  ext k
  by_cases h : j = k.val <;> split <;> simp_all

@[simp] lemma vadj_flipAxis (d i : ℕ) : vadj (flipAxis d i) = flipAxis d i := by
  ext x j
  rw [← inner_axis_right_fin, vadj_inner_left, flipAxis_axis, flipAxis_apply_apply]
  split
  · rw [inner_neg_right, inner_axis_right_fin]
  · rw [inner_axis_right_fin]

@[simp] lemma flipAxis_flipAxis (i : ℕ) (x : V d) :
    flipAxis d i (flipAxis d i x) = x := by
  ext j
  simp; split <;> simp_all

@[simp] lemma flipAxis_mul_self (d i : ℕ) : flipAxis d i * flipAxis d i = 1 :=
  DFunLike.ext _ _ (flipAxis_flipAxis i)

lemma isOrth_flipAxis (d i : ℕ) : IsOrth (flipAxis d i) := by
  apply isOrth_of_vadj_mul
  simp

open EuclideanSpace

lemma det_flipAxis (hi : i < d) : (flipAxis d i).det = -1 := by
  let m : Fin d := ⟨i, hi⟩
  let b := (basisFun (Fin d) ℝ).toBasis
  have h : LinearMap.toMatrix b b (flipAxis d i).toLinearMap =
      Matrix.diagonal (fun j => if j = m then -1 else 1) := by
    ext j k
    simp [LinearMap.toMatrix_apply, b, Matrix.diagonal_apply, m, Fin.ext_iff]
    split_ifs <;> simp_all [eq_comm]
  rw [det, ← LinearMap.det_toMatrix b, h, Matrix.det_diagonal]
  simp

/-! ### Coordinate blocks -/

variable {n k : ℕ}

lemma blockIncl_apply (d k : ℕ) (x : V n) :
    blockIncl n d k x = ∑ i : Fin n, x i • axis d (k + i) := by
  simp only [blockIncl, sum_apply, rankOne_apply, inner_axis_left_fin]

lemma blockIncl_axis_fin (d k) (i : Fin n) :
    blockIncl n d k (axis n i) = axis d (k + i) := by
  simp [blockIncl_apply, ← Fin.ext_iff]

lemma blockIncl_axis (d k : ℕ) (hi : i < n) :
    blockIncl n d k (axis n i) = axis d (k + i) :=
  blockIncl_axis_fin _ _ (⟨i, hi⟩ : Fin n)

lemma vadj_blockIncl_apply (n k) (y : V d) (i : Fin n) :
    vadj (blockIncl n d k) y i = ⟪axis d (k + i), y⟫ := by
  rw [← inner_axis_left_fin, vadj_inner_right, blockIncl_axis_fin]

lemma inner_blockIncl_axis (k) (x : V n) (i : Fin n) (hi : k + i < d) :
    ⟪axis d (k + i), blockIncl n d k x⟫ = x i := by
  simp [blockIncl_apply, inner_sum, real_inner_smul_right, hi, ← Fin.ext_iff]

lemma inner_blockIncl_axis_of_outside (hj : j < k ∨ k + n ≤ j) (x : V n) :
    ⟪axis d j, blockIncl n d k x⟫ = 0 := by
  rw [blockIncl_apply, inner_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp [real_inner_smul_right, show j ≠ k + i by omega]

lemma vadj_blockIncl_blockIncl (h : n ≤ d - k) (x : V n) :
    vadj (blockIncl n d k) (blockIncl n d k x) = x := by
  ext i
  rw [vadj_blockIncl_apply, inner_blockIncl_axis _ _ _ (by omega)]

lemma inner_blockIncl_blockIncl (h : n ≤ d - k) (x y : V n) :
    ⟪blockIncl n d k x, blockIncl n d k y⟫ = ⟪x, y⟫ := by
  rw [← vadj_inner_right, vadj_blockIncl_blockIncl h]

lemma norm_blockIncl (h : n ≤ d - k) (x : V n) :
    ‖blockIncl n d k x‖ = ‖x‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    inner_blockIncl_blockIncl h, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

/-! ### The planar inclusion -/

@[simp] lemma planeIncl_axis_zero : planeIncl (axis 2 0) = axis 3 0 :=
  blockIncl_axis 3 0 (by decide)

@[simp] lemma planeIncl_axis_one : planeIncl (axis 2 1) = axis 3 1 :=
  blockIncl_axis 3 0 (by decide)

lemma planeIncl_apply (x : V 2) :
    planeIncl x = x 0 • axis 3 0 + x 1 • axis 3 1 := by
  rw [← planeIncl_axis_zero, ← planeIncl_axis_one, ← clm_smul, ← clm_smul, ← clm_add,
    sum_axis_two]

@[simp] lemma planeIncl_zero (x : V 2) : planeIncl x 0 = x 0 := by simp [planeIncl_apply]
@[simp] lemma planeIncl_one (x : V 2) : planeIncl x 1 = x 1 := by simp [planeIncl_apply]
@[simp] lemma planeIncl_two (x : V 2) : planeIncl x 2 = 0 := by simp [planeIncl_apply]

lemma vadj_planeIncl_apply (y : V 3) (i : Fin 2) :
    vadj planeIncl y i = y i.castSucc := by
  rw [planeIncl, vadj_blockIncl_apply, zero_add]
  exact inner_axis_left_fin i.castSucc y

@[simp] lemma vadj_planeIncl_zero (y : V 3) : vadj planeIncl y 0 = y 0 :=
  vadj_planeIncl_apply _ _

@[simp] lemma vadj_planeIncl_one (y : V 3) : vadj planeIncl y 1 = y 1 :=
  vadj_planeIncl_apply _ _

@[simp] lemma vadj_planeIncl_planeIncl (x : V 2) : vadj planeIncl (planeIncl x) = x :=
  vadj_blockIncl_blockIncl (by decide) x

@[simp] lemma inner_planeIncl_planeIncl (x y : V 2) :
    ⟪planeIncl x, planeIncl y⟫ = ⟪x, y⟫ :=
  inner_blockIncl_blockIncl (by decide) x y

@[simp] lemma norm_planeIncl (x : V 2) : ‖planeIncl x‖ = ‖x‖ :=
  norm_blockIncl (by decide) x

lemma planeIncl_vadj (y : V 3) :
    planeIncl (vadj planeIncl y) + y 2 • axis 3 2 = y := by
  rw [planeIncl_apply, vadj_planeIncl_zero, vadj_planeIncl_one, sum_axis_three]

@[simp] lemma inner_axis_two_planeIncl (x : V 2) : ⟪axis 3 2, planeIncl x⟫ = 0 :=
  (inner_axis_left_fin (2 : Fin 3) _).trans (planeIncl_two _)

lemma wedge_planeIncl (x y : V 2) :
    wedge (planeIncl x) (planeIncl y) = wedge x y 0 • north 3 := by
  ext i
  change Fin 3 at i
  fin_cases i <;> simp [wedge_three_zero, wedge_three_one, wedge_three_two, north_three,
    wedge_two]

lemma spin_planeIncl (x : V 2) : spin (north 3) (planeIncl x) = planeIncl (perp x) := by
  rw [← spin_north_two, spin_north, spin_north,
    ← planeIncl_axis_zero, ← planeIncl_axis_one]
  simp only [inner_planeIncl_planeIncl, clm_sub, clm_smul]

lemma wedge_axis_two_planeIncl (x : V 2) : wedge (axis 3 2) (planeIncl x) = planeIncl (perp x) := by
  rw [← north_three, ← spin_three, spin_planeIncl]

lemma planeIncl_injective : Function.Injective planeIncl :=
  Function.LeftInverse.injective vadj_planeIncl_planeIncl

lemma flipAxis_two_planeIncl (x : V 2) : flipAxis 3 2 (planeIncl x) = planeIncl x := by
  simp [flipAxis_apply]

/-! ### The transverse inclusion -/

@[simp] lemma tailIncl_axis (d i) : tailIncl d (axis _ i) = axis d (i + 1) := by
  by_cases h : i < d - 1
  · rw [tailIncl, blockIncl_axis _ _ h, add_comm]
  · rw [axis_of_ge (not_lt.mp h), clm_zero, axis_of_ge (by omega)]

@[simp] lemma inner_axis_zero_tailIncl (x : V (d - 1)) :
    ⟪axis d 0, tailIncl d x⟫ = 0 :=
  inner_blockIncl_axis_of_outside (.inl (by decide)) x

@[simp] lemma vadj_tailIncl_tailIncl (x : V (d - 1)) :
    vadj (tailIncl d) (tailIncl d x) = x :=
  vadj_blockIncl_blockIncl le_rfl x

@[simp] lemma inner_tailIncl_tailIncl (x y : V (d - 1)) :
    ⟪tailIncl d x, tailIncl d y⟫ = ⟪x, y⟫ :=
  inner_blockIncl_blockIncl le_rfl x y

@[simp] lemma norm_tailIncl (x : V (d - 1)) : ‖tailIncl d x‖ = ‖x‖ :=
  norm_blockIncl le_rfl x

lemma tailIncl_injective : Function.Injective (tailIncl d) :=
  Function.LeftInverse.injective vadj_tailIncl_tailIncl

@[simp] lemma vadj_tailIncl_axis (d i) :
    vadj (tailIncl d) (axis d (i + 1)) = axis _ i := by
  rw [← tailIncl_axis, vadj_tailIncl_tailIncl]

@[simp] lemma vadj_tailIncl_axis_zero (d) : vadj (tailIncl d) (axis d 0) = 0 := by
  apply ext_inner_right ℝ
  simp [vadj_inner_left]

lemma vadj_tailIncl_apply (y : V d) (i : Fin (d - 1)) :
    vadj (tailIncl d) y i = y ⟨i + 1, by omega⟩ := by
  rw [← inner_axis_left_fin, vadj_inner_right, tailIncl_axis]
  exact inner_axis_left (by omega) y

lemma inner_axis_tailIncl (i : ℕ) (x : V (d - 1)) :
    ⟪axis d (i + 1), tailIncl d x⟫ = ⟪axis _ i, x⟫ := by
  rw [← tailIncl_axis, inner_tailIncl_tailIncl]

lemma tailIncl_succ (x : V (d - 1)) (i : Fin (d - 1)) :
    tailIncl d x ⟨i + 1, by omega⟩ = x i := by
  rw [← inner_axis_left_fin, inner_axis_tailIncl, inner_axis_left_fin]

lemma tailIncl_vadj (y : V d) :
    ⟪axis d 0, y⟫ • axis d 0 + tailIncl d (vadj (tailIncl d) y) = y := by
  ext i
  rw [← inner_axis_left_fin, ← inner_axis_left_fin i y, inner_add_right,
    real_inner_smul_right]
  rcases i with ⟨_ | i, hi⟩
  · simp [hi]
  · simp [inner_axis_tailIncl, vadj_inner_right]

lemma inner_tail_split (x y : V d) :
    ⟪x, y⟫ = ⟪axis d 0, x⟫ * ⟪axis d 0, y⟫ +
      ⟪vadj (tailIncl d) x, vadj (tailIncl d) y⟫ := by
  nth_rw 1 [← tailIncl_vadj x]
  rw [inner_add_left, real_inner_smul_left, vadj_inner_right]

lemma flipAxis_tailIncl (i) (x : V (d - 1)) :
    flipAxis d (i + 1) (tailIncl d x) = tailIncl d (flipAxis _ i x) := by
  simp [flipAxis_apply, inner_axis_tailIncl]

lemma tailIncl_two (x : V (2 - 1)) : tailIncl 2 x = x 0 • axis 2 1 := by
  rw [tailIncl, blockIncl_apply]
  exact Fin.sum_univ_one _

lemma tailIncl_three (x : V (3 - 1)) :
    tailIncl 3 x = x 0 • axis 3 1 + x 1 • axis 3 2 := by
  rw [tailIncl, blockIncl_apply]
  exact Fin.sum_univ_two _

lemma wedge_tailIncl_three (x y : V 2) :
    wedge (tailIncl 3 x) (tailIncl 3 y) = wedge x y 0 • axis 3 0 := by
  rw [tailIncl_three, tailIncl_three, wedge_two]
  vector [@wedge_swap 3, cross_axis_12]

/-! ### Oriented frames -/

lemma mkFrame_two (x y z : V 2) :
    mkFrame x y z = ⟪axis 2 0, z⟫ • x + ⟪axis 2 1, z⟫ • perp x := by
  rw [mkFrame]
  simp [rankOne_apply]

lemma mkFrame_three (x y z : V 3) :
    mkFrame x y z =
      ⟪axis 3 0, z⟫ • x + ⟪axis 3 1, z⟫ • y + ⟪axis 3 2, z⟫ • wedge x y := by
  rw [mkFrame]
  simp [rankOne_apply]

lemma mkFrame_axis_zero (hd : d = 2 ∨ d = 3) (x y : V d) :
    mkFrame x y (axis d 0) = x := by
  rcases hd with rfl | rfl
  · simp [mkFrame_two]
  · simp [mkFrame_three]

lemma mkFrame_axis_one_two (x y : V 2) : mkFrame x y (axis 2 1) = perp x := by
  simp [mkFrame_two]

lemma mkFrame_axis_one_three (x y : V 3) : mkFrame x y (axis 3 1) = y := by
  simp [mkFrame_three]

lemma mkFrame_axis_two (x y : V 3) : mkFrame x y (axis 3 2) = wedge x y := by
  simp [mkFrame_three]

lemma norm_wedge_of_orthogonal (h : ⟪x, y⟫ = 0) :
    ‖wedge x y‖ = ‖x‖ * ‖y‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_wedge_sq, h]
  rw [zero_pow (by decide), sub_zero, ← mul_pow,
    Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))]

lemma isRot_mkFrame (hd : d = 2 ∨ d = 3)
    (hx : ‖x‖ = 1) (hy : d = 3 → ‖y‖ = 1 ∧ ⟪x, y⟫ = 0) :
    IsRot (mkFrame x y) := by
  rcases hd with rfl | rfl
  · refine ⟨isOrth_of_axis ?_, ?_⟩
    · simp [Fin.forall_fin_two, mkFrame_axis_zero, mkFrame_axis_one_two, hx]
    · simp [det_two, mkFrame_axis_zero, mkFrame_axis_one_two, wedge_perp, hx]
  · obtain ⟨hy, h⟩ := hy rfl
    have h' : ⟪y, x⟫ = 0 := (real_inner_comm ..).trans h
    have hn : ‖wedge x y‖ = 1 := by rw [norm_wedge_of_orthogonal h, hx, hy, one_mul]
    refine ⟨isOrth_of_axis ?_, ?_⟩
    · simp [Fin.forall_fin_succ, mkFrame_axis_zero, mkFrame_axis_one_three, mkFrame_axis_two,
        hx, hy, h, h', hn]
      exact ⟨inner_wedge_left' .., inner_wedge_right' ..⟩
    · simp [det_three, mkFrame_axis_zero, mkFrame_axis_one_three, mkFrame_axis_two, hn]

lemma IsRot.mkFrame_map (hR : IsRot R) (hd : d = 2 ∨ d = 3) (x y : V d) :
    mkFrame (R x) (R y) = R * mkFrame x y := by
  ext z : 1
  rcases hd with rfl | rfl
  · simp [mkFrame_two, hR.map_perp]
  · simp [mkFrame_three, hR.cross_map]

lemma mkFrame_axes (hd : d = 2 ∨ d = 3) :
    mkFrame (axis d 0) (axis d 1) = 1 := by
  rcases hd with rfl | rfl
  · apply ext_axis_two <;> simp [mkFrame_axis_zero, mkFrame_axis_one_two]
  · apply ext_axis_three <;>
      simp [mkFrame_axis_zero, mkFrame_axis_one_three, mkFrame_axis_two, cross_axis_01]

lemma IsRot.mkFrame_axes (hR : IsRot R) (hd : d = 2 ∨ d = 3) :
    mkFrame (R (axis d 0)) (R (axis d 1)) = R := by
  rw [hR.mkFrame_map hd, OAI.MathematicalPhysics.NewtonianGravity.mkFrame_axes hd, mul_one]

/-! ### Gram frames -/

/-- Domain for Gram–Schmidt, ignoring y in the plane. -/
@[expose] def GramOK (x y : V d) : Prop := x ≠ 0 ∧ (d = 3 → wedge x y ≠ 0)

/-- Positive upper triangular coordinates in the first d - 1 columns. -/
@[expose] def GramTri (x y : V d) : Prop :=
  (∃ a : ℝ, 0 < a ∧ x = a • axis d 0) ∧
  (d = 3 → ∃ b c : ℝ, 0 < c ∧ y = b • axis d 0 + c • axis d 1)

/-- Remainder of y orthogonal to x. -/
@[expose] def orthoRem (x y : V d) : V d := y - ⟪unitDir x, y⟫ • unitDir x

lemma gramRot_eq (x y : V d) :
    gramRot x y = mkFrame (unitDir x) (unitDir (orthoRem x y)) := rfl

lemma gramRot_eq_two (x y : V 2) : gramRot x y = mkFrame (unitDir x) 0 := rfl

lemma gramOK_of_wedge (h : wedge x y ≠ 0) : GramOK x y := by
  refine ⟨?_, fun _ => h⟩
  rintro rfl
  simp at h

lemma wedge_orthoRem (x y : V d) : wedge x (orthoRem x y) = wedge x y := by
  simp [orthoRem, unitDir]

lemma inner_unitDir_orthoRem (x y : V d) : ⟪unitDir x, orthoRem x y⟫ = 0 := by
  by_cases h : x = 0
  · simp [h]
  rw [orthoRem, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_unitDir h, one_pow, mul_one, sub_self]

lemma inner_orthoRem (x y : V d) : ⟪x, orthoRem x y⟫ = 0 := by
  nth_rw 1 [← norm_smul_unitDir x]
  rw [real_inner_smul_left, inner_unitDir_orthoRem, mul_zero]

lemma norm_wedge_eq (x y : V d) : ‖wedge x y‖ = ‖x‖ * ‖orthoRem x y‖ := by
  rw [← wedge_orthoRem, norm_wedge_of_orthogonal (inner_orthoRem ..)]

lemma orthoRem_ne (h : wedge x y ≠ 0) : orthoRem x y ≠ 0 := by
  intro e
  rw [← wedge_orthoRem, e, clm_zero] at h
  contradiction

lemma isRot_gramRot (hd : d = 2 ∨ d = 3) (h : GramOK x y) : IsRot (gramRot x y) := by
  rw [gramRot_eq]
  apply isRot_mkFrame hd (norm_unitDir h.1)
  refine fun h₃ => ⟨norm_unitDir (orthoRem_ne (h.2 h₃)), ?_⟩
  nth_rw 2 [unitDir]
  rw [real_inner_smul_right, inner_unitDir_orthoRem, mul_zero]

lemma gramRot_axis_zero (hd : d = 2 ∨ d = 3) (x y : V d) :
    gramRot x y (axis d 0) = unitDir x :=
  mkFrame_axis_zero hd ..

lemma gramRot_axis_one_three (x y : V 3) :
    gramRot x y (axis 3 1) = unitDir (orthoRem x y) :=
  mkFrame_axis_one_three ..

lemma gramRot_axis_two (x y : V 3) :
    gramRot x y (axis 3 2) = unitDir (wedge x y) := by
  rw [gramRot_eq, mkFrame_axis_two]
  simp [unitDir, wedge_orthoRem, norm_wedge_eq, smul_smul, mul_comm]

lemma IsOrth.orthoRem_map (hR : IsOrth R) (x y : V d) :
    orthoRem (R x) (R y) = R (orthoRem x y) := by
  simp [orthoRem, hR.unitDir_map, hR.inner_map_map]

lemma IsOrth.gramOK_map (hR : IsOrth R) : GramOK (R x) (R y) ↔ GramOK x y := by
  simp [GramOK, ← wedgeMap_wedge, map_eq_zero_iff _ hR.injective,
    map_eq_zero_iff _ hR.isOrth_wedgeMap.injective]

lemma IsRot.gramRot_map (hR : IsRot R) (hd : d = 2 ∨ d = 3) (x y : V d) :
    gramRot (R x) (R y) = R * gramRot x y := by
  simp [gramRot_eq, hR.isOrth.orthoRem_map, hR.isOrth.unitDir_map, hR.mkFrame_map hd]

variable {a b c : ℝ}

lemma gramRot_smul_left (ha : 0 < a) (x y : V d) :
    gramRot (a • x) y = gramRot x y := by
  simp [gramRot_eq, orthoRem, unitDir_smul ha]

lemma orthoRem_smul_right (x y : V d) (a : ℝ) :
    orthoRem x (a • y) = a • orthoRem x y := by
  unfold orthoRem
  vector

lemma gramRot_smul_right (ha : 0 < a) (x y : V d) :
    gramRot x (a • y) = gramRot x y := by
  simp [gramRot_eq, orthoRem_smul_right, unitDir_smul ha]

lemma orthoRem_add_smul (x y : V d) (b : ℝ) :
    orthoRem x (b • x + y) = orthoRem x y := by
  unfold orthoRem
  vector [inner_unitDir_self x, norm_smul_unitDir x]

lemma gramRot_add_smul (x y : V d) (b : ℝ) :
    gramRot x (b • x + y) = gramRot x y := by
  simp [gramRot_eq, orthoRem_add_smul]

lemma gramRot_axes (hd : d = 2 ∨ d = 3) :
    gramRot (axis d 0) (axis d 1) = 1 := by
  have h₀ := unitDir_eq_self (norm_axis (show 0 < d by omega))
  have h₁ := unitDir_eq_self (norm_axis (show 1 < d by omega))
  simp [gramRot_eq, orthoRem, h₀, h₁, mkFrame_axes hd]

lemma GramTri.ok (h : GramTri x y) (hd : d = 2 ∨ d = 3) : GramOK x y := by
  obtain ⟨⟨a, ha, rfl⟩, hy⟩ := h
  refine ⟨smul_ne_zero ha.ne' ?_, ?_⟩
  · apply norm_ne_zero_iff.mp
    rw [norm_axis (by omega)]
    exact one_ne_zero
  · intro h₃
    obtain ⟨b, c, hc, rfl⟩ := hy h₃
    have hn : wedge (axis d 0) (axis d 1) ≠ 0 :=
      norm_ne_zero_iff.mp ((norm_north hd).symm ▸ one_ne_zero)
    simp [ha.ne', hc.ne', hn]

lemma GramTri.gramRot_eq_one (h : GramTri x y) (hd : d = 2 ∨ d = 3) :
    gramRot x y = 1 := by
  obtain ⟨⟨a, ha, rfl⟩, hy⟩ := h
  rw [gramRot_smul_left ha, ← gramRot_axes hd]
  rcases hd with rfl | rfl
  · rw [gramRot_eq_two, gramRot_eq_two]
  · obtain ⟨b, c, hc, rfl⟩ := hy rfl
    rw [gramRot_add_smul, gramRot_smul_right hc]

lemma GramOK.vadj_x (h : GramOK x y) (hd : d = 2 ∨ d = 3) :
    vadj (gramRot x y) x = ‖x‖ • axis d 0 := by
  have hR := (isRot_gramRot hd h).isOrth
  apply hR.injective
  rw [hR.map_vadj_apply, clm_smul, gramRot_axis_zero hd, norm_smul_unitDir]

lemma GramOK.vadj_y {x y : V 3} (h : GramOK x y) :
    vadj (gramRot x y) y =
      ⟪unitDir x, y⟫ • axis 3 0 + ‖orthoRem x y‖ • axis 3 1 := by
  have hR := (isRot_gramRot (.inr rfl) h).isOrth
  apply hR.injective
  rw [hR.map_vadj_apply, clm_add, clm_smul, clm_smul, gramRot_axis_zero (.inr rfl),
    gramRot_axis_one_three, norm_smul_unitDir, orthoRem, add_sub_cancel]

lemma GramOK.tri (h : GramOK x y) (hd : d = 2 ∨ d = 3) :
    GramTri (vadj (gramRot x y) x) (vadj (gramRot x y) y) := by
  refine ⟨⟨_, norm_pos_iff.mpr h.1, h.vadj_x hd⟩, ?_⟩
  rintro rfl
  exact ⟨_, _, norm_pos_iff.mpr (orthoRem_ne (h.2 rfl)), h.vadj_y⟩

lemma gramTri_iff (hd : d = 2 ∨ d = 3) :
    GramTri x y ↔ GramOK x y ∧ gramRot x y = 1 := by
  refine ⟨fun h => ⟨h.ok hd, h.gramRot_eq_one hd⟩, ?_⟩
  rintro ⟨h, e⟩
  simpa [e] using h.tri hd

lemma isOpen_gramOK : IsOpen {p : V d × V d | GramOK p.1 p.2} := by
  unfold GramOK
  by_cases h : d = 3
  · simp only [h, true_implies, Set.ofPred_and]
    exact (isOpen_ne_fun continuous_fst continuous_const).inter
      (isOpen_ne_fun ((wedge.continuous.comp continuous_fst).clm_apply continuous_snd)
        continuous_const)
  · simp only [h, false_implies, and_true]
    exact isOpen_ne_fun continuous_fst continuous_const

end OAI.MathematicalPhysics.NewtonianGravity
