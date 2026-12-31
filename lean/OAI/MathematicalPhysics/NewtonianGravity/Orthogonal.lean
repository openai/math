module

public import OAI.MathematicalPhysics.NewtonianGravity.Frames

/-!
# Orthogonal maps and angular momentum

`IsRot` means a positive rotation, `IsOrth` will allow also negative
determinant. Use `hR.isOrth` to access the orthogonal API for rotations.
-/

public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastHom

open scoped RealInnerProductSpace
open ContinuousLinearMap
open ContinuousLinearMap renaming map_zero → clm_zero, map_add → clm_add,
  map_neg → clm_neg, map_sub → clm_sub, map_smul → clm_smul
local notation "End" d:arg => V d →L[ℝ] V d

variable {d : ℕ} {R S : End d}

open EuclideanSpace

section

variable {m : ℕ} (A : V d →L[ℝ] V m)

lemma vadj_apply : vadj A = adjoint A := rfl

lemma vadj_inner_left (x : V m) (y : V d) :
    ⟪vadj A x, y⟫ = ⟪x, A y⟫ := adjoint_inner_left ..

lemma vadj_inner_right (x : V d) (y : V m) :
    ⟪x, vadj A y⟫ = ⟪A x, y⟫ := adjoint_inner_right ..

@[simp] lemma vadj_vadj : vadj (vadj A) = A := adjoint_adjoint A

lemma vadj_comp {n} (B : V n →L[ℝ] V d) :
    vadj (A.comp B) = (vadj B).comp (vadj A) := adjoint_comp ..

@[simp] lemma vadj_one : vadj (1 : End d) = 1 := adjoint_one

end

@[expose] def IsOrth (R : End d) : Prop := ∀ x, ‖R x‖ = ‖x‖

lemma IsRot.isOrth (hR : IsRot R) : IsOrth R := hR.norm_map

@[simp] lemma det_one_V : (1 : End d).det = 1 :=
  LinearMap.det_id

lemma det_mul_V (R S : End d) : (R * S).det = R.det * S.det :=
  LinearMap.det_comp ..

lemma det_vadj_V (R : End d) : (vadj R).det = R.det := by
  rw [vadj_apply, det, ← adjoint_toLinearMap, ← LinearMap.det_toMatrix (basisFun _ _).toBasis,
    LinearMap.toMatrix_adjoint, Matrix.det_conjTranspose, LinearMap.det_toMatrix,
    star_trivial, ← det]

lemma vadj_mul_V (R S : End d) : vadj (R * S) = vadj S * vadj R :=
  adjoint_comp ..

lemma isOrth_of_inner (h : ∀ x, ⟪R x, R x⟫ = ⟪x, x⟫) : IsOrth R := by
  intro x
  rw [← Real.sqrt_sq (norm_nonneg (R x)), ← real_inner_self_eq_norm_sq,
    h, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

namespace IsOrth

lemma one : IsOrth (1 : End d) := fun _ => rfl

lemma mul (hR : IsOrth R) (hS : IsOrth S) : IsOrth (R * S) :=
  fun x => (hR _).trans (hS x)

variable (hR : IsOrth R)
include hR

@[expose] def iso : V d →ₗᵢ[ℝ] V d := ⟨R, hR⟩

lemma isometry : Isometry R := hR.iso.isometry

lemma injective : Function.Injective R := hR.isometry.injective

lemma surjective : Function.Surjective R :=
  LinearMap.surjective_of_injective (f := R.toLinearMap) hR.injective

@[expose] def equiv : V d ≃ₗᵢ[ℝ] V d := .ofSurjective hR.iso hR.surjective

lemma equiv_apply (x : V d) : hR.equiv x = R x := rfl

lemma inner_map_map (x y : V d) : ⟪R x, R y⟫ = ⟪x, y⟫ :=
  hR.iso.inner_map_map ..

lemma vadj_apply_map (x : V d) : vadj R (R x) = x := by
  apply ext_inner_right ℝ
  intro y
  rw [vadj_inner_left, hR.inner_map_map]

lemma map_vadj_apply (x : V d) : R (vadj R x) = x := by
  obtain ⟨x, rfl⟩ := hR.surjective x
  rw [hR.vadj_apply_map]

lemma vadj_mul : vadj R * R = 1 := DFunLike.ext _ _ hR.vadj_apply_map
lemma mul_vadj : R * vadj R = 1 := DFunLike.ext _ _ hR.map_vadj_apply

lemma abs_det : |R.det| = 1 := by
  rw [← Real.sqrt_sq_eq_abs, sq]
  nth_rw 2 [← det_vadj_V R]
  rw [← det_mul_V, hR.mul_vadj, det_one_V, Real.sqrt_one]

lemma vadj : IsOrth (vadj R) := by
  intro x
  rw [← hR, hR.map_vadj_apply]

lemma norm_le : ‖R‖ ≤ 1 :=
  R.opNorm_le_bound zero_le_one fun x => ((hR x).trans (one_mul _).symm).le

end IsOrth

lemma IsRot.one : IsRot (1 : End d) := ⟨IsOrth.one, det_one_V⟩

lemma IsRot.mul (hR : IsRot R) (hS : IsRot S) : IsRot (R * S) :=
  ⟨hR.isOrth.mul hS.isOrth, by rw [det_mul_V, hR.det, hS.det, mul_one]⟩

lemma IsRot.vadj (hR : IsRot R) : IsRot (vadj R) :=
  ⟨hR.isOrth.vadj, (det_vadj_V R).trans hR.det⟩

lemma isCompact_isOrth : IsCompact {R : End d | IsOrth R} := by
  refine (isCompact_closedBall 0 1).of_isClosed_subset ?_ (fun R (hR : IsOrth R) =>
    mem_closedBall_zero_iff.mpr hR.norm_le)
  unfold IsOrth
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_eq
    (continuous_id.clm_apply continuous_const).norm continuous_const

lemma isCompact_isRot : IsCompact {R : End d | IsRot R} := by
  have : {R : End d | IsRot R} = {R | IsOrth R} ∩ {R | R.det = 1} := Set.ext fun _ =>
    ⟨fun h => ⟨h.norm_map, h.det⟩, fun h => ⟨h.1, h.2⟩⟩
  rw [this]
  exact isCompact_isOrth.inter_right (isClosed_eq continuous_det continuous_const)

/-! ### Exterior square -/

lemma inner_wedgeMap_left (R : End d) (a b : Biv d) :
    ⟪wedgeMap R a, b⟫ = ⟪a, wedgeMap (vadj R) b⟫ := by
  induction a using Biv.induction with
  | add x y h g => rw [clm_add, inner_add_left, h, g, inner_add_left]
  | smul t x h => rw [clm_smul, real_inner_smul_left, h, real_inner_smul_left]
  | wedge =>
    induction b using Biv.induction with
    | add x y h g => rw [clm_add, inner_add_right, h, g, inner_add_right]
    | smul t x h => rw [clm_smul, real_inner_smul_right, h, real_inner_smul_right]
    | wedge =>
      simp only [wedgeMap_wedge, inner_wedge_wedge, vadj_inner_right]

lemma vadj_wedgeMap (R : End d) :
    vadj (wedgeMap R) = wedgeMap (vadj R) := by
  ext a : 1
  apply ext_inner_left ℝ
  intro b
  rw [vadj_inner_right, inner_wedgeMap_left]

lemma IsOrth.isOrth_wedgeMap (hR : IsOrth R) : IsOrth (wedgeMap R) := by
  apply isOrth_of_inner
  intro a
  rw [inner_wedgeMap_left, ← mul_apply_eq_comp, ← wedgeMap_mul,
    hR.vadj_mul, wedgeMap_one, one_apply_eq_self]

lemma IsOrth.norm_wedgeMap (hR : IsOrth R) (a : Biv d) : ‖wedgeMap R a‖ = ‖a‖ :=
  hR.isOrth_wedgeMap a

lemma spin_wedgeMap_eq (R : End d) (a : Biv d) :
    spin (wedgeMap R a) = R * spin a * vadj R := by
  ext x : 1
  apply ext_inner_right ℝ
  intro y
  rw [inner_spin_left, inner_wedgeMap_left, wedgeMap_wedge, ← inner_spin_left,
    vadj_inner_right]
  rfl

lemma IsOrth.spin_wedgeMap (hR : IsOrth R) (a : Biv d) (x : V d) :
    spin (wedgeMap R a) (R x) = R (spin a x) := by
  rw [spin_wedgeMap_eq, mul_apply_eq_comp, hR.vadj_apply_map]
  rfl

/-! ### Coordinate axes -/

variable {i j : ℕ}

lemma axis_of_lt (hi : i < d) : axis d i = single ⟨i, hi⟩ 1 := dite_eq_left hi

lemma axis_of_ge (hi : d ≤ i) : axis d i = 0 := dite_eq_right (not_lt_of_ge hi)

lemma axis_fin (i : Fin d) : axis d i = single i 1 := axis_of_lt i.isLt

@[simp] lemma axis_apply (i : ℕ) (j : Fin d) :
    axis d i j = if i = j.val then 1 else 0 := by
  by_cases h : i < d
  · simp [axis_of_lt h, Fin.ext_iff, eq_comm]
  · have : i ≠ j.val := fun e => h (e ▸ j.isLt)
    simp [axis_of_ge (not_lt.mp h), this]

lemma inner_axis_left (hi : i < d) (x : V d) :
    ⟪axis d i, x⟫ = x ⟨i, hi⟩ := by
  simp [axis_of_lt hi, inner_single_left]

lemma inner_axis_right (hi : i < d) (x : V d) :
    ⟪x, axis d i⟫ = x ⟨i, hi⟩ :=
  (real_inner_comm ..).trans (inner_axis_left hi x)

lemma inner_axis_left_fin (i : Fin d) (x : V d) : ⟪axis d i, x⟫ = x i :=
  inner_axis_left i.isLt _

lemma inner_axis_right_fin (i : Fin d) (x : V d) : ⟪x, axis d i⟫ = x i :=
  inner_axis_right i.isLt _

@[simp] lemma inner_axis_axis (d i j : ℕ) :
    ⟪axis d i, axis d j⟫ = if i = j ∧ i < d then 1 else 0 := by
  by_cases hi : i < d
  · simp [inner_axis_left hi, eq_comm, hi]
  · simp [axis_of_ge (not_lt.mp hi), hi]

lemma norm_axis (hi : i < d) : ‖axis d i‖ = 1 := by
  simp [axis_of_lt hi]

@[simp] lemma norm_axis_eq (d i : ℕ) : ‖axis d i‖ = if i < d then 1 else 0 := by
  split
  · exact norm_axis ‹_›
  · rw [axis_of_ge (not_lt.mp ‹_›), norm_zero]

lemma sum_axis (x : V d) : ∑ i : Fin d, x i • axis d i = x := by
  simpa only [basisFun_repr, basisFun_apply, axis_fin]
    using (basisFun (Fin d) ℝ).sum_repr x

lemma sum_axis_inner (x : V d) : ∑ i : Fin d, ⟪axis d i, x⟫ • axis d i = x := by
  simpa only [inner_axis_left_fin] using sum_axis x

lemma sum_axis_two (x : V 2) : x 0 • axis 2 0 + x 1 • axis 2 1 = x := by
  simpa only [Fin.sum_univ_two] using! sum_axis x

lemma sum_axis_three (x : V 3) : x 0 • axis 3 0 + x 1 • axis 3 1 + x 2 • axis 3 2 = x := by
  simpa only [Fin.sum_univ_three] using! sum_axis x

lemma ext_axis {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : V d →L[ℝ] E} (h : ∀ i : Fin d, A (axis d i) = B (axis d i)) : A = B := by
  ext x
  rw [← sum_axis x]
  simp only [map_sum, clm_smul, h]

lemma ext_axis_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : V 2 →L[ℝ] E} (h₀ : A (axis 2 0) = B (axis 2 0))
    (h₁ : A (axis 2 1) = B (axis 2 1)) : A = B :=
  ext_axis fun i => by fin_cases i <;> assumption

lemma ext_axis_three {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : V 3 →L[ℝ] E} (h₀ : A (axis 3 0) = B (axis 3 0))
    (h₁ : A (axis 3 1) = B (axis 3 1)) (h₂ : A (axis 3 2) = B (axis 3 2)) : A = B :=
  ext_axis fun i => by fin_cases i <;> assumption

lemma isOrth_of_vadj_mul (h : vadj R * R = 1) : IsOrth R :=
  isOrth_of_inner fun _ => by rw [← vadj_inner_left, ← mul_apply_eq_comp, h]; rfl

lemma isOrth_of_axis (h : ∀ i j : Fin d, ⟪R (axis d i), R (axis d j)⟫ =
    ⟪axis d i, axis d j⟫) : IsOrth R := by
  apply isOrth_of_vadj_mul
  refine ext_axis fun i => ?_
  ext j
  rw [← inner_axis_right_fin, mul_apply_eq_comp, vadj_inner_left, h, inner_axis_right_fin,
    one_apply_eq_self]

/-! ### Positive spin -/

lemma norm_north_of_le (hd : 2 ≤ d) : ‖north d‖ = 1 := by
  have h₀ : 0 < d := by omega
  have h₁ : 1 < d := by omega
  rw [← Real.sqrt_sq (norm_nonneg _), north, norm_wedge_sq]
  simp [h₀, h₁]

lemma norm_north (hd : d = 2 ∨ d = 3) : ‖north d‖ = 1 :=
  norm_north_of_le (by omega)

lemma spin_north (x : V d) :
    spin (north d) x = ⟪axis d 0, x⟫ • axis d 1 - ⟪axis d 1, x⟫ • axis d 0 :=
  spin_wedge ..

@[simp] lemma spin_north_axis_zero (d : ℕ) : spin (north d) (axis d 0) = axis d 1 := by
  by_cases h : 0 < d
  · simp [spin_north, h]
  · simp [spin_north, h, axis_of_ge (show d ≤ 1 by omega)]

@[simp] lemma spin_north_axis_one (hd : 2 ≤ d) : spin (north d) (axis d 1) = -axis d 0 := by
  simp [spin_north, show 1 < d from hd]

lemma cross_axis_01 : wedge (axis 3 0) (axis 3 1) = axis 3 2 := by
  simpa only [← axis_fin] using! wedge_single (2 : Fin (bivDim 3))

lemma cross_axis_12 : wedge (axis 3 1) (axis 3 2) = axis 3 0 := by
  simpa only [← axis_fin] using! wedge_single (0 : Fin (bivDim 3))

lemma cross_axis_20 : wedge (axis 3 2) (axis 3 0) = axis 3 1 := by
  simpa only [← axis_fin] using! wedge_single (1 : Fin (bivDim 3))

lemma north_three : north 3 = axis 3 2 := cross_axis_01

lemma north_two : north 2 = single 0 1 := by
  rw [north, axis_of_lt (by decide), axis_of_lt (by decide)]
  exact wedge_single (0 : Fin (bivDim 2))

@[simp] lemma north_two_apply : north 2 0 = 1 := by simp [north_two]

lemma spin_north_two : spin (north 2) = perp := by rw [north_two, perp]

lemma biv_two_eq (w : Biv 2) : w = w 0 • north 2 := by
  rw [north_two]
  exact biv_two w

lemma biv_two_ext {u v : Biv 2} (h : u 0 = v 0) : u = v := by
  rw [biv_two_eq u, h, ← biv_two_eq]

@[simp] lemma perp_axis_zero : perp (axis 2 0) = axis 2 1 := by
  rw [← spin_north_two, spin_north_axis_zero]

@[simp] lemma perp_axis_one : perp (axis 2 1) = -axis 2 0 := by
  rw [← spin_north_two, spin_north_axis_one le_rfl]

lemma wedge_perp (x y : V 2) : wedge x (perp y) = ⟪x, y⟫ • north 2 := by
  rw [biv_two_eq (wedge x (perp y)), ← inner_perp_left, inner_perp_perp]

lemma wedge_perp_left (x y : V 2) : wedge (perp x) y = -⟪x, y⟫ • north 2 := by
  rw [wedge_swap, wedge_perp, real_inner_comm, neg_smul]

/-! ### Determinant formulas -/

lemma det_two (R : End 2) : R.det = wedge (R (axis 2 0)) (R (axis 2 1)) 0 := by
  rw [det, ← LinearMap.det_toMatrix (basisFun _ _).toBasis, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, wedge_two, ← axis_fin, mul_comm]

lemma triple_volume (v : Fin 3 → V 3) :
    (basisFun _ _).toBasis.det v = ⟪wedge (v 0) (v 1), v 2⟫ := by
  rw [real_inner_comm]
  simp [Module.Basis.det_apply, Module.Basis.toMatrix_apply, Matrix.det_fin_three,
    PiLp.inner_apply, Fin.sum_univ_three, wedge_three_zero, wedge_three_one, wedge_three_two]
  ring

lemma triple_map (R : End 3) (x y z : V 3) :
    ⟪wedge (R x) (R y), R z⟫ = R.det * ⟪wedge x y, z⟫ := by
  have h := (basisFun _ _).toBasis.det_comp R.toLinearMap ![x, y, z]
  rw [triple_volume, triple_volume] at h
  exact h

lemma det_three (R : End 3) :
    R.det = ⟪wedge (R (axis 3 0)) (R (axis 3 1)), R (axis 3 2)⟫ := by
  rw [triple_map, cross_axis_01]; simp

lemma wedgeMap_two (R : End 2) : wedgeMap R = R.det • 1 := by
  ext a : 1
  rw [biv_two_eq a, clm_smul, clm_smul, north, wedgeMap_wedge]
  congr 1
  rw [det_two, smul_apply, one_apply_eq_self]
  exact biv_two_eq _

lemma IsRot.wedgeMap_two {R : End 2} (hR : IsRot R) : wedgeMap R = 1 := by
  rw [OAI.MathematicalPhysics.NewtonianGravity.wedgeMap_two, hR.det, one_smul]

lemma IsOrth.cross_map {R : End 3} (hR : IsOrth R) (x y : V 3) :
    wedge (R x) (R y) = R.det • R (wedge x y) := by
  apply ext_inner_right ℝ
  intro z
  obtain ⟨z, rfl⟩ := hR.surjective z
  rw [triple_map, real_inner_smul_left, hR.inner_map_map]

lemma IsOrth.wedgeMap_three {R : End 3} (hR : IsOrth R) :
    wedgeMap R = R.det • R := by
  ext a : 1
  induction a using Biv.induction with
  | wedge => rw [wedgeMap_wedge, hR.cross_map]; rfl
  | add x y h g => rw [clm_add, h, g, clm_add]
  | smul t x h => rw [clm_smul, h, clm_smul]

lemma IsRot.wedgeMap_three {R : End 3} (hR : IsRot R) : wedgeMap R = R := by
  rw [hR.isOrth.wedgeMap_three, hR.det, one_smul]

lemma IsRot.isRot_wedgeMap (hR : IsRot R) (hd : d = 2 ∨ d = 3) : IsRot (wedgeMap R) := by
  rcases hd with rfl | rfl
  · rw [hR.wedgeMap_two]; exact IsRot.one
  · rw [hR.wedgeMap_three]; exact hR

lemma IsRot.cross_map {R : End 3} (hR : IsRot R) (x y : V 3) :
    wedge (R x) (R y) = R (wedge x y) := by
  rw [← wedgeMap_wedge, hR.wedgeMap_three]

lemma IsRot.map_perp {R : End 2} (hR : IsRot R) (x : V 2) : R (perp x) = perp (R x) := by
  rw [← spin_north_two, ← hR.isOrth.spin_wedgeMap, hR.wedgeMap_two, one_apply_eq_self]

lemma IsRot.ext_two {R S : End 2} (hR : IsRot R) (hS : IsRot S)
    (h : R (axis 2 0) = S (axis 2 0)) : R = S :=
  ext_axis_two h (by rw [← perp_axis_zero, hR.map_perp, hS.map_perp, h])

lemma IsRot.ext_three {R S : End 3} (hR : IsRot R) (hS : IsRot S)
    (h₀ : R (axis 3 0) = S (axis 3 0)) (h₁ : R (axis 3 1) = S (axis 3 1)) : R = S :=
  ext_axis_three h₀ h₁ (by rw [← cross_axis_01, ← hR.cross_map, ← hS.cross_map, h₀, h₁])

lemma IsRot.ext_pole (hR : IsRot R) (hS : IsRot S) (hd : d = 2 ∨ d = 3)
    (h₀ : R (axis d 0) = S (axis d 0))
    (h : wedgeMap R (north d) = wedgeMap S (north d)) : R = S := by
  rcases hd with rfl | rfl
  · exact hR.ext_two hS h₀
  · apply hR.ext_three hS h₀
    rw [← spin_north_axis_zero, ← hR.isOrth.spin_wedgeMap, ← hS.isOrth.spin_wedgeMap, h, h₀]

lemma isRot_perp : IsRot perp := by
  refine ⟨norm_perp, ?_⟩
  rw [det_two, perp_axis_zero, perp_axis_one, clm_neg, ← wedge_swap]
  exact north_two_apply

/-! ### Skew operators -/

lemma vadj_spin (a : Biv d) : vadj (spin a) = -spin a := by
  ext x : 1
  apply ext_inner_right ℝ
  intro y
  change ⟪_, _⟫ = ⟪-(spin a x), y⟫
  rw [vadj_inner_left, inner_neg_left, spin_skew, neg_neg]

lemma spin_injective : Function.Injective (@spin d) := by
  intro a b h
  ext k
  rw [← inner_axis_right_fin, ← inner_axis_right_fin, axis_fin, ← wedge_single k,
    ← inner_spin_left, ← inner_spin_left, h]

lemma unspin_apply (A : End d) :
    unspin A = (2⁻¹ : ℝ) • ∑ i : Fin d, wedge (axis d i) (A (axis d i)) := by
  rw [unspin, smul_apply, sum_apply]; rfl

private lemma spin_unspin_apply (A : End d) (x : V d) :
    spin (unspin A) x = (2⁻¹ : ℝ) • (A x - vadj A x) := by
  rw [unspin_apply, clm_smul, map_sum, smul_apply, sum_apply]
  simp only [spin_wedge,
    Finset.sum_sub_distrib, ← vadj_inner_right, ← clm_smul, ← map_sum, sum_axis_inner]

lemma spin_unspin (A : End d) :
    spin (unspin A) = (2⁻¹ : ℝ) • (A - vadj A) :=
  DFunLike.ext _ _ (spin_unspin_apply A)

lemma spin_unspin_of_skew {A : End d} (h : vadj A = -A) : spin (unspin A) = A := by
  ext x : 1
  rw [spin_unspin_apply, h, neg_apply, sub_neg_eq_add, ← two_smul ℝ (A x),
    inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

@[simp] lemma unspin_spin (a : Biv d) : unspin (spin a) = a :=
  spin_injective (spin_unspin_of_skew (vadj_spin a))

lemma unspin_of_symm {A : End d} (h : vadj A = A) : unspin A = 0 := by
  apply spin_injective
  ext x : 1
  rw [spin_unspin_apply, h, sub_self, smul_zero, clm_zero]
  rfl

@[simp] lemma unspin_one : unspin (1 : End d) = 0 := unspin_of_symm vadj_one

@[simp] lemma unspin_vadj (A : End d) : unspin (vadj A) = -unspin A := by
  apply spin_injective
  ext x : 1
  simp only [clm_neg, spin_unspin_apply, vadj_vadj, neg_apply, ← smul_neg, neg_sub]

lemma unspin_mul_vadj (R A : End d) :
    unspin (R * A * vadj R) = wedgeMap R (unspin A) := by
  apply spin_injective
  ext x : 1
  simp only [spin_unspin_apply, spin_wedgeMap_eq, vadj_mul_V, vadj_vadj,
    mul_apply_eq_comp, clm_smul, clm_sub]

end OAI.MathematicalPhysics.NewtonianGravity
