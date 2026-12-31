module

public import OAI.Analysis.VectorCalculus.ScopedInstances

/-!
# Orthogonal transformations in three-space

Operator-norm topology, group and determinant.
Also here: similarity action on fields.
-/

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles

open scoped Analysis.VectorCalculus.FastVector
open Topology Set

/-- The orthogonal group. -/
abbrev O3 := R3 ≃ₗᵢ[ℝ] R3

namespace O3

/-- Inclusion into linear maps. -/
def op : O3 →* (R3 →L[ℝ] R3) where
  toFun Q := Q
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem op_apply (Q : O3) (x : R3) : op Q x = Q x := rfl

theorem op_injective : Function.Injective op :=
  fun _ _ h => LinearIsometryEquiv.ext (by simpa using DFunLike.congr_fun h)

instance : MetricSpace O3 := .induced op op_injective inferInstance

theorem isometry_op : Isometry op := fun _ _ => rfl

@[fun_prop] theorem continuous_op : Continuous op := isometry_op.continuous

instance : ContinuousEval O3 R3 R3 :=
  ⟨(continuous_op.comp continuous_fst).clm_apply continuous_snd⟩

@[simp] theorem norm_op (Q : O3) : ‖op Q‖ = 1 := Q.norm_toContinuousLinearMap

instance : CompactSpace O3 where
  isCompact_univ := by
    rw [isometry_op.isEmbedding.isInducing.isCompact_iff, image_univ]
    refine (isCompact_closedBall 0 1).of_isClosed_subset ?_ ?_
    · have : range op = {A | ∀ x, ‖A x‖ = ‖x‖} := by
        apply Set.ext; intro A
        constructor
        · rintro ⟨Q, rfl⟩ x
          exact Q.norm_map x
        · intro h
          exact ⟨(⟨A, h⟩ : R3 →ₗᵢ[ℝ] R3).toLinearIsometryEquiv rfl, rfl⟩
      rw [this, ofPred_forall]
      exact isClosed_iInter fun x => isClosed_eq (by fun_prop) continuous_const
    · rintro _ ⟨Q, rfl⟩
      simp

theorem dist_eq (Q R : O3) : dist Q R = ‖op Q - op R‖ :=
  (isometry_op.dist_eq _ _).symm.trans (dist_eq_norm _ _)

instance : IsIsometricSMul O3 O3 where
  isometry_smul Q := by
    have h (A B C : O3) : dist (A * B) (A * C) ≤ dist B C := by
      rw [dist_eq, dist_eq, map_mul, map_mul, ← mul_sub]
      simpa using norm_mul_le (op A) (op B - op C)
    exact Isometry.of_dist_eq fun B C =>
      (h Q B C).antisymm (by simpa using h Q⁻¹ (Q * B) (Q * C))

instance : IsIsometricSMul O3ᵐᵒᵖ O3 where
  isometry_smul Q := by
    have h (A B C : O3) : dist (B * A) (C * A) ≤ dist B C := by
      rw [dist_eq, dist_eq, map_mul, map_mul, ← sub_mul]
      simpa using norm_mul_le (op B - op C) (op A)
    exact Isometry.of_dist_eq fun B C =>
      (h Q.unop B C).antisymm (by simpa using h Q.unop⁻¹ (B * Q.unop) (C * Q.unop))

instance : IsTopologicalGroup O3 where
  continuous_inv := isometry_inv.continuous
  continuous_mul := by
    apply isometry_op.isEmbedding.continuous_iff.mpr
    simp only [Function.comp_def, map_mul]
    exact (continuous_op.comp continuous_fst).mul (continuous_op.comp continuous_snd)

/-- Orientation sign. -/
def det : O3 →* ℝ where
  toFun Q := Q.toLinearMap.det
  map_one' := LinearMap.det_id
  map_mul' Q R := LinearMap.det_comp Q.toLinearMap R.toLinearMap

theorem det_sign (Q : O3) : det Q = 1 ∨ det Q = -1 := by
  let b := stdOrthonormalBasis ℝ R3
  have h := b.det_to_matrix_orthonormalBasis_real (b.map Q)
  have e : ⇑(b.map Q) = Q.toLinearMap ∘ b.toBasis := by
    funext i; simp
  rw [e, b.toBasis.det_comp, b.toBasis.det_self, mul_one] at h
  exact h

@[simp] theorem abs_det (Q : O3) : |det Q| = 1 := by
  rcases det_sign Q with h | h <;> simp [h]

@[fun_prop] theorem continuous_det : Continuous det :=
  ContinuousLinearMap.continuous_det.comp continuous_op

theorem isOpen_proper : IsOpen {Q | det Q = 1} := by
  have : {Q | det Q = 1} = {Q | 0 < det Q} := by
    ext Q
    rcases det_sign Q with h | h <;> norm_num [h]
  rw [this]
  exact isOpen_lt continuous_const continuous_det

end O3

/-- Parameters for similarities. We allow even zero zoom here. -/
abbrev Sim3 := ℝ × O3 × R3

/-- Similarity action, including velocity dilation. -/
def Sim3.act (p : Sim3) (u : R3 → R3) (x : R3) : R3 :=
  p.1 • p.2.1 (u (p.2.1⁻¹ (p.1 • x + p.2.2)))

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles
