module

public import OAI.NumberTheory.BSD.RADCOM.QMat.Analysis
public import Mathlib.Topology.Algebra.Star.Unitary

/-!
# Quaternionic unitary group

Compactness and the faithful isometric action on columns.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.QMat

open scoped RealInnerProductSpace

variable {ι κ : Type}

lemma norm_mul_of_adj_mul [Finite ι] {U : QMat κ ι} (h : U.adj * U = 1)
    {γ : Type} (A : QMat ι γ) : ‖U * A‖ = ‖A‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, inner_mul_left, ← mul_assoc, h,
    one_mul, real_inner_self_eq_norm_sq]

variable [Finite ι]

lemma adj_mul_unitary (U : unitary (QMat ι ι)) : U.val.adj * U.val = 1 :=
  U.property.1

lemma unitary_mul_adj (U : unitary (QMat ι ι)) : U.val * U.val.adj = 1 :=
  U.property.2

lemma norm_unitary_mul (U : unitary (QMat ι ι)) (A : QMat ι κ) :
    ‖U.val * A‖ = ‖A‖ :=
  norm_mul_of_adj_mul (adj_mul_unitary U) A

instance : CompactSpace (unitary (QMat ι ι)) := by
  change CompactSpace ↥(unitary (QMat ι ι) : Set (QMat ι ι))
  rw [← isCompact_iff_compactSpace]
  refine (isCompact_closedBall 0 ‖(1 : QMat ι ι)‖).of_isClosed_subset isClosed_unitary ?_
  rintro U hU
  rw [Metric.mem_closedBall, dist_zero_right]
  simpa only [mul_one] using
    (norm_unitary_mul ⟨U,hU⟩ (1 : QMat ι ι)).le

/-- Standard quaternionic representation (as real orthogonal representation). -/
def unitaryCol : unitary (QMat ι ι) →* (QCol ι ≃ₗᵢ[ℝ] QCol ι) where
  toFun U :=
    { toFun x := U.val * x
      invFun x := U.val.adj * x
      map_add' := mul_add _
      map_smul' r x := mul_smul ..
      left_inv x := by dsimp only; rw [← mul_assoc, adj_mul_unitary, one_mul]
      right_inv x := by dsimp only; rw [← mul_assoc, unitary_mul_adj, one_mul]
      norm_map' := norm_unitary_mul U }
  map_one' := LinearIsometryEquiv.ext fun _ => one_mul _
  map_mul' _ _ := LinearIsometryEquiv.ext fun _ => mul_assoc ..

lemma unitaryCol_apply (U : unitary (QMat ι ι)) (x : QCol ι) :
    unitaryCol U x = U.val * x := rfl

lemma unitaryCol_continuous (x : QCol ι) :
    Continuous (fun U => unitaryCol U x) :=
  continuous_subtype_val.qmat_mul continuous_const

lemma unitaryCol_injective : Function.Injective (unitaryCol (ι := ι)) := by
  intro U V h
  refine Subtype.ext (QMat.ext fun i j => ?_)
  rw [← mul_unitCol_apply U.val j i (), ← mul_unitCol_apply V.val j i (),
    ← unitaryCol_apply, ← unitaryCol_apply, h]

end OAI.NumberTheory.BSD.RADCOM.QMat
