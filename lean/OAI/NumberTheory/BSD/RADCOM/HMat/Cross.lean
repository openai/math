module
public import OAI.NumberTheory.BSD.RADCOM.HMat.BlockAlgebra
public import OAI.NumberTheory.BSD.RADCOM.HMat.Support
public import OAI.NumberTheory.BSD.RADCOM.HMat.Mask
import Mathlib.Tactic.Module

/-!
# Hermitian cross terms
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

variable {ι κ : Type} (X Y Z : QMat ι κ)

/-- Cross-term, with both summands (twice the Hermitian part). -/
def QMat.cross (X Y : QMat ι κ) : HMat κ :=
  (X + Y).sq - X.sq - Y.sq

@[simp, hblock_expand] theorem HMat.mat_cross :
    (X.cross Y).mat = X.adj * Y + Y.adj * X := by
  simp only [QMat.cross, mat_sub, mat_sq, QMat.adj_add, QMat.add_mul, QMat.mul_add]
  abel

namespace QMat

theorem cross_eq_herm :
    X.cross Y = (2 : ℝ) • (X.adj * Y).herm := by
  apply HMat.ext
  rw [HMat.mat_cross, HMat.mat_smul, HMat.mat_herm, adj_mul, adj_adj]
  module

theorem sq_add : (X + Y).sq = X.sq + Y.sq + X.cross Y := by
  unfold cross
  abel

theorem cross_comm : X.cross Y = Y.cross X := by
  apply HMat.ext
  rw [HMat.mat_cross, HMat.mat_cross, add_comm]

@[simp] theorem zero_cross : (0 : QMat ι κ).cross X = 0 := by simp [cross]

@[simp] theorem cross_zero : X.cross 0 = 0 := by simp [cross]

theorem cross_self : X.cross X = (2 : ℝ) • X.sq := by
  apply HMat.ext
  simp [two_smul]

theorem add_cross : (X + Y).cross Z = X.cross Z + Y.cross Z := by
  apply HMat.ext
  simp only [HMat.mat_cross, HMat.mat_add, adj_add, add_mul, mul_add]
  exact add_add_add_comm ..

theorem cross_add : X.cross (Y + Z) = X.cross Y + X.cross Z := by
  rw [cross_comm, add_cross, cross_comm Y, cross_comm Z]

@[simp] theorem neg_cross : (-X).cross Y = -X.cross Y := by
  exact eq_neg_of_add_eq_zero_left (by rw [← add_cross, neg_add_cancel, zero_cross])

@[simp] theorem cross_neg : X.cross (-Y) = -X.cross Y := by
  rw [cross_comm, neg_cross, cross_comm]

theorem sub_cross : (X - Y).cross Z = X.cross Z - Y.cross Z := by
  simp only [sub_eq_add_neg, add_cross, neg_cross]

theorem cross_sub : X.cross (Y - Z) = X.cross Y - X.cross Z := by
  simp only [sub_eq_add_neg, cross_add, cross_neg]

theorem sq_sub : (X - Y).sq = X.sq + Y.sq - X.cross Y := by
  simp only [sub_eq_add_neg, sq_add, sq_neg, cross_neg]

@[simp] theorem smul_cross (s : ℝ) : (s • X).cross Y = s • X.cross Y := by
  apply HMat.ext
  rw [HMat.mat_cross, HMat.mat_smul, HMat.mat_cross, adj_smul, smul_mul, mul_smul, smul_add]

@[simp] theorem cross_smul (s : ℝ) : X.cross (s • Y) = s • X.cross Y := by
  rw [cross_comm, smul_cross, cross_comm]

@[simp] theorem rat_smul_cross (s : ℚ) : (s • X).cross Y = s • X.cross Y := by
  simp only [← Rat.cast_smul_eq_qsmul ℝ, smul_cross]

@[simp] theorem cross_rat_smul (s : ℚ) : X.cross (s • Y) = s • X.cross Y := by
  rw [cross_comm, rat_smul_cross, cross_comm]

theorem sq_rat_smul (s : ℚ) : (s • X).sq = (s^2) • X.sq := by
  simp only [← Rat.cast_smul_eq_qsmul ℝ, sq_smul, Rat.cast_pow]

/-- The bilinear cross-term. -/
def crossLinear : QMat ι κ →ₗ[ℝ] QMat ι κ →ₗ[ℝ] HMat κ where
  toFun X :=
    { toFun := X.cross
      map_add' := cross_add _
      map_smul' := fun _ _ => cross_smul .. }
  map_add' _ _ := LinearMap.ext fun _ => add_cross ..
  map_smul' _ _ := LinearMap.ext fun _ => smul_cross ..

@[simp] theorem crossLinear_apply : crossLinear X Y = X.cross Y := rfl

theorem cross_sum {α : Type*} (s : Finset α) (f : α → QMat ι κ) :
    X.cross (∑ i ∈ s, f i) = ∑ i ∈ s, X.cross (f i) :=
  map_sum (crossLinear X) _ _

theorem sum_cross {α : Type*} (s : Finset α) (f : α → QMat ι κ) :
    (∑ i ∈ s, f i).cross X = ∑ i ∈ s, (f i).cross X :=
  map_sum (crossLinear.flip X) _ _

theorem mul_cross_mul {γ : Type} (A : QMat κ γ) :
    (X * A).cross (Y * A) = (X.cross Y).pull A := by
  unfold cross
  rw [← add_mul, sq_mul, sq_mul, sq_mul, HMat.sub_pull, HMat.sub_pull]

theorem cross_le : X.cross Y ≤ X.sq + Y.sq := by
  rw [← sub_nonneg, ← sq_sub]
  exact sq_nonneg _

theorem cross_le_weighted {s : ℝ} (hs : 0 < s) :
    X.cross Y ≤ s • X.sq + s⁻¹ • Y.sq := by
  have h := smul_le_smul_of_nonneg_left ((s • X).cross_le Y) (inv_nonneg.mpr hs.le)
  rwa [smul_cross, sq_smul, smul_add, smul_smul, inv_mul_cancel₀ hs.ne', one_smul,
    smul_smul, pow_two, inv_mul_cancel_left₀ hs.ne'] at h

theorem cross_le_rat {s : ℚ} (hs : 0 < s) :
    X.cross Y ≤ s • X.sq + s⁻¹ • Y.sq := by
  simp only [← Rat.cast_smul_eq_qsmul ℝ, Rat.cast_inv]
  exact cross_le_weighted X Y (by exact_mod_cast hs)

theorem Cols.cross {X Y : QMat ι κ} {s : Finset κ} (h : X.Cols s) (h' : Y.Cols s) :
    (X.cross Y).On s :=
  ((h.add h').sq.sub h.sq).sub h'.sq

end QMat

theorem HMat.onSet_cross (s : Set κ) :
    (X.cross Y).onSet s = (X.colsOn s).cross (Y.colsOn s) := by
  simp [QMat.cross, onSet_sq]

end OAI.NumberTheory.BSD.RADCOM
