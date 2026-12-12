module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.MetricData
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Cyclotomic
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.RWeight
import OAI.NumberTheory.Transcendence.Groups.Hodge.Tensor

/-!
# Commutation identities for the nilpotent residue
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization

open Matrix
open OAI.NumberTheory.Transcendence Groups OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Availability Transport HodgeMetric

variable {I : Type} [DecidableEq I] [Fintype I]

lemma mu_low (M : MHS I) (N : Matrix I I ℂ)
    (rat : IsRationalPoint ℚ N)
    (w : ∀ m, (M.W m).map N.mulVecLin ≤ M.W (m-2))
    (f : ∀ p, (M.F p).map N.mulVecLin ≤ M.F (p-1))
    (t : ℂˣ) :
    (M.mu t).val * N = (t : ℂ)⁻¹ • (N * (M.mu t).val) := by
  apply M.matrix_ext
  intro i x hx
  have le : (M.piece i).map N.mulVecLin ≤ M.piece (i-(1,1)) := by
    unfold MHS.piece
    rw [← delignePiece_shift]
    refine map_delignePiece_le _ w f (fun q => ?_) i
    rw [← rat.conjSub_map]
    exact conjSub.monotone (f q)
  have y := M.mu_mulVec t (le ⟨x,hx,rfl⟩)
  rw [smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, M.mu_mulVec _ hx,
    mulVec_smul, smul_smul]
  simpa [Prod.fst_sub,zpow_sub₀, div_eq_inv_mul] using y

lemma flow_swap (X : PointComparison I) {K : Type} [Field K] [CharZero K] (z : K) :
    (X.flow z).val * X.N.map (algebraMap ℚ K) =
      X.N.map (algebraMap ℚ K) * (X.flow z).val :=
  (X.flow_sq X (b := X.N) rfl z).symm

lemma move_diff (X : PointComparison I) (n m : ℤ) :
    ∃ B, (X.move n).val - (X.move m).val = X.N.map (algebraMap ℚ ℚ_[2]) * B := by
  obtain ⟨B,h⟩ := X.move_sub n
  obtain ⟨C,g⟩ := X.move_sub m
  use B-C
  rw [Matrix.mul_sub, ← h, ← g, sub_sub_sub_cancel_right]

lemma move_swap (X : PointComparison I) (t : ℚ_[2])
    (h : X.tr.val * X.N.map (algebraMap ℚ ℚ_[2]) =
      t • (X.N.map (algebraMap ℚ ℚ_[2]) * X.tr.val)) (n : ℤ) :
    (X.move n).val * X.N.map (algebraMap ℚ ℚ_[2]) =
      t • (X.N.map (algebraMap ℚ ℚ_[2]) * (X.move n).val) := by
  rw [PointComparison.move, Units.val_mul, Matrix.mul_assoc, h, Matrix.mul_smul,
    ← Matrix.mul_assoc, flow_swap, Matrix.mul_assoc]

variable [Tangent.Current] (Y : HodgeEstimate I) (p : EmbeddingReturn Y.B.D)

lemma play_move :
    ∃ t : ℚ_[2], t ≠ 0 ∧ ∀ n,
      ((Y.shot p).move n).val * Y.c.N.map (algebraMap ℚ ℚ_[2]) =
        t • (Y.c.N.map (algebraMap ℚ ℚ_[2]) * ((Y.shot p).move n).val) := by
  refine ⟨_, ?_, move_swap (Y.shot p) _ (Y.c.cyclo_eq p.x p.y p.route)⟩
  simp

lemma play_act :
    (Y.shot p).H.val * Y.c.nc = (2 : ℂ)⁻¹ • (Y.c.nc * (Y.shot p).H.val) := by
  refine mu_low (Y.c.fiber p.y) Y.c.nc ?_ ?_ ?_ twoU
  · exact isRationalPoint_matrix_iff_range.mpr ⟨Y.c.N,rfl⟩
  · intro m
    rw [Y.c.W,Y.c.W, show m-2-Y.V.w = m-Y.V.w-2 by omega]
    rintro _ ⟨x,hx,rfl⟩
    exact mw_lower hx
  · intro i
    rintro _ ⟨x,hx,rfl⟩
    exact Y.c.lowers p.y _ _ hx

end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization
