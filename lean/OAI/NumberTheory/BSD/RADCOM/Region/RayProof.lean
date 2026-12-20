module
public import OAI.NumberTheory.BSD.RADCOM.Region.InverseProof

public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.HMat.RegionProof
open Filter Topology
open scoped Quaternion

variable {ι κ η : Type} {I J C D W Z : HMat ι}

/-! ## Composition of costs

For costs on disjoint supports we may take the leading terms in succession.
We evaluate both sides in the same frame, up to rebracketing:
normal columns for C (annihilated by D), the converse, and joint tangent columns.
-/

theorem reassoc {ν : Type} [Finite κ] [Finite η] [Finite ν]
    (I : HMat ι) (X : QMat ι κ) (Y : QMat ι η) (Z : QMat ι ν) :
    (I.pull ((X.hcat Y).hcat Z)).detP = (I.pull (X.hcat (Y.hcat Z))).detP := by
  rw [← detP_select (I.pull (X.hcat (Y.hcat Z))) (Equiv.sumAssoc κ η ν)]
  rw [select, ← pull_adj, ← pull_mul]
  congr 2
  ext i j : 1
  rcases j with ((j | j) | j) <;> simp

theorem iter_tframe (h : I.IsCost C) (k : I.IsCost D)
    (d : Disjoint C.mat.rowSpace D.mat.rowSpace)
    [Finite κ] [Finite η] {Y : QMat ι κ} {Z : QMat ι η}
    (hy : D.IsFrame Y) (hy' : C.mat * Y = 0) (hz : I.IsTFrame (C + D) Z) :
    I.IsTFrame C (Y.hcat Z) := by
  have ha := (rowLE_add_left h.nonneg k.nonneg).mul_eq_zero hz.tangent
  have hb := (rowLE_add_right h.nonneg k.nonneg).mul_eq_zero hz.tangent
  refine ⟨?_, posDef_hcat k hy.posDef hz.posDef hb, mul_hcat_zero hy' ha⟩
  rw [Nat.card_sum, hy.card, hz.card]
  have := rank_add_eq.mpr d
  have := (h.add k).rowLE.rank_le
  omega

theorem tendsto_capacity_add_cost {ι : Type} {I C D : HMat ι} (h : I.IsCost C)
    (k : I.IsCost D) (d : Disjoint C.mat.rowSpace D.mat.rowSpace) (W : HMat ι) :
    Tendsto (fun t : ℝ => I.capacity C (W + t • D) / t ^ D.mat.rank)
      atTop (𝓝 (I.capacity (C + D) W)) := by
  obtain ⟨X, hx, hx', -⟩ := getFS h.nonneg k.nonneg d
  obtain ⟨Y, hy, hy', hys⟩ := getFS k.nonneg h.nonneg d.symm
  obtain ⟨T, ht, hts⟩ := getT (h.add k)
  have hxy := sum_frame h.nonneg k.nonneg d hx hy hx' hy'
  have hyt := iter_tframe h k d hy hy' ht
  have hs := QMat.hcat_colLE.mpr
    ⟨hys.trans (rowLE_iff_colLE.mp (k.add h).rowLE), hts⟩
  have hb := (rowLE_add_right h.nonneg k.nonneg).mul_eq_zero ht.tangent
  rw [capacity_frame_supported (h.add k) W hxy ht hts, pull_split hx' hy',
    detP_block_diag, reassoc, mul_assoc]
  apply (((tendsto_hcat W Y hb).const_mul _).div_const _).congr
  intro t
  rw [capacity_frame_supported h _ hx hyt hs, Nat.card_fin, ← mul_div_assoc, div_right_comm]

theorem disjoint_smul (d : Disjoint C.mat.rowSpace D.mat.rowSpace) {s : ℝ} (hs : 0 < s) :
    Disjoint C.mat.rowSpace (s • D).mat.rowSpace := by
  rwa [mat_smul, QMat.rowSpace_smul hs.ne']

theorem capacity_add_smul_cost {ι : Type} {I C D : HMat ι} (h : I.IsCost C)
    (k : I.IsCost D) (d : Disjoint C.mat.rowSpace D.mat.rowSpace)
    (W : HMat ι) {s : ℝ} (hs : 0 < s) :
    I.capacity (C + s • D) W = s ^ D.mat.rank * I.capacity (C + D) W := by
  refine tendsto_nhds_unique (tendsto_capacity_add_cost h (k.smul hs.le)
    (disjoint_smul d hs) W) ?_
  have ht : Tendsto (fun t : ℝ => t * s) atTop atTop :=
    tendsto_id.atTop_mul_const' hs
  apply (((tendsto_capacity_add_cost h k d W).comp ht).const_mul _).congr
  intro t
  rw [Function.comp_apply, mul_smul, mul_pow, ← div_div,
    mul_div_cancel₀ _ (pow_pos hs _).ne', mat_smul, QMat.rank_smul hs.ne']

theorem cap_const (h : I.IsCost C) (W : HMat ι) (hd : D.mat.RowLE C.mat) (t : ℝ) :
    I.capacity C (W + t • D) = I.capacity C W :=
  capacity_congr h ((teq_add_smul D W t).mono hd)

theorem capacity_pos_add_cost {ι : Type} {I C D : HMat ι} (h : I.IsCost C)
    (k : I.IsCost D) (W : HMat ι) :
    0 < I.capacity (C + D) W ↔ ∃ t : ℝ, 0 < I.capacity C (W + t • D) := by
  constructor
  · intro hp
    rw [← capacity_compress (h.add k) W, capacity_pos (h.add k)
      ((isCost_zero h.ref_nonneg).tcompress_rowLE W)] at hp
    obtain ⟨t, ht⟩ := hp
    rw [add_comm C D, smul_add, ← add_assoc, ← compress_pad k] at ht
    refine ⟨t, ?_⟩
    rw [← capacity_compress h]
    exact capacity_pos_of_tstrict h ⟨t, ht⟩
  · rintro ⟨t, ht⟩
    rw [← cap_const (h.add k) W (rowLE_add_right h.nonneg k.nonneg) t]
    exact capacity_pos_mono_cost h (h.add k) (rowLE_add_left h.nonneg k.nonneg) ht

/-! ## Rank-one cost and width lines -/

theorem ray_disjoint {v : QRow ι} (hn : ¬v.RowLE C.mat) :
    Disjoint C.mat.rowSpace v.sq.mat.rowSpace := by
  rw [show v.sq.mat.rowSpace = v.rowSpace from QMat.rowSpace_gram _]
  exact (QMat.disjoint_rowSpace_row.mpr fun a => (hn a).elim).symm

theorem ray_rank {v : QRow ι} (hn : ¬v.RowLE C.mat) :
    v.sq.mat.rank = 1 := by
  have hf := QMat.isFullRow_row.mpr (show v ≠ 0 from by
    rintro rfl; exact hn (QMat.zero_rowLE _))
  rw [QMat.rank_eq_of_rowSpace_eq (show v.sq.mat.rowSpace = v.rowSpace from QMat.rowSpace_gram _),
      hf.rank_eq]
  simp

theorem capacity_ray_const {ι : Type} {I C : HMat ι} (h : I.IsCost C)
    (W : HMat ι) {v : QRow ι} (hv : v.RowLE C.mat) (t : ℝ) :
    I.capacity C (W + t • v.sq) = I.capacity C W :=
  cap_const h W (isCost_sq h.nonneg hv).rowLE t

theorem capacity_add_ray_cost {ι : Type} {I C : HMat ι} (h : I.IsCost C)
    (W : HMat ι)
    {v : QRow ι} (hv : v.RowLE I.mat) (hn : ¬v.RowLE C.mat) {s : ℝ} (hs : 0 < s) :
    I.capacity (C + s • v.sq) W = s * I.capacity (C + v.sq) W := by
  rw [capacity_add_smul_cost h (isCost_sq h.ref_nonneg hv) (ray_disjoint hn) W hs,
    ray_rank hn, pow_one]

theorem capacity_curve_ray_cost {ι : Type} {I C : HMat ι} (h : I.IsCost C)
    (r : C.mat.rank + 1 = I.mat.rank)
    (W : HMat ι)
    {v : QRow ι} (hv : v.RowLE I.mat) (hn : ¬v.RowLE C.mat) {s : ℝ} (hs : 0 < s) :
    I.capacity (C + s • v.sq) W = I.capacity C (s • v.sq) := by
  apply capacity_completion h ((isCost_sq h.ref_nonneg hv).smul hs.le) _
    (disjoint_smul (ray_disjoint hn) hs)
  rw [mat_smul, QMat.rank_smul hs.ne', ray_rank hn, r]

theorem update (h : I.IsCost C) (hp : 0 < I.capacity C W)
    (v : QRow ι) (t : ℝ) :
    I.capacity C (W + t • v.sq) =
      I.capacity C W * max (1 + t * (I.tinv C W).quad v.adj) 0 := by
  obtain ⟨Y, hy, hs⟩ := getT h
  rw [formula' h _ hy hs, formula' h W hy hs, tinv_tframe h hp hy hs, push_quad,
    add_pull, smul_pull, ← QMat.sq_mul, ← QMat.cov_adj (v * Y),
    detP_update ((pos_iff' h hy hs).mp hp), QMat.adj_mul, mul_assoc]

theorem capacity_slope {ι : Type} {I C W : HMat ι} (h : I.IsCost C)
    (hp : 0 < I.capacity C W)
    {v : QRow ι} (hv : v.RowLE I.mat) (hn : ¬v.RowLE C.mat) :
    I.capacity (C + v.sq) W =
      I.capacity C W * (I.tinv C W).quad v.adj := by
  refine tendsto_nhds_unique (tendsto_capacity_add_cost h (isCost_sq h.ref_nonneg hv)
    (ray_disjoint hn) W) ?_
  let a := (I.tinv C W).quad v.adj
  have ha : 0 ≤ a := quad_nonneg (tinv_nonneg h hp) _
  have ht : Tendsto (fun t : ℝ => t⁻¹ + a) atTop (𝓝 a) := by
    simpa only [zero_add] using tendsto_inv_atTop_zero.add_const a
  apply (ht.const_mul (I.capacity C W)).congr'
  filter_upwards [eventually_gt_atTop 0] with t ht'
  rw [update h hp, ray_rank hn, pow_one,
    max_eq_left (add_nonneg zero_le_one (mul_nonneg ht'.le ha)),
    mul_div_assoc, add_div, one_div, mul_div_cancel_left₀ _ ht'.ne']

theorem capacity_ray_of_pos {ι : Type} {I C W : HMat ι} (h : I.IsCost C)
    (hp : 0 < I.capacity C W)
    {v : QRow ι} (hv : v.RowLE I.mat) (hn : ¬v.RowLE C.mat) (t : ℝ) :
    I.capacity C (W + t • v.sq) =
      max (I.capacity C W + t * I.capacity (C + v.sq) W) 0 := by
  rw [update h hp, capacity_slope h hp hv hn, mul_max_of_nonneg _ _ hp.le, mul_zero,
    mul_add, mul_one, mul_left_comm _ t]

theorem capacity_ray {ι : Type} {I C : HMat ι} (h : I.IsCost C)
    (W : HMat ι) {v : QRow ι} (hv : v.RowLE I.mat) (hn : ¬v.RowLE C.mat) :
    ∃ a : ℝ, ∀ t : ℝ, I.capacity C (W + t • v.sq) =
      I.capacity (C + v.sq) W * max (a + t) 0 := by
  have k := isCost_sq h.ref_nonneg hv
  rcases (capacity_nonneg (h.add k) W).eq_or_lt with hz | hp
  · refine ⟨0, fun t => ?_⟩
    rw [← hz, zero_mul]
    refine le_antisymm (le_of_not_gt fun hh => ?_) (capacity_nonneg h _)
    exact ((capacity_pos_add_cost h k W).mpr ⟨t, hh⟩).ne hz
  · obtain ⟨s, hs⟩ := (capacity_pos_add_cost h k W).mp hp
    refine ⟨I.capacity C (W + s • v.sq) / I.capacity (C + v.sq) W - s, fun t => ?_⟩
    rw [show W + t • v.sq = W + s • v.sq + (t - s) • v.sq by rw [sub_smul]; abel,
      capacity_ray_of_pos h hs hv hn,
      cap_const (h.add k) W (rowLE_add_right h.nonneg k.nonneg),
      mul_max_of_nonneg _ _ hp.le, mul_zero, mul_add, mul_sub, mul_div_cancel₀ _ hp.ne']
    congr 1
    ring

theorem capacity_ray_smul {ι : Type} {I C : HMat ι} (h : I.IsCost C)
    (W : HMat ι)
    {v : QRow ι} (hv : v.RowLE I.mat) (hn : ¬v.RowLE C.mat) {s : ℝ} (hs : 0 < s) :
    ∃ a : ℝ, ∀ t : ℝ, I.capacity C (W + t • (s • v.sq)) =
      I.capacity (C + s • v.sq) W * max (a + t) 0 := by
  obtain ⟨a, ha⟩ := capacity_ray h W hv hn
  refine ⟨a / s, fun t => ?_⟩
  rw [← mul_smul, ha, capacity_add_ray_cost h W hv hn hs, mul_comm s, mul_assoc,
    mul_max_of_nonneg _ _ hs.le, mul_zero, mul_add, mul_div_cancel₀ _ hs.ne', mul_comm s]

theorem capacity_ray_cut {ι : Type} {I C : HMat ι} (h : I.IsCost C)
    (W : HMat ι)
    {v : QRow ι} (hv : v.RowLE I.mat) (hn : ¬v.RowLE C.mat) {s : ℝ} (hs : 0 < s) :
    I.capacity C (W - s • v.sq) =
      max (I.capacity C W - I.capacity (C + s • v.sq) W) 0 := by
  rcases (capacity_nonneg h W).eq_or_lt with hz | hp
  · rw [← hz, max_eq_right (sub_nonpos.mpr (capacity_nonneg
      (h.add ((isCost_sq h.ref_nonneg hv).smul hs.le)) _))]
    exact le_antisymm
      ((capacity_mono h (sub_le_self W (smul_nonneg hs.le (QMat.sq_nonneg _)))).trans_eq hz.symm)
      (capacity_nonneg h _)
  · rw [sub_eq_add_neg, ← neg_smul, capacity_ray_of_pos h hp hv hn,
      capacity_add_ray_cost h W hv hn hs, neg_mul, sub_eq_add_neg]

end OAI.NumberTheory.BSD.RADCOM.HMat.RegionProof
