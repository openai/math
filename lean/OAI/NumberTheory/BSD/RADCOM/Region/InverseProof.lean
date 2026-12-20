module
public import OAI.NumberTheory.BSD.RADCOM.Region.CapacityProof

public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.HMat.RegionProof
open Filter Topology
open scoped Quaternion

variable {ι κ η : Type} {I J C D W Z : HMat ι}

/-! ## The compression is a complementary cost of full tangent rank -/

theorem isCost_tcompress {ι : Type} {I C W : HMat ι} (h : I.IsCost C)
    (hp : 0 < I.capacity C W) :
    I.IsCost (I.tcompress C W) := by
  have hs := h.tcompress_rowLE W
  rw [← capacity_tcompress h W, capacity_pos h hs] at hp
  have hh := (hp.tle h.ref_nonneg).pull_le h.tproj_tangent
  rw [zero_pull, ← tcompress, h.tcompress_idem] at hh
  exact ⟨h.ref_nonneg, hh, hs⟩

theorem tproj_rowLE_compress (h : I.IsCost C) (hp : 0 < I.capacity C W) :
    (I.tproj C).RowLE (I.tcompress C W).mat := by
  obtain ⟨Y, hy, hs⟩ := getT h
  apply (tcompress_rowLE_tproj ..).symm_of_rank_le
  apply le_trans _ ((I.tcompress C W).rank_pull_le Y)
  rw [pull_compress hs hy.tangent, rank_tproj h]
  have hf := QMat.isFullCol_of_mul_eq_one ((pos_iff' h hy hs).mp hp).inv_mul
  exact (hf.rank_eq.trans hy.card).ge

theorem rank_tcompress {ι : Type} {I C W : HMat ι} (h : I.IsCost C)
    (hp : 0 < I.capacity C W) :
    C.mat.rank + (I.tcompress C W).mat.rank = I.mat.rank := by
  rw [← ((tproj_rowLE_compress h hp).rank_le.antisymm
    (tcompress_rowLE_tproj ..).rank_le), rank_tproj h]
  exact Nat.add_sub_of_le h.rowLE.rank_le

/-! ## Inverse identities -/

theorem tinv_mul {ι : Type} {I C W : HMat ι} (h : I.IsCost C)
    (hp : 0 < I.capacity C W) :
    (I.tinv C W).mat * W.mat * I.tproj C = I.tproj C := by
  have e : (I.tinv C W).mat * (I.tcompress C W).mat = I.tproj C := by
    rw [mat_tinv, QMat.pinv_mul_self,
      QMat.rowProj_eq_iff.mpr ⟨tcompress_rowLE_tproj .., tproj_rowLE_compress h hp⟩,
      h.tproj_rowProj]
  rwa [tcompress, mat_pull, adj_tproj, ← QMat.mul_assoc, ← QMat.mul_assoc,
    h.tinv_mul_tproj] at e

theorem tinv_mul_apply {ι : Type} {I C W : HMat ι} (h : I.IsCost C)
    (hp : 0 < I.capacity C W)
    {κ : Type} {X : QMat ι κ} (hx : X.ColLE I.mat) (ht : C.mat * X = 0) :
    (I.tinv C W).mat * W.mat * X = X := by
  rw [← tproj_mul hx ht, ← QMat.mul_assoc, tinv_mul h hp]

theorem mul_tinv_apply (h : I.IsCost C) (hp : 0 < I.capacity C W)
    {X : QMat ι κ} (hx : X.ColLE I.mat) (ht : C.mat * X = 0) :
    X.adj * W.mat * (I.tinv C W).mat = X.adj := by
  simpa only [QMat.adj_mul, adj_mat, QMat.mul_assoc] using
    congrArg QMat.adj (tinv_mul_apply h hp hx ht)

theorem col_tproj_mul (h : I.IsCost C) (X : QMat ι κ) :
    (I.tproj C * X).ColLE I.mat ∧ C.mat * (I.tproj C * X) = 0 :=
  h.colLE_tproj.mp (QMat.mul_colLE ..)

theorem adj_tproj_mul {B : QMat ι η} (hb : B.ColLE I.mat)
    {X : QMat ι κ} (ht : C.mat * X = 0) :
    (I.tproj C * X).adj * B = X.adj * B := by
  obtain ⟨R, rfl⟩ := hb
  have e := congrArg QMat.adj (tproj_mul_same I ht)
  rw [QMat.adj_mul, QMat.adj_mul I.mat, adj_mat] at e
  rw [← QMat.mul_assoc, e, QMat.mul_assoc]

theorem tinv_equation {ι : Type} {I C W : HMat ι} (h : I.IsCost C)
    (hw : W.mat.RowLE I.mat) (hp : 0 < I.capacity C W)
    {κ η : Type} {B : QMat ι η} (hb : B.ColLE I.mat)
    {X : QMat ι κ} (ht : C.mat * X = 0) :
    X.adj * W.mat * (I.tinv C W).mat * B = X.adj * B := by
  obtain ⟨hs, hs'⟩ := col_tproj_mul h X
  rw [← adj_tproj_mul (rowLE_iff_colLE.mp hw) ht, mul_tinv_apply h hp hs hs', adj_tproj_mul hb ht]

theorem tinv_tframe {ι : Type} {I C W : HMat ι} (h : I.IsCost C)
    (hp : 0 < I.capacity C W)
    {κ : Type} [Finite κ] {Y : QMat ι κ} (hy : I.IsTFrame C Y)
    (hs : Y.ColLE I.mat) :
    I.tinv C W = (W.pull Y)⁻¹.push Y := by
  obtain ⟨U, hU⟩ : (I.tinv C W).mat.ColLE Y := by
    apply (tinv_colLE_tproj ..).trans
    simpa only [tproj_mul hs hy.tangent] using tproj_span h hy
  have e := mul_tinv_apply h hp hs hy.tangent
  rw [hU, ← QMat.mul_assoc, ← mat_pull] at e
  apply mat_injective
  rw [hU, mat_push, ← e, QMat.mul_assoc, ← QMat.mul_assoc _ (W.pull Y).mat,
    ((pos_iff' h hy hs).mp hp).inv_mul, QMat.one_mul]

theorem sandwich (h : I.IsCost C) (hw : W.mat.RowLE I.mat) (hp : 0 < I.capacity C W)
    [Finite κ] {Y : QMat ι κ} (hy : I.IsTFrame C Y)
    {ν : Type} {A : QMat ι ν} {B : QMat ι η} (ha : A.ColLE I.mat) (hb : B.ColLE I.mat) :
    A.adj * (I.tinv C W).mat * B =
      (Y.adj * A).adj * (W.pull Y)⁻¹.mat * (Y.adj * B) := by
  have e := tproj_mul_same I hy.tangent
  rw [tinv_tframe h hp (tframe_congr h hy e) (col_tproj_mul h Y).1, pull_eq_support hw e,
    ← adj_tproj_mul ha hy.tangent, ← adj_tproj_mul hb hy.tangent]
  simp only [mat_push, QMat.adj_mul, QMat.adj_adj, QMat.mul_assoc]

theorem pull_tinv_tframe {ι : Type} {I C W : HMat ι} (h : I.IsCost C)
    (hw : W.mat.RowLE I.mat) (hp : 0 < I.capacity C W)
    {κ : Type} [Finite κ] {Y : QMat ι κ} (hy : I.IsTFrame C Y)
    {η : Type} {B : QMat ι η} (hb : B.ColLE I.mat) :
    (I.tinv C W).pull B = (W.pull Y)⁻¹.pull (Y.adj * B) :=
  mat_injective (sandwich h hw hp hy hb hb)

theorem pull_tinv_pull {ι : Type} {I C W : HMat ι} (h : I.IsCost C)
    (hw : W.mat.RowLE I.mat) (hp : 0 < I.capacity C W)
    {κ : Type} {X : QMat ι κ} (hx : (I.pull X).mat.rank = I.mat.rank)
    {η : Type} {B : QMat ι η} (hb : B.ColLE I.mat) :
    ((I.pull X).tinv (C.pull X) (W.pull X)).pull (X.adj * B) = (I.tinv C W).pull B := by
  obtain ⟨Y, hy, hs⟩ := getT (h.pull X)
  rw [tinv_tframe (h.pull X) (by rwa [capacity_pull h hw hx]) hy hs,
    pull_tinv_tframe h hw hp (tframe_pull h hx hy) hb, pull_mul W,
    ← pull_adj, ← pull_mul, QMat.adj_mul, QMat.mul_assoc]

theorem tinv_resolvent {ι : Type} {I C W Z : HMat ι} (h : I.IsCost C)
    (hp : 0 < I.capacity C W) (hq : 0 < I.capacity C Z) :
    (I.tinv C W).mat - (I.tinv C Z).mat =
      (I.tinv C W).mat * (Z.mat - W.mat) * (I.tinv C Z).mat := by
  have e := mul_tinv_apply h hq (h.tinv_colLE W) (h.tinv_tangent W)
  rw [adj_mat] at e
  rw [QMat.mul_sub, QMat.sub_mul, e, tinv_mul_apply h hp (h.tinv_colLE Z) (h.tinv_tangent Z)]

theorem tinv_nonneg {ι : Type} {I C W : HMat ι} (h : I.IsCost C)
    (hp : 0 < I.capacity C W) : 0 ≤ I.tinv C W := by
  obtain ⟨Y, hy, hs⟩ := getT h
  rw [tinv_tframe h hp hy hs]
  exact push_nonneg ((pos_iff' h hy hs).mp hp).inv.nonneg _

theorem tinv_antitone {ι : Type} {I C W Z : HMat ι} (h : I.IsCost C)
    (hp : 0 < I.capacity C W) (hle : C.TLe W Z) :
    I.tinv C Z ≤ I.tinv C W := by
  obtain ⟨Y, hy, hs⟩ := getT h
  rw [tinv_tframe h hp hy hs, tinv_tframe h (hp.trans_le (capacity_mono_tle h hle)) hy hs]
  exact push_mono _ (((pos_iff' h hy hs).mp hp).inv_anti (hle.pull_le hy.tangent))

theorem tinv_quad_pos {ι : Type} {I C W : HMat ι} (h : I.IsCost C)
    (hp : 0 < I.capacity C W)
    {v : QRow ι} (hv : v.RowLE I.mat) :
    0 < (I.tinv C W).quad v.adj ↔ ¬v.RowLE C.mat := by
  have hp' := tinv_nonneg h hp
  have iff0 : (I.tinv C W).quad v.adj = 0 ↔ v.RowLE C.mat := by
    rw [quad_eq_zero hp']
    constructor
    · intro he
      have hz : v * (I.tinv C W).mat = 0 := by
        simpa using congrArg QMat.adj he
      have hz' : v * I.tproj C = 0 := by
        rw [← tinv_mul h hp, ← QMat.mul_assoc, ← QMat.mul_assoc, hz, QMat.zero_mul, QMat.zero_mul]
      rw [tproj, QMat.mul_sub, QMat.rowLE_iff_mul_rowProj.mp hv, sub_eq_zero] at hz'
      exact QMat.rowLE_iff_mul_rowProj.mpr hz'.symm
    · intro hc
      simpa using congrArg QMat.adj (hc.mul_eq_zero (h.tinv_tangent W))
  rw [← iff0]
  exact (quad_nonneg hp' _).lt_iff_ne'

/-! ## Critical completion; points -/

theorem capacity_critical {ι : Type} {I C D : HMat ι} (h : I.IsCost C)
    (k : I.IsCost D) (d : Disjoint C.mat.rowSpace D.mat.rowSpace) :
    I.capacity C D = I.relDelta (C + D) := by
  obtain ⟨X, hx, hx', -⟩ := getFS h.nonneg k.nonneg d
  obtain ⟨Y, hy, -⟩ := getT h
  rw [capacity_frame h k.rowLE hx hy, relDelta_frame h.ref_nonneg (h.add k).rowLE (hcat_frame h hx hy),
    pull_split hx' hy.tangent, detP_block_diag]

theorem point_row (h : I.IsCost C) (r : C.mat.rank = I.mat.rank) :
    I.mat.RowLE C.mat :=
  h.rowLE.symm_of_rank_le r.ge

theorem point_proj (h : I.IsCost C) (r : C.mat.rank = I.mat.rank) :
    I.tproj C = 0 :=
  sub_eq_zero.mpr (QMat.rowProj_eq_iff.mpr ⟨point_row h r, h.rowLE⟩)

theorem teq_point {ι : Type} {I C W Z : HMat ι} (h : I.IsCost C)
    (r : C.mat.rank = I.mat.rank)
    (hw : W.mat.RowLE I.mat) (hz : Z.mat.RowLE I.mat) :
    C.TEq W Z :=
  (teq_zero_of_rowLE (hw.trans (point_row h r))).trans (teq_zero_of_rowLE (hz.trans (point_row h r))).symm

theorem capacity_point {ι : Type} {I C : HMat ι} (h : I.IsCost C)
    (r : C.mat.rank = I.mat.rank) (W : HMat ι) :
    I.capacity C W = I.relDelta C := by
  have hz : I.tcompress C W = 0 := by simp [tcompress, point_proj h r]
  rw [← capacity_tcompress h W, hz,
    capacity_critical h (isCost_zero h.ref_nonneg) (by simp), add_zero]

theorem tinv_point {ι : Type} {I C : HMat ι} (h : I.IsCost C)
    (r : C.mat.rank = I.mat.rank) (W : HMat ι) :
    I.tinv C W = 0 := by
  apply mat_injective
  rw [← h.tinv_mul_tproj W, point_proj h r, QMat.mul_zero, mat_zero]

theorem capacity_completion {ι : Type} {I C D : HMat ι} (h : I.IsCost C)
    (k : I.IsCost D) (r : C.mat.rank + D.mat.rank = I.mat.rank)
    (d : Disjoint C.mat.rowSpace D.mat.rowSpace)
    (W : HMat ι) :
    I.capacity (C + D) W = I.capacity C D := by
  rw [capacity_point (h.add k) ((rank_add_eq.mpr d).trans r), capacity_critical h k d]

/-! ## Curves -/

theorem tframe_curve {ι : Type} {I C : HMat ι} (_h : I.IsCost C)
    (r : C.mat.rank + 1 = I.mat.rank)
    {x : QCol ι} (hx : C.mat * x = 0) (hi : 0 < I.quad x) :
    I.IsTFrame C x := by
  exact ⟨by rw [← r]; simp, by rw [pull_col, posDef_scalar]; exact hi, hx⟩

theorem exists_curve_col_in {ι : Type} {I C : HMat ι} (h : I.IsCost C)
    (r : C.mat.rank + 1 = I.mat.rank)
    {K : QField} (hiK : I.EntriesIn K) (hcK : C.EntriesIn K) :
    ∃ x : QCol ι, C.mat * x = 0 ∧ 0 < I.quad x ∧ x.ColLE I.mat ∧ x.EntriesIn K := by
  obtain ⟨x, hx, hs, hxK⟩ := exists_tframe_in (κ := Unit) h hiK hcK (by rw [← r]; simp)
  exact ⟨x, hx.tangent, by simpa only [pull_col, posDef_scalar] using hx.posDef, hs, hxK⟩

theorem exists_curve_col {ι : Type} {I C : HMat ι} (h : I.IsCost C)
    (r : C.mat.rank + 1 = I.mat.rank) :
    ∃ x : QCol ι, C.mat * x = 0 ∧ 0 < I.quad x ∧ x.ColLE I.mat := by
  obtain ⟨x, hx, hi, hs, -⟩ := exists_curve_col_in h r (entries_top _) (entries_top _)
  exact ⟨x, hx, hi, hs⟩

theorem capacity_curve {ι : Type} {I C W : HMat ι} (h : I.IsCost C)
    (r : C.mat.rank + 1 = I.mat.rank)
    (hw : W.mat.RowLE I.mat)
    {x : QCol ι} (hx : C.mat * x = 0) (hi : 0 < I.quad x) :
    I.capacity C W =
      I.capacity C I * max (W.quad x) 0 / I.quad x := by
  rw [capacity_tframe h hw (tframe_curve h r hx hi),
    pull_col, pull_col, detP_scalar, detP_scalar, max_eq_left hi.le]

theorem capacity_curve_supported {ι : Type} {I C : HMat ι} (h : I.IsCost C)
    (r : C.mat.rank + 1 = I.mat.rank) (W : HMat ι)
    {x : QCol ι} (hx : C.mat * x = 0) (hi : 0 < I.quad x) (hs : x.ColLE I.mat) :
    I.capacity C W =
      I.capacity C I * max (W.quad x) 0 / I.quad x := by
  rw [capacity_tframe_supported h W (tframe_curve h r hx hi) hs,
    pull_col, pull_col, detP_scalar, detP_scalar, max_eq_left hi.le]

theorem inv_col {x : QCol ι} (hw : (W.pull x).PosDef) :
    (W.pull x)⁻¹ = scalar (W.quad x)⁻¹ := by
  rw [pull_col, posDef_scalar] at hw
  rw [pull_col, inv_scalar_of_ne_zero hw.ne']

theorem tinv_curve {ι : Type} {I C W : HMat ι} (h : I.IsCost C)
    (r : C.mat.rank + 1 = I.mat.rank)
    (hp : 0 < I.capacity C W)
    {x : QCol ι} (hx : C.mat * x = 0) (hi : 0 < I.quad x) (hs : x.ColLE I.mat) :
    I.tinv C W = (W.quad x)⁻¹ • x.cov := by
  have hf := tframe_curve h r hx hi
  rw [tinv_tframe h hp hf hs, inv_col ((pos_iff' h hf hs).mp hp), scalar_push]

theorem pull_tinv_curve {ι : Type} {I C W : HMat ι} (h : I.IsCost C)
    (r : C.mat.rank + 1 = I.mat.rank)
    (hw : W.mat.RowLE I.mat) (hp : 0 < I.capacity C W)
    {x : QCol ι} (hx : C.mat * x = 0) (hi : 0 < I.quad x)
    {κ : Type} {B : QMat ι κ} (hb : B.ColLE I.mat) :
    (I.tinv C W).pull B = (W.quad x)⁻¹ • (x.adj * B).sq := by
  have hf := tframe_curve h r hx hi
  rw [pull_tinv_tframe h hw hp hf hb, inv_col ((pos_iff h hw hf).mp hp), scalar_pull]

theorem tle_curve {ι : Type} {I C W Z : HMat ι} (h : I.IsCost C)
    (r : C.mat.rank + 1 = I.mat.rank)
    (hw : W.mat.RowLE I.mat) (hz : Z.mat.RowLE I.mat)
    {x : QCol ι} (hx : C.mat * x = 0) (hi : 0 < I.quad x) :
    C.TLe W Z ↔ W.quad x ≤ Z.quad x := by
  rw [tle_iff h hw hz (tframe_curve h r hx hi), pull_col, pull_col, scalar_le]

theorem quad_pos_curve {ι : Type} {I C D : HMat ι} (h : I.IsCost C)
    (r : C.mat.rank + 1 = I.mat.rank)
    (k : I.IsCost D)
    (hn : ¬D.mat.RowLE C.mat)
    {x : QCol ι} (hx : C.mat * x = 0) (hi : 0 < I.quad x) :
    0 < D.quad x := by
  by_contra! hle
  have ht : C.TLe D 0 := (tle_curve h r k.rowLE (QMat.zero_rowLE _) hx hi).mpr (by simpa)
  refine hn (QMat.rowLE_iff_kernel.mpr fun y hy => (quad_eq_zero k.nonneg).mp ?_)
  exact le_antisymm ((ht hy).trans_eq (zero_quad y)) (quad_nonneg k.nonneg y)

end OAI.NumberTheory.BSD.RADCOM.HMat.RegionProof
