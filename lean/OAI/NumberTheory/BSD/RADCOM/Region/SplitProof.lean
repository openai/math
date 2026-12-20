module
import OAI.NumberTheory.BSD.RADCOM.HMat.Tactic
public import OAI.NumberTheory.BSD.RADCOM.Region.InverseProof

public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.HMat.RegionProof
open Filter Topology
open scoped Quaternion

variable {ι κ η : Type} {I J C D W Z : HMat ι}

/-! ## Direct sums of regions (not necessarily orthogonal) -/

theorem row_sum (hi : 0 ≤ I) (hj : 0 ≤ J) {A B : QMat κ ι}
    (ha : A.RowLE I.mat) (hb : B.RowLE J.mat) :
    (A + B).RowLE (I + J).mat :=
  (ha.trans (rowLE_add_left hi hj)).add (hb.trans (rowLE_add_right hi hj))

theorem relDelta_sum (hi : 0 ≤ I) (hj : 0 ≤ J)
    (d : Disjoint I.mat.rowSpace J.mat.rowSpace)
    (hw : W.mat.RowLE I.mat) (hz : Z.mat.RowLE J.mat) :
    (I + J).relDelta (W + Z) = I.relDelta W * J.relDelta Z := by
  obtain ⟨X, hx, hx', -⟩ := getFS hi hj d
  obtain ⟨Y, hy, hy', -⟩ := getFS hj hi d.symm
  rw [relDelta_frame (add_nonneg hi hj) (show (W + Z).mat.RowLE _ from row_sum hi hj hw hz)
      (sum_frame hi hj d hx hy hx' hy'),
    relDelta_frame hi hw hx, relDelta_frame hj hz hy, pull_split hx' hy',
    pull_split (hz.mul_eq_zero hx') (hw.mul_eq_zero hy'), detP_block_diag, detP_block_diag,
    div_mul_div_comm]

theorem capacity_sum {ι : Type} {I J C D W Z : HMat ι} (h : I.IsCost C)
    (k : J.IsCost D) (d : Disjoint I.mat.rowSpace J.mat.rowSpace)
    (hw : W.mat.RowLE I.mat) (hz : Z.mat.RowLE J.mat) :
    (I + J).capacity (C + D) (W + Z) = I.capacity C W * J.capacity D Z := by
  refine tendsto_nhds_unique (tendsto_capacity (h.add_add k) _) ?_
  apply ((tendsto_capacity h W).mul (tendsto_capacity k Z)).congr
  intro t
  rw [smul_add, add_add_add_comm W Z,
    relDelta_sum h.ref_nonneg k.ref_nonneg d (supp_pad h hw t) (supp_pad k hz t),
    rank_add_eq.mpr (disjoint_mono d h.rowLE k.rowLE), pow_add, div_mul_div_comm]

theorem cap_mul_pos (h : I.IsCost C) :
    0 < I.capacity C W * J.capacity D Z ↔ 0 < I.capacity C W ∧ 0 < J.capacity D Z := by
  rw [mul_pos_iff]
  exact or_iff_left (fun ha => ha.1.not_ge (capacity_nonneg h _))

theorem tstrict_sum {ι : Type} {I J C D W Z : HMat ι} (h : I.IsCost C)
    (k : J.IsCost D) (d : Disjoint I.mat.rowSpace J.mat.rowSpace)
    (hw : W.mat.RowLE I.mat) (hz : Z.mat.RowLE J.mat) :
    (I + J).TStrict (C + D) (W + Z) ↔ I.TStrict C W ∧ J.TStrict D Z := by
  have hs : (W + Z).mat.RowLE (I + J).mat := row_sum h.ref_nonneg k.ref_nonneg hw hz
  rw [← capacity_pos (h.add_add k) hs, capacity_sum h k d hw hz,
    cap_mul_pos h, capacity_pos h hw, capacity_pos k hz]

theorem factor_split (h : I.IsCost C) (k : J.IsCost D)
    (d : Disjoint I.mat.rowSpace J.mat.rowSpace)
    [Finite κ] [Finite η] {X : QMat ι κ} {Y : QMat ι η}
    (hx : J.mat * X = 0) (hy : I.mat * Y = 0) :
    factor (I + J) (C + D) (X.hcat Y) = factor I C X * factor J D Y := by
  unfold factor
  rw [capacity_sum h k d (.refl _) (.refl _), pull_split hx hy, detP_block_diag, div_mul_div_comm]

/-! ## Cross term -/

theorem adj_row {B : QMat ι κ} (hc : B.ColLE I.mat) : B.adj.RowLE I.mat := by
  simpa only [adj_mat] using hc.adj

theorem row_cross (hi : 0 ≤ I) (hj : 0 ≤ J)
    (hw : W.mat.RowLE I.mat) (hz : Z.mat.RowLE J.mat)
    {B : QMat ι ι} (hc : B.ColLE I.mat) (hr : B.RowLE J.mat) :
    (W + Z + (2 : ℝ) • B.herm).mat.RowLE (I + J).mat := by
  have he : ((2 : ℝ) • B.herm).mat = B.adj + B := by hmat
  rw [mat_add, he]
  exact (row_sum hi hj hw hz).add (row_sum hi hj (adj_row hc) hr)

theorem pull_cross (hw : W.mat.RowLE I.mat) (hz : Z.mat.RowLE J.mat)
    {B : QMat ι ι} (hc : B.ColLE I.mat) (hr : B.RowLE J.mat)
    {X : QMat ι κ} {Y : QMat ι η} (hx : J.mat * X = 0) (hy : I.mat * Y = 0) :
    (W + Z + (2 : ℝ) • B.herm).pull (X.hcat Y) =
      (W.pull X).block (X.adj * B * Y) (Z.pull Y) := by
  rw [add_pull, pull_split (hz.mul_eq_zero hx) (hw.mul_eq_zero hy)]
  hmat [hr.mul_eq_zero hx, (adj_row hc).mul_eq_zero hy]

theorem row_sub_corr (hz : Z.mat.RowLE J.mat) {B : QMat ι ι} (hr : B.RowLE J.mat)
    (V : HMat ι) : (Z - V.pull B).mat.RowLE J.mat :=
  hz.sub ((V.pull_rowLE B).trans hr)

theorem schur_frame (h : I.IsCost C) (hw : W.mat.RowLE I.mat)
    (hp : 0 < I.capacity C W) (Z : HMat ι)
    {B : QMat ι ι} (hc : B.ColLE I.mat)
    [Finite κ] {X : QMat ι κ} (hx : I.IsTFrame C X) (Y : QMat ι η) :
    (W.pull X).schur (X.adj * B * Y) (Z.pull Y) = (Z - (I.tinv C W).pull B).pull Y := by
  rw [schur, sub_pull, pull_tinv_tframe h hw hp hx hc, pull_mul]

theorem capacity_schur {ι : Type} {I J C D W Z : HMat ι} (h : I.IsCost C)
    (k : J.IsCost D) (d : Disjoint I.mat.rowSpace J.mat.rowSpace)
    (hw : W.mat.RowLE I.mat) (hz : Z.mat.RowLE J.mat)
    {B : QMat ι ι} (hc : B.ColLE I.mat) (hr : B.RowLE J.mat) :
    (I + J).capacity (C + D) (W + Z + (2 : ℝ) • B.herm) =
      I.capacity C W * J.capacity D (Z - (I.tinv C W).pull B) := by
  obtain ⟨X, hx, hx', -⟩ := getTS h k.ref_nonneg d
  obtain ⟨Y, hy, hy', -⟩ := getTS k h.ref_nonneg d.symm
  rw [formula (h.add_add k) (row_cross h.ref_nonneg k.ref_nonneg hw hz hc hr)
      (sum_tframe h k d hx hy hx' hy'),
    formula h hw hx, formula k (row_sub_corr hz hr _) hy,
    factor_split h k d hx' hy', pull_cross hw hz hc hr hx' hy', detP_block, mul_mul_mul_comm]
  by_cases hp : (W.pull X).PosDef
  · rw [schur_frame h hw ((pos_iff h hw hx).mpr hp) Z hc hx]
  · rw [detP_of_not_posDef hp, mul_zero, zero_mul, zero_mul]

theorem tstrict_schur {ι : Type} {I J C D W Z : HMat ι} (h : I.IsCost C)
    (k : J.IsCost D) (d : Disjoint I.mat.rowSpace J.mat.rowSpace)
    (hw : W.mat.RowLE I.mat) (hz : Z.mat.RowLE J.mat)
    {B : QMat ι ι} (hc : B.ColLE I.mat) (hr : B.RowLE J.mat) :
    (I + J).TStrict (C + D) (W + Z + (2 : ℝ) • B.herm) ↔
      I.TStrict C W ∧ J.TStrict D (Z - (I.tinv C W).pull B) := by
  rw [← capacity_pos (h.add_add k) (row_cross h.ref_nonneg k.ref_nonneg hw hz hc hr),
    capacity_schur h k d hw hz hc hr, cap_mul_pos h, capacity_pos h hw,
    capacity_pos k (row_sub_corr hz hr _)]

/-! ## Inverse splitting -/

theorem pull_inv_block [Finite ι] [Finite κ] {A : HMat ι} {B : QMat ι κ} {G : HMat κ}
    (ha : A.PosDef) (hs : (A.schur B G).PosDef) (X : QMat ι η) (Y : QMat κ η) :
    (A.block B G)⁻¹.pull (X.vcat Y) =
      A⁻¹.pull X + (A.schur B G)⁻¹.pull (Y - B.adj * A⁻¹.mat * X) := by
  rw [inv_block ha.isUnit hs.isUnit, correction]
  hmat

theorem frame_rhs {ν : Type} {R : QMat ι κ} {S : QMat ι η}
    (hr : J.mat * R = 0) (hs : I.mat * S = 0)
    {X Y : QMat ι ν} (hx : X.ColLE I.mat) (hy : Y.ColLE J.mat) :
    (R.hcat S).adj * (X + Y) = (R.adj * X).vcat (S.adj * Y) := by
  hmat [(adj_row hx).mul_eq_zero hs, (adj_row hy).mul_eq_zero hr]

theorem corr_frame (h : I.IsCost C) (hw : W.mat.RowLE I.mat)
    (hp : 0 < I.capacity C W)
    {B : QMat ι ι} (hc : B.ColLE I.mat)
    [Finite κ] {R : QMat ι κ} (hr : I.IsTFrame C R) (S : QMat ι η)
    {ν : Type} {X : QMat ι ν} (hx : X.ColLE I.mat) :
    S.adj * (B.adj * (I.tinv C W).mat * X) =
      (R.adj * B * S).adj * (W.pull R)⁻¹.mat * (R.adj * X) := by
  rw [sandwich h hw hp hr hc hx, QMat.adj_mul]
  simp only [QMat.adj_mul, QMat.mul_assoc]

theorem pull_tinv_schur {ι : Type} {I J C D W Z : HMat ι} (h : I.IsCost C)
    (k : J.IsCost D) (d : Disjoint I.mat.rowSpace J.mat.rowSpace)
    (hw : W.mat.RowLE I.mat) (hz : Z.mat.RowLE J.mat)
    {B : QMat ι ι} (hc : B.ColLE I.mat) (hr : B.RowLE J.mat)
    (hp : 0 < (I + J).capacity (C + D) (W + Z + (2 : ℝ) • B.herm))
    {κ : Type} {X Y : QMat ι κ} (hx : X.ColLE I.mat) (hy : Y.ColLE J.mat) :
    ((I + J).tinv (C + D) (W + Z + (2 : ℝ) • B.herm)).pull (X + Y) =
      (I.tinv C W).pull X +
        (J.tinv D (Z - (I.tinv C W).pull B)).pull (Y - B.adj * (I.tinv C W).mat * X) := by
  obtain ⟨R, ha, ha', -⟩ := getTS h k.ref_nonneg d
  obtain ⟨S, hs, hs', -⟩ := getTS k h.ref_nonneg d.symm
  have hp' := hp
  rw [capacity_schur h k d hw hz hc hr, cap_mul_pos h] at hp'
  have hpd : ((W.pull R).schur (R.adj * B * S) (Z.pull S)).PosDef := by
    rw [schur_frame h hw hp'.1 Z hc ha]
    exact (pos_iff k (row_sub_corr hz hr _) hs).mp hp'.2
  have hb : B.adj.ColLE J.mat := by simpa only [adj_mat] using hr.adj
  have hxy := (hx.trans (rowLE_iff_colLE.mp (rowLE_add_left h.ref_nonneg k.ref_nonneg))).add
    (hy.trans (rowLE_iff_colLE.mp (rowLE_add_right h.ref_nonneg k.ref_nonneg)))
  rw [pull_tinv_tframe (h.add_add k) (row_cross h.ref_nonneg k.ref_nonneg hw hz hc hr)
      hp (sum_tframe h k d ha hs ha' hs') hxy,
    pull_tinv_tframe h hw hp'.1 ha hx,
    pull_tinv_tframe k (row_sub_corr hz hr _) hp'.2 hs
      (hy.sub ((hb.mul_right _).mul_right X)),
    frame_rhs ha' hs' hx hy, pull_cross hw hz hc hr ha' hs',
    pull_inv_block ((pos_iff h hw ha).mp hp'.1) hpd, schur_frame h hw hp'.1 Z hc ha,
    QMat.mul_sub, corr_frame h hw hp'.1 hc ha S hx]

theorem pull_tinv_sum {ι : Type} {I J C D W Z : HMat ι} (h : I.IsCost C)
    (k : J.IsCost D) (d : Disjoint I.mat.rowSpace J.mat.rowSpace)
    (hw : W.mat.RowLE I.mat) (hz : Z.mat.RowLE J.mat)
    (hp : 0 < I.capacity C W) (hq : 0 < J.capacity D Z)
    {κ : Type} {X Y : QMat ι κ} (hx : X.ColLE I.mat) (hy : Y.ColLE J.mat) :
    ((I + J).tinv (C + D) (W + Z)).pull (X + Y) =
      (I.tinv C W).pull X + (J.tinv D Z).pull Y := by
  have ht : 0 < (I + J).capacity (C + D) (W + Z) := by
    rw [capacity_sum h k d hw hz]
    exact mul_pos hp hq
  have he : (0 : QMat ι ι).herm = 0 := by hmat
  simpa [he] using pull_tinv_schur h k d hw hz (B := 0) (QMat.zero_colLE _) (QMat.zero_rowLE _)
    (by simpa [he]) hx hy

theorem pull_self_if (hw : W.mat.RowLE I.mat) {X : QMat ι ι}
    (hx : I.mat * X = I.mat) : W.pull X = W := by
  obtain ⟨A, ha⟩ := hw
  apply pull_eq_self_of_mul_eq
  rw [ha, QMat.mul_assoc, hx]

theorem tinv_sum_orthogonal {ι : Type} {I J C D W Z : HMat ι} (h : I.IsCost C)
    (k : J.IsCost D) (d : I.mat * J.mat = 0)
    (hw : W.mat.RowLE I.mat) (hz : Z.mat.RowLE J.mat)
    (hp : 0 < I.capacity C W) (hq : 0 < J.capacity D Z) :
    (I + J).tinv (C + D) (W + Z) = I.tinv C W + J.tinv D Z := by
  have hs (A : HMat ι) : A.mat.rowProj.ColLE A.mat := by
    rw [rowProj_eq_colProj]
    exact QMat.colLE_colProj.mp (.refl _)
  have h₁ := (hs J).mul_eq_zero d
  have h₂ := (hs I).mul_eq_zero (show J.mat * I.mat = 0 from by
    simpa using congrArg QMat.adj d)
  have hd := QMat.disjoint_rowSpace_iff_split.mpr ⟨_, QMat.mul_rowProj _, h₂⟩
  have e : (I + J).mat * (I.mat.rowProj + J.mat.rowProj) = (I + J).mat := by
    rw [mat_add, QMat.add_mul, QMat.mul_add, QMat.mul_add, h₁, h₂, add_zero, zero_add,
      QMat.mul_rowProj, QMat.mul_rowProj]
  rw [← pull_self_if ((h.add_add k).tinv_rowLE (W + Z)) e,
    pull_tinv_sum h k hd hw hz hp hq (hs I) (hs J),
    pull_rowProj (h.tinv_rowLE _), pull_rowProj (k.tinv_rowLE _)]

end OAI.NumberTheory.BSD.RADCOM.HMat.RegionProof
