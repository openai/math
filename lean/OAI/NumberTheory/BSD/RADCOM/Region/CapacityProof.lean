module
public import OAI.NumberTheory.BSD.RADCOM.Region.FramesProof
public import OAI.NumberTheory.BSD.RADCOM.HMat.LDLDet

public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.HMat.RegionProof
open Filter Topology
open scoped Quaternion

variable {ι κ η : Type} {I J C D W Z : HMat ι}

/-! ## Relative determinant -/

theorem relDelta_nonneg {ι : Type} (I : HMat ι) (W : HMat ι) : 0 ≤ I.relDelta W := by
  rw [relDelta]
  exact div_nonneg (detP_nonneg _) (detP_nonneg _)

theorem relDelta_self {ι : Type} {I : HMat ι} (hi : 0 ≤ I) : I.relDelta I = 1 := by
  rw [relDelta]
  exact div_self (detP_pos.mpr (ref_spec hi).1.posDef).ne'

theorem relDelta_pos {ι : Type} {I W : HMat ι} (hi : 0 ≤ I) (hw : W.mat.RowLE I.mat) :
    0 < I.relDelta W ↔ I.Strict W := by
  rw [relDelta, div_pos_iff_of_pos_right (detP_pos.mpr (ref_spec hi).1.posDef), detP_pos]
  exact (strict_iff_posDef hi hw (ref_spec hi).1).symm

theorem relDelta_frame {ι : Type} {I W : HMat ι} (hi : 0 ≤ I) (hw : W.mat.RowLE I.mat)
    {κ : Type} [Finite κ] {X : QMat ι κ} (hx : I.IsFrame X) :
    I.relDelta W = (W.pull X).detP / (I.pull X).detP := by
  obtain ⟨U, hU⟩ := frame_span hi hx I.refFrame
  have card := hx.card.trans (ref_spec hi).1.card.symm
  rw [relDelta, div_eq_div_iff (detP_pos.mpr (ref_spec hi).1.posDef).ne'
    (detP_pos.mpr hx.posDef).ne', pull_eq_support hw hU, pull_eq_of_mul_eq hU,
    pull_mul, pull_mul, detP_pull _ _ card, detP_pull _ _ card]
  ring

theorem pull_compress {X : QMat ι κ} (hs : X.ColLE I.mat) (hw : C.mat * X = 0)
    (W : HMat ι) : (I.tcompress C W).pull X = W.pull X := by
  rw [tcompress, ← pull_mul, tproj_mul hs hw]

theorem pull_compress_zero {X : QMat ι κ} (hs : X.ColLE I.mat) (W : HMat ι) :
    (I.tcompress 0 W).pull X = W.pull X :=
  pull_compress hs (by simp) W

theorem relDelta_compress (hi : 0 ≤ I) (W : HMat ι) :
    I.relDelta (I.tcompress 0 W) = I.relDelta W := by
  rw [relDelta, relDelta, pull_compress_zero (ref_spec hi).2]

theorem relDelta_frame_supported {ι : Type} {I : HMat ι} (hi : 0 ≤ I) (W : HMat ι)
    {κ : Type} [Finite κ] {X : QMat ι κ} (hx : I.IsFrame X) (hs : X.ColLE I.mat) :
    I.relDelta W = (W.pull X).detP / (I.pull X).detP := by
  rw [← relDelta_compress hi W, relDelta_frame hi ((isCost_zero hi).tcompress_rowLE W) hx,
    pull_compress_zero hs]

/-! ## Limit calculation

Instead of scaling both rows and columns, pivot on the tangent block by
the **unconditional**, truncated determinant Schur formula. This leaves
a simple homogeneous limit in the normal block.
-/

theorem tendsto_detP [Finite ι] (C W : HMat ι) :
    Tendsto (fun t : ℝ => (W + t • C).detP / t ^ Nat.card ι) atTop (𝓝 C.detP) := by
  have hw : Tendsto (fun t : ℝ => t⁻¹ • W + C) atTop (𝓝 C) := by
    simpa only [zero_smul, zero_add] using
      (tendsto_inv_atTop_zero (𝕜 := ℝ) |>.smul_const W).add_const C
  apply (continuous_detP.continuousAt.tendsto.comp hw).congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  change (t⁻¹ • W + C).detP = _
  rw [show t⁻¹ • W + C = t⁻¹ • (W + t • C) by rw [smul_add, inv_smul_smul₀ ht.ne'],
    detP_smul (inv_nonneg.mpr ht.le), inv_pow, div_eq_inv_mul]

theorem tendsto_hcat [Finite κ] [Finite η] (W : HMat ι) (X : QMat ι κ)
    {Y : QMat ι η} (hy : C.mat * Y = 0) :
    Tendsto (fun t : ℝ => ((W + t • C).pull (X.hcat Y)).detP / t ^ Nat.card κ)
      atTop (𝓝 ((C.pull X).detP * (W.pull Y).detP)) := by
  let S := (W.pull Y).schur (X.adj * W.mat * Y).adj (W.pull X)
  rw [mul_comm]
  apply ((tendsto_detP (C.pull X) S).const_mul _).congr
  intro t
  have hb : X.adj * (W + t • C).mat * Y = X.adj * W.mat * Y := by
    rw [QMat.mul_assoc, QMat.mul_assoc _ W.mat, mat_add, mat_smul,
      QMat.add_mul, QMat.smul_mul, hy, smul_zero, add_zero]
  have hs : S + t • C.pull X =
      (W.pull Y).schur (X.adj * W.mat * Y).adj ((W + t • C).pull X) := by
    unfold S schur
    rw [add_pull, smul_pull]
    abel
  rw [pull_hcat, hb, (teq_add_smul C W t).pull_eq hy, detP_block', hs, mul_div_assoc]

theorem supp_pad (h : I.IsCost C) (hw : W.mat.RowLE I.mat) (t : ℝ) :
    (W + t • C).mat.RowLE I.mat :=
  hw.add (h.rowLE.smul t)

theorem compress_pad (h : I.IsCost C) (W : HMat ι) (t : ℝ) :
    I.tcompress 0 (W + t • C) = I.tcompress 0 W + t • C := by
  have hc := tcompress_zero_cost h.rowLE
  unfold tcompress at *
  rw [add_pull, smul_pull, hc]

theorem tendsto_capacity_formula (h : I.IsCost C) (W : HMat ι) [Finite κ] [Finite η]
    {X : QMat ι κ} {Y : QMat ι η} (hx : C.IsFrame X) (hy : I.IsTFrame C Y) :
    Tendsto (fun t : ℝ => I.relDelta (W + t • C) / t ^ C.mat.rank) atTop
      (𝓝 ((C.pull X).detP * ((I.tcompress 0 W).pull Y).detP /
        (I.pull (X.hcat Y)).detP)) := by
  apply ((tendsto_hcat (I.tcompress 0 W) X hy.tangent).div_const _).congr
  intro t
  rw [← relDelta_compress h.ref_nonneg,
    relDelta_frame h.ref_nonneg ((isCost_zero h.ref_nonneg).tcompress_rowLE _) (hcat_frame h hx hy),
    compress_pad h, hx.card, div_right_comm]

theorem tendsto_capacity {ι : Type} {I C : HMat ι} (h : I.IsCost C) (W : HMat ι) :
    Tendsto (fun t : ℝ => I.relDelta (W + t • C) / t ^ C.mat.rank)
      atTop (𝓝 (I.capacity C W)) := by
  obtain ⟨X, hx, -⟩ := getF h.nonneg
  obtain ⟨Y, hy, -⟩ := getT h
  have ht := tendsto_capacity_formula h W hx hy
  rwa [capacity, ht.limUnder_eq]

theorem capacity_zero_cost {ι : Type} (I : HMat ι) (W : HMat ι) :
    I.capacity 0 W = I.relDelta W := by
  simp [capacity]
  exact tendsto_const_nhds.limUnder_eq

theorem capacity_frame {ι : Type} {I C W : HMat ι} (h : I.IsCost C)
    (hw : W.mat.RowLE I.mat)
    {κ η : Type} [Finite κ] [Finite η] {X : QMat ι κ} {Y : QMat ι η}
    (hx : C.IsFrame X) (hy : I.IsTFrame C Y) :
    I.capacity C W =
      (C.pull X).detP * (W.pull Y).detP / (I.pull (X.hcat Y)).detP := by
  rw [capacity, (tendsto_capacity_formula h W hx hy).limUnder_eq, tcompress_zero_cost hw]

theorem capacity_frame_supported {ι : Type} {I C : HMat ι} (h : I.IsCost C)
    (W : HMat ι)
    {κ η : Type} [Finite κ] [Finite η] {X : QMat ι κ} {Y : QMat ι η}
    (hx : C.IsFrame X) (hy : I.IsTFrame C Y) (hs : Y.ColLE I.mat) :
    I.capacity C W =
      (C.pull X).detP * (W.pull Y).detP / (I.pull (X.hcat Y)).detP := by
  rw [capacity, (tendsto_capacity_formula h W hx hy).limUnder_eq, pull_compress_zero hs]

theorem capacity_self_pos {ι : Type} {I C : HMat ι} (h : I.IsCost C) : 0 < I.capacity C I := by
  obtain ⟨X, hx, -⟩ := getF h.nonneg
  obtain ⟨Y, hy, hs⟩ := getT h
  rw [capacity_frame_supported h I hx hy hs]
  exact div_pos (mul_pos (detP_pos.mpr hx.posDef) (detP_pos.mpr hy.posDef))
    (detP_pos.mpr (hcat_frame h hx hy).posDef)

/-- Normalizing constant for a tangent frame. -/
@[expose] def factor (I C : HMat ι) [Finite κ] (Y : QMat ι κ) : ℝ :=
  I.capacity C I / (I.pull Y).detP

theorem factor_pos (h : I.IsCost C) [Finite κ] {Y : QMat ι κ} (hy : I.IsTFrame C Y) :
    0 < factor I C Y :=
  div_pos (capacity_self_pos h) (detP_pos.mpr hy.posDef)

theorem factor_eq (h : I.IsCost C) [Finite κ] [Finite η]
    {X : QMat ι κ} {Y : QMat ι η} (hx : C.IsFrame X) (hy : I.IsTFrame C Y) :
    factor I C Y = (C.pull X).detP / (I.pull (X.hcat Y)).detP := by
  rw [factor, capacity_frame h (.refl _) hx hy, div_right_comm,
    mul_div_cancel_right₀ _ (detP_pos.mpr hy.posDef).ne']

theorem formula (h : I.IsCost C) (hw : W.mat.RowLE I.mat)
    [Finite κ] {Y : QMat ι κ} (hy : I.IsTFrame C Y) :
    I.capacity C W = factor I C Y * (W.pull Y).detP := by
  obtain ⟨X, hx, -⟩ := getF h.nonneg
  rw [capacity_frame h hw hx hy, factor_eq h hx hy, div_mul_eq_mul_div]

theorem formula' (h : I.IsCost C) (W : HMat ι)
    [Finite κ] {Y : QMat ι κ} (hy : I.IsTFrame C Y) (hs : Y.ColLE I.mat) :
    I.capacity C W = factor I C Y * (W.pull Y).detP := by
  obtain ⟨X, hx, -⟩ := getF h.nonneg
  rw [capacity_frame_supported h W hx hy hs, factor_eq h hx hy, div_mul_eq_mul_div]

theorem capacity_tframe {ι : Type} {I C W : HMat ι} (h : I.IsCost C)
    (hw : W.mat.RowLE I.mat)
    {κ : Type} [Finite κ] {Y : QMat ι κ} (hy : I.IsTFrame C Y) :
    I.capacity C W =
      I.capacity C I * (W.pull Y).detP / (I.pull Y).detP := by
  rw [formula h hw hy, factor, div_mul_eq_mul_div]

theorem capacity_tframe_supported {ι : Type} {I C : HMat ι} (h : I.IsCost C)
    (W : HMat ι)
    {κ : Type} [Finite κ] {Y : QMat ι κ} (hy : I.IsTFrame C Y)
    (hs : Y.ColLE I.mat) :
    I.capacity C W =
      I.capacity C I * (W.pull Y).detP / (I.pull Y).detP := by
  rw [formula' h W hy hs, factor, div_mul_eq_mul_div]

theorem capacity_tcompress {ι : Type} {I C : HMat ι} (h : I.IsCost C) (W : HMat ι) :
    I.capacity C (I.tcompress C W) = I.capacity C W := by
  obtain ⟨Y, hy, hs⟩ := getT h
  rw [formula' h _ hy hs, formula' h W hy hs, pull_compress hs hy.tangent]

theorem capacity_compress (h : I.IsCost C) (W : HMat ι) :
    I.capacity C (I.tcompress 0 W) = I.capacity C W := by
  obtain ⟨Y, hy, hs⟩ := getT h
  rw [formula' h _ hy hs, formula' h W hy hs, pull_compress_zero hs]

/-! ## Positivity -/

theorem capacity_nonneg {ι : Type} {I C : HMat ι} (h : I.IsCost C) (W : HMat ι) : 0 ≤ I.capacity C W := by
  obtain ⟨Y, hy, hs⟩ := getT h
  rw [formula' h W hy hs]
  exact mul_nonneg (factor_pos h hy).le (detP_nonneg _)

theorem pos_iff (h : I.IsCost C) (hw : W.mat.RowLE I.mat)
    [Finite κ] {Y : QMat ι κ} (hy : I.IsTFrame C Y) :
    0 < I.capacity C W ↔ (W.pull Y).PosDef := by
  rw [formula h hw hy, mul_pos_iff_of_pos_left (factor_pos h hy), detP_pos]

theorem pos_iff' (h : I.IsCost C)
    [Finite κ] {Y : QMat ι κ} (hy : I.IsTFrame C Y) (hs : Y.ColLE I.mat) :
    0 < I.capacity C W ↔ (W.pull Y).PosDef := by
  rw [formula' h W hy hs, mul_pos_iff_of_pos_left (factor_pos h hy), detP_pos]

theorem capacity_pos_of_tstrict {ι : Type} {I C W : HMat ι} (h : I.IsCost C) (hp : I.TStrict C W) :
    0 < I.capacity C W := by
  obtain ⟨Y, hy, hs⟩ := getT h
  exact (pos_iff' h hy hs).mpr (posDef_of_tstrict hp hy)

theorem capacity_pos {ι : Type} {I C W : HMat ι} (h : I.IsCost C) (hw : W.mat.RowLE I.mat) :
    0 < I.capacity C W ↔ I.TStrict C W := by
  refine ⟨fun hp => ?_, capacity_pos_of_tstrict h⟩
  obtain ⟨t, ht, htp⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_capacity h W).eventually (lt_mem_nhds hp))).exists
  exact ⟨t, (relDelta_pos h.ref_nonneg (supp_pad h hw t)).mp
    ((div_pos_iff_of_pos_right (pow_pos ht _)).mp htp)⟩

theorem capacity_eq_zero {ι : Type} {I C W : HMat ι} (h : I.IsCost C) (hw : W.mat.RowLE I.mat) :
    I.capacity C W = 0 ↔ ¬I.TStrict C W := by
  rw [← capacity_pos h hw, not_lt]
  exact eq_comm.trans (capacity_nonneg h W).ge_iff_eq.symm

theorem capacity_eq_zero_of_quad {ι : Type} {I C W : HMat ι} (h : I.IsCost C)
    (hw : W.mat.RowLE I.mat)
    {x : QCol ι} (hx : C.mat * x = 0) (hix : 0 < I.quad x)
    (hwx : W.quad x ≤ 0) :
    I.capacity C W = 0 :=
  (capacity_eq_zero h hw).mpr (fun hp => (tstrict_quad hp hx hix).not_ge hwx)

theorem tstrict_iff_posDef {ι : Type} {I C W : HMat ι} (h : I.IsCost C)
    (hw : W.mat.RowLE I.mat)
    {κ : Type} [Finite κ] {Y : QMat ι κ} (hy : I.IsTFrame C Y) :
    I.TStrict C W ↔ (W.pull Y).PosDef :=
  (capacity_pos h hw).symm.trans (pos_iff h hw hy)

theorem tstrict_iff_quad {ι : Type} {I C W : HMat ι} (h : I.IsCost C)
    (hw : W.mat.RowLE I.mat) :
    I.TStrict C W ↔
      ∀ x : QCol ι, C.mat * x = 0 → 0 < I.quad x → 0 < W.quad x := by
  obtain ⟨Y, hy, -⟩ := getT h
  exact ⟨fun hp _ => tstrict_quad hp, fun hq =>
    (tstrict_iff_posDef h hw hy).mpr (posDef_tframe_of_quad hy hq)⟩

theorem tstrict_mono {ι : Type} {I C W Z : HMat ι} (h : I.IsCost C)
    (hz : Z.mat.RowLE I.mat) (hp : I.TStrict C W) (hle : C.TLe W Z) :
    I.TStrict C Z :=
  (tstrict_iff_quad h hz).mpr fun _ ht hx => (tstrict_quad hp ht hx).trans_le (hle ht)

theorem eventually_le_padding {ι : Type} {I C W Z : HMat ι} (h : I.IsCost C)
    (hw : W.mat.RowLE I.mat) (hz : Z.mat.RowLE I.mat)
    (hle : C.TLe W Z) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, W ≤ Z + ε • I + t • C := by
  have hs : I.TStrict C (Z + ε • I - W) := by
    refine tstrict_mono h ((hz.add ((QMat.RowLE.refl _).smul ε)).sub hw)
      ((strict_smul_self I he).tstrict C) ?_
    intro x hx
    rw [sub_quad, add_quad, le_sub_iff_add_le, add_comm]
    exact add_le_add (hle hx) le_rfl
  filter_upwards [hs.eventually_strict h.nonneg] with t ht
  rw [← sub_nonneg, add_sub_right_comm]
  exact ht.nonneg h.ref_nonneg

theorem tstrict_mono_cost {ι : Type} {I C D W : HMat ι} (_h : I.IsCost C)
    (k : I.IsCost D) (hle : C.mat.RowLE D.mat) (hp : I.TStrict C W) :
    I.TStrict D W := by
  obtain ⟨s, hs⟩ := hp
  obtain ⟨t, -, ht⟩ := exists_le_smul_of_rowLE (A := s • C) k.nonneg (hle.smul s)
  exact ⟨t, hs.mono (add_le_add le_rfl ht)⟩

theorem capacity_pos_mono_cost {ι : Type} {I C D W : HMat ι} (h : I.IsCost C)
    (k : I.IsCost D) (hle : C.mat.RowLE D.mat) (hp : 0 < I.capacity C W) :
    0 < I.capacity D W := by
  have hs := (isCost_zero h.ref_nonneg).tcompress_rowLE W
  rw [← capacity_compress h W, capacity_pos h hs] at hp
  rw [← capacity_compress k W, capacity_pos k hs]
  exact tstrict_mono_cost h k hle hp

theorem capacity_mono_tle {ι : Type} {I C W Z : HMat ι} (h : I.IsCost C) (hle : C.TLe W Z) :
    I.capacity C W ≤ I.capacity C Z := by
  obtain ⟨Y, hy, hs⟩ := getT h
  rw [formula' h W hy hs, formula' h Z hy hs]
  exact mul_le_mul_of_nonneg_left (detP_mono (hle.pull_le hy.tangent)) (factor_pos h hy).le

theorem capacity_mono {ι : Type} {I C W Z : HMat ι} (h : I.IsCost C) (hle : W ≤ Z) :
    I.capacity C W ≤ I.capacity C Z :=
  capacity_mono_tle h (.of_le hle)

theorem capacity_congr {ι : Type} {I C W Z : HMat ι} (h : I.IsCost C) (he : C.TEq W Z) :
    I.capacity C W = I.capacity C Z :=
  (capacity_mono_tle h he.tle).antisymm (capacity_mono_tle h he.symm.tle)

/-! ## Scaling and changes of coordinates -/

theorem capacity_smul {ι : Type} {I C : HMat ι} (h : I.IsCost C) (W : HMat ι) {s : ℝ} (hs : 0 ≤ s) :
    I.capacity C (s • W) =
      s ^ (I.mat.rank - C.mat.rank) * I.capacity C W := by
  obtain ⟨Y, hy, hy'⟩ := getT h
  rw [formula' h _ hy hy', formula' h W hy hy', smul_pull, detP_smul hs, hy.card]
  exact mul_left_comm ..

theorem capacity_change_ref {ι : Type} {I J C : HMat ι} (h : I.IsCost C)
    (hj : 0 ≤ J) (hs : I.mat.rowSpace = J.mat.rowSpace)
    (W : HMat ι) :
    I.capacity C W = I.relDelta J * J.capacity C W := by
  have k : J.IsCost C := ⟨hj, h.nonneg, h.rowLE.trans (rowLE_of_eq hs)⟩
  obtain ⟨X, hx, -⟩ := getF h.nonneg
  obtain ⟨Y, hy, hy'⟩ := getT h
  have hyj := change_ref hj hs hy
  rw [relDelta_frame h.ref_nonneg (rowLE_of_eq hs.symm) (hcat_frame h hx hy),
    capacity_frame_supported h W hx hy hy',
    capacity_frame_supported k W hx hyj (hy'.trans (colLE_of_eq hs))]
  have hp := detP_pos.mpr (hcat_frame k hx hyj).posDef
  rw [div_mul_eq_mul_div, mul_div_cancel₀ _ hp.ne']

theorem capacity_change_cost {ι : Type} {I C D : HMat ι} (h : I.IsCost C)
    (hd : 0 ≤ D) (hs : C.mat.rowSpace = D.mat.rowSpace)
    (W : HMat ι) :
    I.capacity D W = C.relDelta D * I.capacity C W := by
  have hs' := rowLE_of_eq hs.symm
  have k : I.IsCost D := ⟨h.ref_nonneg, hd, hs'.trans h.rowLE⟩
  obtain ⟨X, hx, -⟩ := getF h.nonneg
  obtain ⟨Y, hy, hy'⟩ := getT h
  rw [relDelta_frame h.nonneg hs' hx, capacity_frame_supported h W hx hy hy',
    capacity_frame_supported k W (change_frame hd hs hx) (change_cost hs hy) hy',
    ← mul_div_assoc, ← mul_assoc, div_mul_cancel₀ _ (detP_pos.mpr hx.posDef).ne']

theorem relDelta_smul_self (hi : 0 ≤ I) {s : ℝ} (hs : 0 ≤ s) :
    I.relDelta (s • I) = s ^ I.mat.rank := by
  have hx := (ref_spec hi).1
  rw [relDelta, smul_pull, detP_smul hs, hx.card,
    mul_div_cancel_right₀ _ (detP_pos.mpr hx.posDef).ne']

theorem capacity_smul_cost {ι : Type} {I C : HMat ι} (h : I.IsCost C) (W : HMat ι) {s : ℝ} (hs : 0 < s) :
    I.capacity (s • C) W = s ^ C.mat.rank * I.capacity C W := by
  rw [capacity_change_cost h (smul_nonneg hs.le h.nonneg)
    (QMat.rowSpace_smul hs.ne' C.mat).symm, relDelta_smul_self h.nonneg hs.le]

theorem capacity_pull {ι : Type} {I C W : HMat ι} (h : I.IsCost C)
    (hw : W.mat.RowLE I.mat)
    {κ : Type} {X : QMat ι κ} (hx : (I.pull X).mat.rank = I.mat.rank) :
    (I.pull X).capacity (C.pull X) (W.pull X) = I.capacity C W := by
  have k := h.pull X
  obtain ⟨A, ha, -⟩ := getF k.nonneg
  obtain ⟨Y, hy, -⟩ := getT k
  rw [capacity_frame k (pull_region_rowLE h.ref_nonneg hw _) ha hy,
    capacity_frame h hw (frame_pull (rank_pull_cost h hx) ha) (tframe_pull h hx hy),
    ← QMat.mul_hcat, pull_mul, pull_mul, pull_mul]

/-! ## Coordinate reference -/

theorem frame_diag (s : Finset ι) : (diagId s).IsFrame (QMat.pick s).adj :=
  ⟨by simp [QMat.rank_diagId],
   by rw [pull_adj, ← restr_eq, restr_diagId]; exact posDef_one⟩

theorem relDelta_diagId {ι : Type} (s : Finset ι) (W : HMat ι) :
    (diagId s).relDelta W = (W.restr s).detP := by
  have hs : (QMat.pick s).RowLE (diagId s).mat := QMat.rowLE_diagId.mpr (QMat.cols_pick s)
  rw [relDelta_frame_supported (diagId_nonneg s) W (frame_diag s)
      (by simpa only [adj_mat] using hs.adj),
    pull_adj, pull_adj, ← restr_eq, ← restr_eq, restr_diagId, detP_one, div_one]

theorem strict_diagId {ι : Type} {W : HMat ι} {s : Finset ι} (hw : W.On s) :
    (diagId s).Strict W ↔ W.PosDefOn s := by
  have hs : W.mat.RowLE (diagId s).mat := QMat.rowLE_diagId.mpr hw.mat.2
  rw [strict_iff_posDef (diagId_nonneg s) hs (frame_diag s), pull_adj, ← restr_eq, posDef_restr_iff]

theorem frame_one [Finite ι] : (1 : HMat ι).IsFrame (1 : QMat ι ι) :=
  ⟨QMat.rank_one.symm, by rw [pull_one]; exact posDef_one⟩

theorem relDelta_one {ι : Type} [Finite ι] (W : HMat ι) : relDelta 1 W = W.detP := by
  rw [relDelta_frame_supported posDef_one.nonneg W frame_one (.refl _),
    pull_one, pull_one, detP_one, div_one]

theorem strict_one {ι : Type} {W : HMat ι} [Finite ι] : Strict 1 W ↔ W.PosDef := by
  have hs : W.mat.RowLE (1 : HMat ι).mat := ⟨_, (QMat.mul_one _).symm⟩
  rw [← relDelta_pos posDef_one.nonneg hs, relDelta_one, detP_pos]

end OAI.NumberTheory.BSD.RADCOM.HMat.RegionProof
