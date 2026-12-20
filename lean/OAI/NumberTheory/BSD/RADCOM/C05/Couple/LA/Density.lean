module

public import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Response
import OAI.NumberTheory.BSD.RADCOM.C05.Couple.SlotBasic
public import OAI.NumberTheory.BSD.RADCOM.Region.Theory

/-!
# Extension from dense tests to all widths, with padding

The padded spectator slot can be changed, even changing the complementary
region. Indeed compare when active widths strictly increase; the total
(detached) widths will be ordered after making the old spectator width small.
Thus ordinary density on the active region suffices.

Any test on active + pad region already splits as active width + width on a
suitable complementary pad, by shorting.

-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05.Couple

open Filter Topology
open scoped Classical

variable {k : Kinds}

namespace Density

section Split

variable [HMat.RegionTheory]

theorem shape_split {a s : Shape k} (h : a.Fits s) :
    ∃ b d, a.Same b ∧ b + d = s ∧ b.Apart d := by
  have hc : s.I.IsCost a.I := ⟨s.nonneg, a.nonneg, h⟩
  let T := s.I.tinv a.I s.I
  have ht : k.Width false T := HMat.Graded.tinv s.width a.width s.width
  let d : Shape k := ⟨T.pull s.I.mat,
    HMat.pull_nonneg (hc.tinv_nonneg hc.capacity_self_pos) _,
    HMat.Graded.pull ht s.width⟩
  let P := T.mat * s.I.mat
  have pt : P * s.I.tproj a.I = s.I.tproj a.I :=
    hc.tinv_mul hc.capacity_self_pos
  have de : d.I.mat = s.I.mat * P := by
    simp [d, P, QMat.mul_assoc]
  let Q := s.I.mat.rowProj - P
  let B := s.I - d.I
  have be : B.mat = s.I.mat * Q := by
    simp [B, Q, QMat.mul_sub, de]
  have aq : a.I.mat * Q = a.I.mat := by
    have : a.I.mat * T.mat = 0 := hc.tinv_tangent _
    simp [Q, QMat.mul_sub, h.mul_rowProj, P, ← QMat.mul_assoc, this]
  have ba : B.mat.RowLE a.I.mat := by
    have ht0 : B.mat * s.I.tproj a.I = 0 := by
      change (s.I.mat - d.I.mat) * _ = 0
      rw [QMat.sub_mul, de, QMat.mul_assoc, pt, sub_self]
    have hs : B.mat.RowLE s.I.mat := by
      rw [HMat.rowLE_iff_colLE, be]
      exact QMat.mul_colLE ..
    rw [HMat.tproj, QMat.mul_sub, hs.mul_rowProj, sub_eq_zero] at ht0
    exact QMat.rowLE_iff_mul_rowProj.mpr ht0.symm
  have ab : a.I.mat.RowLE B.mat := by
    simpa only [aq, ← be] using h.mul_right Q
  have bq : B.mat * Q = B.mat := by
    obtain ⟨C, he⟩ := ba
    rw [he, QMat.mul_assoc, aq]
  have bn : 0 ≤ B := by
    have he : s.I.pull Q = B := by
      apply HMat.ext
      have had := congrArg QMat.adj be
      simp only [QMat.adj_mul, HMat.adj_mat] at had
      rw [HMat.mat_pull, ← had, bq]
    exact he ▸ HMat.pull_nonneg s.nonneg Q
  refine ⟨⟨B, bn, s.width.sub d.width⟩, d, ⟨ab, ba⟩, Shape.ext (sub_add_cancel ..),
    QMat.disjoint_rowSpace_iff_split.mpr ⟨Q, bq, ?_⟩⟩
  have : d.I.mat = s.I.mat - B.mat := (sub_sub_cancel ..).symm
  rw [this, QMat.sub_mul, bq, ← be, sub_self]

theorem slot_split {A R S : Slot k} (hr : R.pair = 0)
    (hi : (A + R).Independent) (hs : (A + R).Same S) :
    ∃ L D, A.Same L ∧ D.pair = 0 ∧ S.Same (L + D) ∧ (L + D).width = S.width := by
  obtain ⟨b, d, hab, he, ha⟩ :=
    shape_split ((Shape.fits_add_left A.shape R.shape).trans hs.shape.fits)
  let L := A.rewidth b.I
  obtain ⟨hl, hle⟩ : A.Same L ∧ L.shape = b := Slot.rewidth_spec hab
  have hsum : (L + Slot.bare d).shape = S.shape := by
    rw [Slot.shape_add, hle, Slot.shape_bare, he]
  have hin : (L + Slot.bare d).Independent :=
    Slot.independent_add_bare (hi.left.congr hl) (hle.symm ▸ ha)
  refine ⟨L, Slot.bare d, hl, Slot.pair_bare _,
    ⟨.of_eq hsum.symm, ?_, ?_⟩, congrArg Shape.I hsum⟩
  · rw [← hs.pair, Slot.pair_add, Slot.pair_add, hr, Slot.pair_bare, hl.pair]
  · rw [← (hi.congr hs).dim, ← hin.dim, hsum]

end Split

/-! ## Changing pads -/

variable {L M D E : Slot k}
variable {ad : Slot k → Prop} {v : Slot k → Slot k → ℝ}

theorem split_volume (r : Response ad v)
    (hd : D.pair = 0) (h : ad (L + D)) : v (L + D) 0 = v L D := by
  have hf : v D L = 1 := r.full (by rwa [add_comm]) hd
  have h0 : ad (L + D + 0) := by rwa [add_zero]
  apply le_antisymm
  · simpa using r.split_upper h0
  · simpa [hf] using r.split_lower h0

theorem scaled (L : Slot k) (q : ℚ) (hq : 0 < (q : ℝ)) :
    ∃ L', L.Same L' ∧ L'.width = (q : ℝ) • L.width :=
  ⟨_, Slot.rewidth_strict
    (by rw [Rat.cast_smul_eq_qsmul]; exact L.valid_width.rat_smul q)
    (L.width.strict_smul_self hq)⟩

theorem pad_mono (r : Response ad v)
    (hd : D.pair = 0) (he : E.pair = 0) (h : ad (L + D))
    (hLM : L.Same M) (hs : (L + D).Same (M + E))
    (hp : L.width.Strict (M.width - L.width)) :
    v L D ≤ v M E := by
  have hm := hLM.symm
  obtain ⟨b, hb, hbe⟩ :=
    (M.valid_width.sub hm.valid_width).exists_same (hm.strict.trans hp)
  have hs' : D.shape.Fits (b + E.shape) :=
    ((Shape.fits_add_right _ _).trans hs.shape.fits).trans
      (hb.add (.refl E.shape)).fits
  obtain ⟨e, he0, he'⟩ := Shape.fits_iff_strict.mp hs'
  obtain ⟨q, hq, hqe⟩ := exists_rat_btwn he0
  obtain ⟨D', hd', hw⟩ := scaled D q hq
  have ha' := hd'.add_left L
  have h' := r.change h ha'
  rw [r.spectator h hd', ← split_volume r (hd'.pair.symm.trans hd) h',
    ← split_volume r he (r.change h hs)]
  apply r.mono (by rwa [add_zero]) (ha'.symm.trans hs)
  rw [Slot.width_add, hw, Slot.width_add, ← le_sub_iff_add_le', add_sub_right_comm]
  rw [Shape.I_add, hbe] at he'
  refine le_trans ?_ he'
  rw [← sub_nonneg, ← sub_smul]
  exact smul_nonneg (sub_nonneg.mpr hqe.le) D.nonneg

/-! ## Determinant prediction -/

@[expose] public def pred (c : ℝ) (L : Slot k) : ℝ :=
  L.width.relDelta (L.width + c • L.pair)

variable [HMat.RegionTheory]

public theorem pred_unpaired (c : ℝ) (hd : L.pair = 0) : pred c L = 1 := by
  rw [pred, hd, smul_zero, add_zero, HMat.relDelta_self L.nonneg]

public theorem pred_add (c : ℝ) (hi : (L + M).Independent) :
    pred c (L + M) = pred c L * pred c M := by
  have hw (L : Slot k) : (L.width + c • L.pair).mat.RowLE L.width.mat :=
    (QMat.RowLE.refl _).add (L.pairing.rowLE.smul c)
  have h := (HMat.isCost_zero L.nonneg).capacity_sum
    (HMat.isCost_zero M.nonneg) hi.apart (hw L) (hw M)
  simp only [add_zero, HMat.capacity_zero_cost] at h
  rw [pred, Slot.width_add, Slot.pair_add, smul_add, add_add_add_comm, h]
  rfl

public theorem pred_sum {ι : Type*} (c : ℝ) (s : Finset ι) (f : ι → Slot k)
    (hi : (∑ i ∈ s, f i).Independent) :
    pred c (∑ i ∈ s, f i) = ∏ i ∈ s, pred c (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using pred_unpaired (L := (0 : Slot k)) c rfl
  | @insert i s h ih =>
    rw [Finset.sum_insert h] at hi ⊢
    rw [pred_add c hi, ih hi.right, Finset.prod_insert h]

theorem continuous_relDelta (L : Slot k) : Continuous L.width.relDelta := by
  rw [← funext (HMat.capacity_zero_cost L.width)]
  exact (HMat.isCost_zero L.nonneg).continuous_capacity

/-- Dense tests on active region. -/
@[expose] public def Thick (A : Slot k) (test : Slot k → Prop) : Prop :=
  ∀ L, A.Same L → L.width ∈ closure {W | ∃ S, A.Same S ∧ test S ∧ W = S.width}

variable {A : Slot k} {test : Slot k → Prop}

theorem pred_near (L : Slot k) (c : ℝ) {U : Set ℝ} (h : U ∈ 𝓝 (pred c L)) :
    ∃ V, IsOpen V ∧ L.width ∈ V ∧
      ∀ M, L.Same M → M.width ∈ V → pred c M ∈ U := by
  let p := fun W => L.width.relDelta (W + c • L.pair) / L.width.relDelta W
  have hp : ContinuousAt p L.width := by
    have hc := continuous_relDelta L
    exact (hc.continuousAt.comp (continuousAt_id.add continuousAt_const)).div
      hc.continuousAt (by simp [HMat.relDelta_self L.nonneg])
  have he (M : Slot k) (hM : L.Same M) : pred c M = p M.width := by
    apply (eq_div_iff hM.relDelta_pos.ne').mpr
    rw [mul_comm, hM.pair]
    exact (hM.shape.relDelta _).symm
  rw [he L (.refl _)] at h
  obtain ⟨V, hv, ho, hl⟩ := mem_nhds_iff.mp (hp h)
  exact ⟨V, ho, hl, fun M hm hm' => (he M hm).symm ▸ (show p _ ∈ U from hv hm')⟩

theorem neighbors (ht : Thick A test) (hL : A.Same L) (c : ℝ)
    {U : Set ℝ} (h : U ∈ 𝓝 (pred c L)) :
    (∃ M, A.Same M ∧ test M ∧ pred c M ∈ U ∧ M.width.Strict (L.width - M.width)) ∧
    (∃ M, A.Same M ∧ test M ∧ pred c M ∈ U ∧ L.width.Strict (M.width - L.width)) := by
  obtain ⟨V, ho, hL', hv⟩ := pred_near L c h
  have hscale : {t : ℝ | 0 < t ∧ t • L.width ∈ V} ∈ 𝓝 1 :=
    inter_mem (Ioi_mem_nhds one_pos)
      ((continuous_id'.smul continuous_const).continuousAt (ho.mem_nhds (by simpa)))
  obtain ⟨a, b, ⟨ha, hb⟩, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hscale
  have aux (t : ℚ) (ht' : (t : ℝ) ∈ Set.Ioo a b) (f : HMat ℕ → HMat ℕ)
      (hc : Continuous f)
      (hp : L.width.Strict (f ((t : ℝ) • L.width)))
      (hsupp : ∀ M, L.Same M → (f M.width).mat.RowLE L.width.mat) :
      ∃ M, A.Same M ∧ test M ∧ pred c M ∈ U ∧ L.width.Strict (f M.width) := by
    obtain ⟨ht0, htv⟩ := hs ht'
    obtain ⟨N, hN, he⟩ := scaled L t ht0
    rw [← he] at htv hp
    have hopen : IsOpen {W | 0 < L.width.relDelta (f W)} :=
      isOpen_lt continuous_const ((continuous_relDelta L).comp hc)
    obtain ⟨W, ⟨hw, hp'⟩, M, hm, hm', rfl⟩ :=
      mem_closure_iff.mp (ht N (hL.trans hN)) _ (ho.inter hopen)
        ⟨htv, (HMat.relDelta_pos L.nonneg (hsupp _ hN)).mpr hp⟩
    have hlm := hL.symm.trans hm
    exact ⟨M, hm, hm', hv M hlm hw,
      (HMat.relDelta_pos L.nonneg (hsupp _ hlm)).mp hp'⟩
  constructor
  · obtain ⟨t, hta, ht1⟩ := exists_rat_btwn ha
    obtain ⟨M, hm, ht, hu, hp⟩ :=
      aux t ⟨hta, ht1.trans hb⟩ (L.width - ·) (continuous_const.sub continuous_id)
        (by simpa [sub_smul] using L.width.strict_smul_self (sub_pos.mpr ht1))
        (fun M h => (L.valid_width.sub h.valid_width).rowLE)
    exact ⟨M, hm, ht, hu, (hm.symm.trans hL).strict.trans hp⟩
  · obtain ⟨t, ht1, htb⟩ := exists_rat_btwn hb
    exact aux t ⟨ha.trans ht1, htb⟩ (· - L.width) (continuous_id.sub continuous_const)
      (by simpa [sub_smul] using L.width.strict_smul_self (sub_pos.mpr ht1))
      (fun M h => (h.valid_width.sub L.valid_width).rowLE)

/-- If prediction holds on dense tests on active slot, it holds everywhere,
including after changing widths involving pad. -/
public theorem extend {R S : Slot k}
    (ht : Thick A test) (hr : R.pair = 0) (hs : (A + R).Same S)
    {ι : Type*} [Nonempty ι] {l : Filter ι} {ad : ι → Slot k → Prop}
    {v : ι → Slot k → Slot k → ℝ} {c : ℝ}
    (r : ∀ i, Response (ad i) (v i)) (ha : ∀ i, ad i (A + R))
    (h : ∀ M, A.Same M → test M → Tendsto (fun i => v i M R) l (𝓝 (pred c M))) :
    Tendsto (fun i => v i S 0) l (𝓝 (pred c S)) := by
  have i := Classical.ofNonempty (α := ι)
  have hi := (r i).independent (ha i)
  obtain ⟨L, D, hL, hd, hs', he⟩ := slot_split hr hi hs
  have hld := hs.trans hs'
  have ha' (i) := (r i).change (ha i) hld
  have pe : pred c S = pred c L := calc
    pred c S = pred c (L + D) := by rw [pred, pred, hs'.pair, he]
    _ = pred c L := by rw [pred_add c (hi.congr hld), pred_unpaired c hd, mul_one]
  have ve (i) : v i S 0 = v i L D := by
    rw [← split_volume (r i) hd (ha' i)]
    exact le_antisymm
      ((r i).mono (by rw [add_zero]; exact (r i).change (ha i) hs) hs' he.ge)
      ((r i).mono (by rw [add_zero]; exact ha' i) hs'.symm he.le)
  rw [pe, funext ve]
  apply tendsto_order.2
  constructor
  · intro b hb
    obtain ⟨M, hm, hm', hp, hlt⟩ := (neighbors ht hL c (Ioi_mem_nhds hb)).1
    filter_upwards [(h M hm hm').eventually (lt_mem_nhds (show b < _ from hp))] with i hi
    have g := hm.add_right R
    exact hi.trans_le (pad_mono (r i) hr hd ((r i).change (ha i) g)
      (hm.symm.trans hL) (g.symm.trans hld) hlt)
  · intro b hb
    obtain ⟨M, hm, hm', hp, hlt⟩ := (neighbors ht hL c (Iio_mem_nhds hb)).2
    filter_upwards [(h M hm hm').eventually (gt_mem_nhds (show _ < b from hp))] with i hi
    exact lt_of_le_of_lt (pad_mono (r i) hd hr (ha' i)
      (hL.symm.trans hm) (hld.symm.trans (hm.add_right R)) hlt) hi

end Density

end OAI.NumberTheory.BSD.RADCOM.C05.Couple
