module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Ferry.BridgeFair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal

/-!
# Early slab, ports and coordinate clocks
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Ferry

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching
open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

/-!
## Topology of the early slab

We use the P chart throughout, except for the F Scri. Compactness at
spatial infinity will be needed only in slices controlled by v or t,
and truncated in F. Thus all closed-set statements for the F chart are
relative to the open set x < 0.6.
-/

section
open SmoothBranching.Extensions
open Kerr

variable {b : Ferry} {z : V 4}

lemma wall_lt : wallX < 0.6 := by norm_num [wallX]

lemma six_two : (0.6 : ℝ) < 2 := by norm_num

lemma open_strip : IsOpen strip := isOpen_Ioo.preimage continuous_x

lemma cont_time : Continuous (fun z : V 4 => z 0) := continuous_apply _

lemma closed_deck : IsClosed deck :=
  (isClosed_Ici.preimage cont_time).inter (isClosed_Icc.preimage continuous_x)

lemma closed_minus : IsClosed b.minus :=
  (isClosed_Ici.preimage cont_time).inter (isClosed_singleton.preimage continuous_x)

lemma deck_lt (hz : z ∈ deck) : x z < 0.6 := hz.2.2.trans_lt wall_lt

lemma face_all (hz : x z = 0) : z ∈ b.allF := by
  rcases le_total (z 0) 0 with ht|ht
  · exact .inl ⟨ht, .inl hz⟩
  · exact .inr ⟨ht, hz.ge, hz.le.trans wallX_pos.le⟩

lemma x_earlyP (hz : z ∈ b.earlyP) : x z ∈ Ico 0 0.6 := hz.2.1

lemma x_earlyF (hz : z ∈ b.earlyF) : x z ∈ Ico 0 0.6 :=
  hz.2.elim (fun h => ⟨h.ge, h.le.trans_lt (by norm_num)⟩)
    (fun h => ⟨h.1.1.le, h.1.2⟩)

lemma compact_of_profile {s : Set (V 4)} (a c : ℝ) (hs : IsClosed s)
    (hp : ∀ z ∈ s, z 0 ∈ Icc a c ∧ 0 ≤ x z) : IsCompact s := by
  let f : ℝ × V 3 → V 4 := fun y => tx y.1 y.2
  have hf : Continuous f := continuous_fst.tx continuous_snd
  have hc : IsCompact (Icc a c) := isCompact_Icc
  refine ((hc.prod (isCompact_rad_le 2)).image hf).of_isClosed_subset hs ?_
  intro z hz
  exact ⟨(z 0, sp z), ⟨(hp z hz).1, sub_nonneg.mp (hp z hz).2⟩, tx_sp z⟩

lemma earlyP_t (hz : z ∈ b.earlyP) (hs : z ∈ strip) : b.toF z 0 ≤ 0 :=
  hz.2.2.2.resolve_left hs.1.ne'

lemma earlyF_back (hz : z ∈ b.earlyF) (hs : z ∈ strip) : b.toP z ∈ b.earlyP :=
  (hz.2.resolve_left hs.1.ne').2

namespace Change
variable (h : b.Change)
include h

lemma f_strip (hz : z ∈ strip) : b.toF z ∈ strip := by
  change x _ ∈ Ioo _ _
  rw [h.toF_x hz]
  exact hz

lemma p_strip (hz : z ∈ strip) : b.toP z ∈ strip := by
  change x _ ∈ Ioo _ _
  rw [h.toP_x hz]
  exact hz

lemma f_early (hz : z ∈ b.earlyP) (hs : z ∈ strip) : b.toF z ∈ b.earlyF :=
  ⟨earlyP_t hz hs, .inr ⟨h.f_strip hs, (h.toP_toF hs).symm ▸ hz⟩⟩

lemma early_iff (hs : z ∈ strip) : b.toF z ∈ b.earlyF ↔ z ∈ b.earlyP :=
  ⟨fun hz => h.toP_toF hs ▸ earlyF_back hz (h.f_strip hs),
    fun hz => h.f_early hz hs⟩
end Change

lemma bottom_iff (hz : z ∈ b.earlyP) : z ∈ b.bottom ↔ z 0 = b.v0 := by
  refine ⟨fun hb => hb.1, fun hb => ⟨hb, hz.2.1.2.trans six_two, hz.2.1.1, ?_⟩⟩
  rw [← hb]
  exact sub_nonneg.mp hz.2.2.1

namespace Basin
variable (h : b.Basin)
include h

lemma earlier (hs : z ∈ strip) : b.toF z 0 < z 0 := by
  have ht := h.advanced (h.f_strip hs)
  rwa [h.toP_toF hs] at ht

lemma closed_earlyP : IsClosed b.earlyP := by
  apply isClosed_of_closure_subset
  intro z hz
  have hq := mem_closure_iff_frequently.mp hz
  have hv : b.v0 ≤ z 0 := ge_of_tendsto_of_frequently cont_time.continuousAt
    (hq.mono fun _ hy => hy.1)
  have hx : x z ∈ Icc 0 0.6 := isClosed_Icc.mem_of_frequently_of_tendsto
    (hq.mono fun _ hy => Ico_subset_Icc_self hy.2.1) continuous_x.continuousAt
  have h2 := hx.2.trans_lt six_two
  have hl : 0 ≤ b.lag z := ge_of_tendsto_of_frequently (h.lag hv h2)
    (hq.mono fun _ hy => hy.2.2.1)
  have hx' := (sub_nonneg.mp hl).trans_lt (h.wide hv (rad_ang h2)).2
  refine ⟨hv, ⟨hx.1, hx'⟩, hl, ?_⟩
  rcases hx.1.eq_or_lt with he|hp
  · exact .inl he.symm
  have hs : z ∈ strip := ⟨hp, hx'⟩
  exact .inr (le_of_tendsto_of_frequently
    (cont_time.continuousAt.tendsto.comp (h.toF_cd hs).continuousAt)
    ((hq.and_eventually (open_strip.mem_nhds hs)).mono fun _ hy => earlyP_t hy.1 hy.2))

lemma closed_deckP : IsClosed {z ∈ strip | b.toF z ∈ deck} := by
  apply isClosed_of_closure_subset
  intro z hz
  have hq := mem_closure_iff_frequently.mp hz
  have hx : x z ∈ Icc 0 wallX := isClosed_Icc.mem_of_frequently_of_tendsto
    (hq.mono fun _ hy => h.toF_x hy.1 ▸ hy.2.2) continuous_x.continuousAt
  rcases hx.1.eq_or_lt with he|hp
  · obtain ⟨y, hy, hy'⟩ := (hq.and_eventually (eventually_nhdsWithin_iff.mp
      (h.retarded_lim he.symm (eventually_lt_atBot 0)))).exists
    exact (hy.2.1.not_gt (hy' hy.1)).elim
  have hs : z ∈ strip := ⟨hp, hx.2.trans_lt wall_lt⟩
  exact ⟨hs, closed_deck.mem_of_frequently_of_tendsto
    (hq.mono fun _ hy => hy.2) (h.toF_cd hs).continuousAt⟩

lemma closure_earlyF (hx : x z < 0.6) (hz : z ∈ closure b.earlyF) : z ∈ b.earlyF := by
  have hq := mem_closure_iff_frequently.mp hz
  have ht : z 0 ≤ 0 := le_of_tendsto_of_frequently cont_time.continuousAt
    (hq.mono fun _ hy => hy.1)
  have hx' : 0 ≤ x z := ge_of_tendsto_of_frequently continuous_x.continuousAt
    (hq.mono fun _ hy => (x_earlyF hy).1)
  rcases hx'.eq_or_lt with he|hp
  · exact ⟨ht, .inl he.symm⟩
  have hs : z ∈ strip := ⟨hp, hx⟩
  refine ⟨ht, .inr ⟨hs, ?_⟩⟩
  exact h.closed_earlyP.mem_of_frequently_of_tendsto
    ((hq.and_eventually (open_strip.mem_nhds hs)).mono fun _ hy => earlyF_back hy.1 hy.2)
    (h.toP_cd hs).continuousAt

lemma bottom_sub : b.bottom ⊆ b.earlyP := by
  rintro z ⟨hv, h2, hx0, hx⟩
  rw [← hv] at hx
  have hx' := hx.trans_lt (h.wide hv.ge (rad_ang h2)).2
  refine ⟨hv.ge, ⟨hx0, hx'⟩, sub_nonneg.mpr hx, ?_⟩
  rcases hx0.eq_or_lt with he|hp
  · exact .inl he.symm
  exact .inr ((h.earlier ⟨hp, hx'⟩).le.trans (hv.le.trans h.start.le))

lemma minus_sub : b.minus ⊆ b.earlyP := by
  rintro z ⟨hv, hx⟩
  refine ⟨hv, ⟨hx.ge, hx.le.trans_lt (by norm_num)⟩, sub_nonneg.mpr ?_, .inl hx⟩
  exact (hx.le.trans (by norm_num : (0:ℝ) ≤ 0.4)).trans
    (h.wide hv (rad_ang (hx.le.trans_lt (by norm_num)))).1.le

lemma bottom_val {n} (hn : rad n = 1) : b.height b.v0 n ∈ Ioo 0 0.6 :=
  Ioo_subset_Ioo_left (by norm_num) (h.wide le_rfl hn)

lemma compact_bottom : IsCompact b.bottom := by
  refine compact_of_profile b.v0 b.v0 ?_
    (fun _ hb => ⟨⟨hb.1.ge, hb.1.le⟩, hb.2.2.1⟩)
  have he : b.bottom = b.earlyP ∩ {z : V 4 | z 0 = b.v0} :=
    Subset.antisymm (fun _ hb => ⟨h.bottom_sub hb, hb.1⟩)
      (fun _ hb => (bottom_iff hb.1).mpr hb.2)
  rw [he]
  exact h.closed_earlyP.inter (isClosed_singleton.preimage cont_time)

lemma ch_deep (hz : z ∈ b.ch) : 0.4 < x z :=
  (h.wide hz.1.1 (rad_ang (hz.1.2.1.2.trans six_two))).1.trans_le
    (sub_eq_zero.mp hz.2).le

lemma ch_strip : b.ch ⊆ strip :=
  fun _ hz => ⟨lt_trans (by norm_num) (h.ch_deep hz), hz.1.2.1.2⟩

lemma top_sub : b.top ⊆ b.earlyF := by
  rintro z ⟨hd, ht, hx⟩
  refine ⟨ht.le, ?_⟩
  rcases hd.2.1.eq_or_lt with he|hp
  · exact .inl he.symm
  have hs : z ∈ strip := ⟨hp, deck_lt hd⟩
  have hs' := h.p_strip hs
  refine .inr ⟨hs, h.start.le.trans (hd.1.trans (h.advanced hs).le),
    ⟨hs'.1.le, hs'.2⟩, (h.profile hs ht).1.mpr hx, .inr ?_⟩
  rw [h.toF_toP hs, ht]

lemma top_iff (hz : z ∈ b.earlyF) : z ∈ b.top ↔ z 0 = 0 := by
  refine ⟨fun ht => ht.2.1, fun ht => ?_⟩
  have hf := h.edge (rad_ang ((x_earlyF hz).2.trans six_two))
  have hx : x z ≤ b.f (ang z) := by
    rcases hz.2 with he | ⟨hs, hp⟩
    · exact he.le.trans hf.1.le
    · exact (h.profile hs ht).1.mp hp.2.2.1
  exact ⟨⟨ht.ge, (x_earlyF hz).1, hx.trans hf.2.le⟩, ht, hx⟩

lemma top_lt (hz : z ∈ b.top) : x z < wallX :=
  hz.2.2.trans_lt (h.edge (rad_ang ((deck_lt hz.1).trans six_two))).2

lemma earlyF_deck : b.earlyF ∩ deck = b.top :=
  Subset.antisymm (fun _ hz => (h.top_iff hz.1).mpr (hz.1.1.antisymm hz.2.1))
    (fun _ hz => ⟨h.top_sub hz, hz.1⟩)

lemma compact_top : IsCompact b.top := by
  refine compact_of_profile 0 0 ?_
    (fun _ ht => ⟨⟨ht.2.1.ge, ht.2.1.le⟩, ht.1.2.1⟩)
  rw [← h.earlyF_deck]
  apply isClosed_of_closure_subset
  intro z hz
  have hd := closed_deck.closure_subset (closure_mono inter_subset_right hz)
  exact ⟨h.closure_earlyF (deck_lt hd) (closure_mono inter_subset_left hz), hd⟩

lemma ch_top (hz : z ∈ deck) : z ∈ b.topCH ↔ z ∈ strip ∧ b.toP z ∈ b.ch := by
  constructor
  · rintro ⟨-, ht, he⟩
    have hs : z ∈ strip :=
      ⟨(h.edge (rad_ang ((deck_lt hz).trans six_two))).1.trans_le he.ge, deck_lt hz⟩
    exact ⟨hs, earlyF_back (h.top_sub ⟨hz, ht, he.le⟩) hs, (h.profile hs ht).2.mpr he⟩
  · rintro ⟨hs, hp, hl⟩
    have ht' := earlyP_t hp (h.p_strip hs)
    rw [h.toF_toP hs] at ht'
    have ht := ht'.antisymm hz.1
    exact ⟨hz, ht, (h.profile hs ht).2.mp hl⟩

/-- No additional boundary at the early F-face. -/
lemma face_near (hx : x z = 0) :
    ∀ᶠ y in 𝓝 z, 0 ≤ x y → y 0 ≤ 0 → y ∈ b.earlyF := by
  filter_upwards [continuous_x.continuousAt.eventually
    (gt_mem_nhds (hx.le.trans_lt (by norm_num : (0:ℝ) < 0.4))),
    eventually_nhdsWithin_iff.mp (h.advanced_lim hx (eventually_ge_atTop b.v0))]
    with y hy hv h0 ht
  refine ⟨ht, ?_⟩
  rcases h0.eq_or_lt with he|hp
  · exact .inl he.symm
  change x y < 0.4 at hy
  have hs : y ∈ strip := ⟨hp, hy.trans (by norm_num)⟩
  have hs' := h.p_strip hs
  have hw := h.wide (hv hs) (rad_ang (hs'.2.trans six_two))
  exact .inr ⟨hs, hv hs, ⟨hs'.1.le, hs'.2⟩,
    sub_nonneg.mpr ((h.toP_x hs).le.trans (hy.trans hw.1).le),
    .inr (by rwa [h.toF_toP hs])⟩

end Basin

lemma Guides.compact_ch (h : b.Guides) : IsCompact b.ch := by
  rw [← h.ray_bij.image_eq]
  refine ((isCompact_rad_eq _).prod isCompact_Icc).image_of_continuousOn ?_
  rintro ⟨n, s⟩ ⟨hn, hs⟩
  exact (h.ray_cd hs hn).continuousAt.continuousWithinAt

end

/-!
## Conversions for causal tests
-/

section
open Kerr

variable {b : Ferry} {z : V 4}

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

section
variable {M N : Mfd 4} {g : Lor M} {h : Lor N} {u : M} {f f' : M → ℝ}

lemma WeakAt.congr (hf : WeakAt g f u) (he : f' =ᶠ[𝓝 u] f) : WeakAt g f' u :=
  ⟨⟨hf.1.cdAt.congr_of_eventuallyEq he, by rw [jac_congr he]; exact hf.1.nonneg⟩,
    by rw [jac_congr he]; exact hf.2⟩

lemma temporal_congr (hf : g.TemporalAt f u) (he : f' =ᶠ[𝓝 u] f) :
    g.TemporalAt f' u :=
  ⟨hf.cdAt.congr_of_eventuallyEq he, by rw [jac_congr he]; exact hf.pos⟩

variable {e : OpenPartialHomeomorph M N} {k : ℕ∞ω}

lemma sendTemporal [Lor.PathTheory] (hi : g.LocalIso h k e.source e.target e)
    (hu : u ∈ e.source) (hf : g.TemporalAt f u) :
    h.TemporalAt (f ∘ e.symm) (e u) :=
  hi.symm.pull_temporalAt (e.map_source hu) ((e.left_inv hu).symm ▸ hf)

lemma sendWTime (hi : g.LocalIso h k e.source e.target e)
    (hu : u ∈ e.source) (hf : g.WTimeAt f u) :
    h.WTimeAt (f ∘ e.symm) (e u) := by
  have ht := e.map_source hu
  have hc := hi.symm.cdAt_one ht
  have hw : g.WTimeAt f (e.symm (e u)) := (e.left_inv hu).symm ▸ hf
  refine ⟨hw.cdAt.comp (M := N) (N := M) (P := line) _ hc, fun v hv => ?_⟩
  rw [jac_comp _ hw.cdAt hc, ← Matrix.mulVec_mulVec]
  exact hw.nonneg _ ((hi.symm.causal_iff ht).mpr hv)

lemma sendWeak (hi : g.LocalIso h k e.source e.target e)
    (hu : u ∈ e.source) (hf : WeakAt g f u) :
    WeakAt h (f ∘ e.symm) (e u) := by
  refine ⟨sendWTime hi hu hf.1, ?_⟩
  have ht := e.map_source hu
  have hw : WeakAt g f (e.symm (e u)) := (e.left_inv hu).symm ▸ hf
  rw [jac_comp _ hw.1.cdAt (hi.symm.cdAt_one ht)]
  intro he
  apply hw.2
  rw [← Matrix.mul_one (jac M line f _),
    ← Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hi.symm.det _ ht)),
    ← Matrix.mul_assoc, he, Matrix.zero_mul]
end

variable {f : V 4 → ℝ} {g : Lor (flat 4)}

lemma jac_apply (v : V 4) :
    (jac (flat 4) line f z *ᵥ v) 0 = fderiv ℝ f z v := by
  rw [jac_mulVec]
  rfl

lemma wTime_flat : g.WTimeAt f z ↔ ContDiffAt ℝ 1 f z ∧
    ∀ v, g.causal z v → 0 ≤ fderiv ℝ f z v := by
  simp only [← jac_apply]
  exact ⟨fun h => ⟨(cdAt_iff_contDiffAt (flat 4) line).mp h.cdAt, h.nonneg⟩,
    fun h => ⟨(cdAt_iff_contDiffAt (flat 4) line).mpr h.1, h.2⟩⟩

lemma temporal_flat : g.TemporalAt f z ↔ ContDiffAt ℝ 1 f z ∧
    ∀ v, g.causal z v → v ≠ 0 → 0 < fderiv ℝ f z v := by
  simp only [← jac_apply]
  exact ⟨fun h => ⟨(cdAt_iff_contDiffAt (flat 4) line).mp h.cdAt, h.pos⟩,
    fun h => ⟨(cdAt_iff_contDiffAt (flat 4) line).mpr h.1, h.2⟩⟩

lemma weak_flat (hc : ContDiffAt ℝ 1 f z)
    (h : ∀ v, g.causal z v → 0 ≤ fderiv ℝ f z v)
    {w} (hne : fderiv ℝ f z w ≠ 0) : WeakAt g f z := by
  refine ⟨wTime_flat.mpr ⟨hc, h⟩, fun he => hne ?_⟩
  rw [← jac_apply, he, Matrix.zero_mulVec]
  rfl

lemma cd_time {k : ℕ∞ω} : ContDiffAt ℝ k (fun y : V 4 => y 0) z :=
  (contDiff_apply ℝ ℝ _).contDiffAt

lemma deriv_time (w : V 4) : fderiv ℝ (fun y : V 4 => y 0) z w = w 0 := by
  let t : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  exact DFunLike.congr_fun t.hasFDerivAt.fderiv w

lemma dx_inward (hx : x z < 2) : fderiv ℝ x z (inward z) = 1 := by
  rw [fderiv_x hx, inward, sp_tx, dotProduct_neg, neg_neg, ang_dot hx]

lemma inward_ne (hx : x z < 2) : inward z ≠ 0 := by
  intro he
  have h := dx_inward hx
  rw [he, map_zero] at h
  exact zero_ne_one h

lemma omega_weak {R : ℝ} (hR : 0 < R) (hx : x z < 2) (hw : g.WTimeAt x z) :
    WeakAt g (fun y => x y / R) z := by
  have hd (v : V 4) : fderiv ℝ (fun y => x y / R) z v = R⁻¹ * fderiv ℝ x z v := by
    simp only [div_eq_inv_mul, fderiv_const_mul (differentiableAt_x hx)]
    rfl
  refine weak_flat ((contDiffAt_x hx).div_const R) (fun v hv => ?_) (w := inward z) ?_
  · rw [hd]
    exact mul_nonneg (inv_pos.mpr hR).le ((wTime_flat.mp hw).2 v hv)
  · rw [hd, dx_inward hx, mul_one]
    exact (inv_pos.mpr hR).ne'

end

/-!
## Locality of the metric predicates in a chart
-/

open Kerr

variable {b : Ferry} {z : V 4}

lemma K_congr {g g' : V 4 → Mat 4 4} (he : g =ᶠ[𝓝 z] g') :
    Coord.K g z = Coord.K g' z := by
  rw [Coord.K, Coord.K, he.self_of_nhds, Coord.riemann_congr he]

variable {g m : Lor (flat 4)} {f : V 4 → ℝ}

lemma eq_mat (he : g.cone =ᶠ[𝓝 z] m.cone) : g.mat =ᶠ[𝓝 z] m.mat :=
  he.mono fun _ h => congrArg Cone.g h

lemma eq_unitMetric (he : g.cone =ᶠ[𝓝 z] m.cone) :
    unitMetric g =ᶠ[𝓝 z] unitMetric m :=
  (eq_mat he).mono fun p h => congrArg ((x p ^ 2)⁻¹ • ·) h

lemma Port.congr (h : Port g z) (he : m.cone =ᶠ[𝓝 z] g.cone) : Port m z := by
  filter_upwards [h, he.eventuallyEq_nhds] with p h he
  refine ⟨he.eq_of_nhds ▸ h.good, h.cont.congr he.symm,
    h.cd.congr_of_eventuallyEq (eq_mat he), fun hx => ?_⟩
  obtain ⟨cd, vac⟩ := h.vacuum hx
  exact ⟨cd.congr_of_eventuallyEq (eq_mat he),
    (Coord.ricci_congr (eq_unitMetric he)).trans vac⟩

lemma Port.metric (h : Port g z) {k : ℕ∞ω} (hc : ContDiffAt ℝ k g.mat z) :
    Coord.IsMetricAt k g.mat z :=
  ⟨hc, h.mono fun _ hp => hp.good.isSymm, h.self_of_nhds.good.det_ne⟩

lemma Rich.congr {C : ℝ} (h : Rich g z C) (he : m.cone =ᶠ[𝓝 z] g.cone) :
    Rich m z C :=
  ⟨h.1.congr he, fun hx => (congrArg abs (K_congr (eq_unitMetric he))).trans_le (h.2 hx)⟩

lemma Incoming.congr (h : Incoming g z) (he : m.cone z = g.cone z) :
    Incoming m z := by
  unfold Incoming Lor.causal Lor.mat
  rw [he]
  exact h

lemma WeakAt.of_cone (h : WeakAt g f z) (he : m.cone z = g.cone z) : WeakAt m f z := by
  refine ⟨⟨h.1.cdAt, ?_⟩, h.2⟩
  unfold Lor.causal
  rw [he]
  exact h.1.nonneg

lemma temporal_of_cone (he : m.cone z = g.cone z) (h : g.TemporalAt f z) :
    m.TemporalAt f z := by
  refine ⟨h.cdAt, ?_⟩
  unfold Lor.causal
  rw [he]
  exact h.pos

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Ferry
