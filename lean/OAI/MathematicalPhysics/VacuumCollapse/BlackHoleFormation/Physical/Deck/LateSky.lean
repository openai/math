module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Deck.SkyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorNormalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoAPI
import OAI.MathematicalPhysics.VacuumCollapse.VIPhysicalReception
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri.Cross
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryFace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart

/-!
# The cut Bondi frame

First flatten the boundary at arbitrary points of Scri; the mixed derivative
control persists there. This gives soundness on both the full scene and its
retained part. Then the full frame restricts to a frame on the retained part;
the only possible loss is a *final* segment of each generator. Using reception
from the cap we obtain upper semicontinuity of the last time; lower semicontinuity
is immediate from openness.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
section
namespace Physical.Deck
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Topology Kerr SmoothBranching.Lor SmoothBranching.Cau.Plus
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

variable {S : Scene} {D : Deck S} {p : S.N} {U : Set S.N}

/-! ## Flatten and transfer the tangential bounds -/

variable {H H' : V 4 → Mat 4 4} {z : V 4}

lemma cross_congr (he : H =ᶠ[𝓝 z] H') (h : Collar.Cross H' z) : Collar.Cross H z := by
  obtain ⟨C, hc⟩ := h
  refine ⟨C, ?_⟩
  filter_upwards [he.eventuallyEq_nhds, hc] with w hw hcw hp
  rw [hw.fderiv.fderiv_eq]
  exact ⟨(hcw hp).1.congr_of_eventuallyEq hw, (hcw hp).2⟩

lemma bound_aux (h : ContDiffAt ℝ 1 H z) :
    ∃ C, ∀ᶠ w in 𝓝 z, 0 < w 0 →
      ∀ v, √(w 0) * ‖fderiv ℝ H w v‖ ≤ C * ‖v‖ := by
  have hc := (continuous_apply (0 : Fin 4)).continuousAt.sqrt.mul
    (h.continuousAt_fderiv one_ne_zero).norm
  obtain ⟨C, hC⟩ := exists_gt (√(z 0) * ‖fderiv ℝ H z‖)
  refine ⟨C, ?_⟩
  filter_upwards [hc.eventually (gt_mem_nhds hC)] with w hw _ v
  exact (mul_le_mul_of_nonneg_left ((fderiv ℝ H w).le_opNorm v)
    (Real.sqrt_nonneg (w 0))).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hw.le (norm_nonneg _))

def collar (S : Scene) (U : Set S.N) : Collar S.N :=
  ⟨S.g, S.h, S.Ω, U ∩ S.W, U⟩

namespace Ok
variable (h : D.Ok)
include h

lemma flat_chart (hp : p ∈ S.scri) :
    ∃ e : OpenPartialHomeomorph S.N (V 4), p ∈ e.source ∧ IsChart S.N 3 e ∧ (∀ q, e q 0 = S.Ω q) ∧
      Collar.Cross (S.h.inChart e).mat (e p) := by
  have h0 : p ∈ D.c.source ∧ x (D.c p) = 0 := by
    obtain ⟨z, hz, rfl⟩ := h.face_eq ▸ hp
    rw [D.c.right_inv (h.faceTarget hz)]
    exact ⟨D.c.map_target (h.faceTarget hz), hz⟩
  have ho : S.Ω =ᶠ[𝓝 p] (fun z => x z / D.R) ∘ D.c := by
    filter_upwards [D.c.open_source.mem_nhds h0.1,
      (D.c.continuousAt h0.1).eventually (h.faceOmega _ h0.2)] with q hq he
    rwa [Function.comp_apply, D.c.left_inv hq] at he
  have hc : IsChart S.N 3 D.c := h.chart.of_le (by decide)
  have cd : CdAt S.N line 3 S.Ω p :=
    (((cdAt_iff_contDiffAt (flat 4) line).mpr
      ((contDiffAt_x (h0.2.trans_lt zero_lt_two)).div_const D.R)).comp _
      (hc.cdAt h0.1)).congr_of_eventuallyEq ho
  have hd : jac S.N line S.Ω p ≠ 0 := by
    intro eq
    exact (h.light _ hp).2.2 (by rw [Scene.normal, eq]; exact Matrix.mulVec_zero _)
  obtain ⟨e, hep, -, ce, ee⟩ := ADS.exists_chart_coord (by decide)
    (Eventually.of_forall h.atlas) (cd.eventually h.atlas reg_line (by decide)) hd univ_mem
  refine ⟨e, hep, ce, ee, ?_⟩
  let φ := D.c ∘ e.symm
  have mat : (S.h.inChart e).mat =ᶠ[𝓝 (e p)] Coord.pullback φ (S.h.inChart D.c).mat := by
    have := Mfd.inChart_pullback' (S.N.reg_one p) (ce.of_le (by decide)) hep
      (hc.of_le (by decide)) h0.1 S.h.mat
    rw [Mfd.pullback_id] at this
    exact this
  have he : e.symm (e p) = p := e.left_inv hep
  have ht := e.map_source hep
  have cdφ : ContDiffAt ℝ 3 φ (e p) :=
    cdAt_flat_iff.mp ((hc.cdAt (by rw [he]; exact h0.1)).comp _ (ce.symm_cdAt ht))
  have hz : x (φ (e p)) = 0 := by simpa only [φ, Function.comp_apply, he] using h0.2
  obtain ⟨_, hM, -, co⟩ := h.faceCo _ hz
  refine cross_congr mat (co.cross_flat (by decide) hM hz cdφ h.R_pos ?_)
  have lim : Tendsto e.symm (𝓝 (e p)) (𝓝 p) :=
    by simpa only [he] using (e.continuousAt_symm ht).tendsto
  filter_upwards [e.open_target.mem_nhds ht, lim.eventually ho] with w hw hw'
  rw [← ee, e.right_inv hw] at hw'
  rw [mul_comm]
  exact ((eq_div_iff h.R_pos.ne').mp hw').symm

lemma collar_sound (s : U ⊆ S.A) (nh : ∀ p ∈ U, U ∈ 𝓝[S.A] p)
    (op : IsOpen (U ∩ S.W)) :
    (collar S U).Sound ∧
    ∀ p ∈ U \ (U ∩ S.W), ∃ e, (collar S U).Chart p e ∧ IsChart S.N 3 e := by
  obtain ⟨T, t, r⟩ := h.nbd
  have sub : U \ (U ∩ S.W) ⊆ S.scri :=
    fun _ hp => ⟨s hp.1, fun hw => hp.2 ⟨hp.1, hw⟩⟩
  have side {p} (hp : p ∈ U) : ∀ᶠ q in 𝓝 p, q ∈ U ↔ 0 ≤ S.Ω q := by
    filter_upwards [h.side _ (s hp), eventually_nhdsWithin_iff.mp (nh _ hp)] with _ ha hu
    exact (Iff.intro (fun h' => s h') hu).trans ha
  have chart (p) (hp : p ∈ U \ (U ∩ S.W)) :
      ∃ e, (collar S U).Chart p e ∧ Collar.Cross (S.h.inChart e).mat (e p) ∧
        IsChart S.N 3 e := by
    obtain ⟨e, hep, ce, ee, cross⟩ := h.flat_chart (sub hp)
    have cd := (r.inChartOn (ce.of_le (by decide))).contDiffAt
      ⟨e.map_source hep, show e.symm (e p) ∈ T by rw [e.left_inv hep]; exact t (s hp.1)⟩
    refine ⟨e, ⟨hep, ce.of_le (by decide), ?_,
      ⟨_, zero_lt_one, cdAt_const, Eventually.of_forall (fun q => by rw [mul_one, ee]; rfl)⟩,
      cd.contDiffWithinAt, bound_aux cd⟩, cross, ce⟩
    filter_upwards [side hp.1] with q hq
    rw [ee]
    exact ⟨hq, fun hw => hw.2, fun hw => ⟨hq.mpr hw.le, hw⟩⟩
  have sw := inter_subset_inter_left S.W s
  refine ⟨?_, fun _ hp => (chart _ hp).imp fun _ he => ⟨he.1,he.2.2⟩⟩
  exact {
    atlas := h.atlas
    regular := (h.regular.mono op sw).of_le (by decide)
    regular_h := h.regular_h.mono op sw
    continuous := h.goodOn.mono s
    subset := inter_subset_left
    cd _ hp := h.cd _ (s hp)
    pos _ hp := hp.2
    conformal _ hp := h.conformal _ (sw hp)
    same := h.same.symm
    future _ hp := h.light _ (sub hp)
    chart _ hp := (chart _ hp).imp fun _ he => he.1
    reg := ⟨_, s.trans t, r⟩
    mixed _ hp := (chart _ hp).imp fun _ he => ⟨he.1,he.2.1⟩ }

lemma full : S.full.Sound :=
  (h.collar_sound Subset.rfl (fun _ _ => self_mem_nhdsWithin) h.regular.isOpen).1

lemma retained [API] : S.retained.Sound :=
  (h.collar_sound h.DA h.retain.nhdsD h.retain.openR).1

/-! ## Full frame -/

omit h in lemma all_dom (D : Deck S) (p) : p ∈ D.bondi.dom := WithTop.coe_lt_top _

lemma embedding : IsEmbedding D.e := by
  have i := h.frame.emb
  rw [eq_univ_of_forall (all_dom D)] at i
  exact i.comp (Homeomorph.Set.univ _).symm.isEmbedding

lemma time_cts : ContinuousOn D.time {p | 0 ≤ p.1} :=
  ((continuous_apply 0).comp_continuousOn (D.c.continuousOn.comp
    h.embedding.continuous.continuousOn (fun _ hp => h.source (h.e_late hp)))).congr
      (fun _ hp => (h.time_chart hp).symm)

lemma time_high (T) : ∀ᶠ u in atTop, ∀ θ, T ≤ D.tau θ u := by
  let A := Ici (0 : ℝ)
  let F (u : A) := {θ | T < D.tau θ u}
  have cov : univ ⊆ ⋃ u, F u := by
    intro θ _
    obtain ⟨v, hv⟩ := exists_gt (max 0 ((D.tau θ).symm T))
    obtain ⟨hl, hr⟩ := max_lt_iff.mp hv
    exact mem_iUnion.mpr ⟨⟨v, hl.le⟩, (D.tau θ).symm_apply_lt.mp hr⟩
  have op (u : A) : IsOpen (F u) :=
    isOpen_lt continuous_const (h.time_cts.comp_continuous
      (continuous_const (y := (u : ℝ)) |>.prodMk continuous_id) fun _ => u.2)
  have mono {u v : A} (hu : (u : ℝ) ≤ v) : F u ⊆ F v :=
    fun θ ht => lt_of_lt_of_le ht ((D.tau θ).monotone hu)
  have : Nonempty A := ⟨⟨0, self_mem_Ici⟩⟩
  obtain ⟨u, hu⟩ := isCompact_univ.elim_directed_cover F op cov
    (fun u v => ⟨⟨max u.val v.val, (show 0 ≤ u.val from u.2).trans (le_max_left _ _)⟩,
      mono (le_max_left _ _), mono (le_max_right _ _)⟩)
  filter_upwards [eventually_ge_atTop u.val] with v hv θ
  exact le_trans (le_of_lt (hu (mem_univ θ))) ((D.tau θ).monotone hv)

variable {u v : ℝ} {θ : sph 2}

lemma causal_e [PathTheory] (hle : u ≤ v) (θ : sph 2) :
    S.h.Causal S.A (D.e (u, θ)) (D.e (v, θ)) :=
  h.frame.causal h.full.toGood hle (all_dom D _)

/-! ## Restricted frame -/

lemma e_zero (θ) : D.e (0, θ) ∈ S.D := by
  refine S.E0D (h.early ⟨h.e_scri _, (h.E_iff (h.e_late le_rfl)).mpr ?_⟩)
  exact (h.time_chart le_rfl).trans (h.zero _)

variable [API]

lemma cut_open : IsOpen (D.e ⁻¹' S.D) := by
  refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
  filter_upwards [(h.embedding.continuous.tendsto p).eventually
    (eventually_nhdsWithin_iff.mp (h.retain.nhdsD _ hp))] with q hq
  exact hq (h.e_scri q).1

variable [PathTheory]

lemma lt_last : ↑u < D.last θ ↔ D.e (u, θ) ∈ S.D := by
  rw [last, lt_csSup_iff (OrderTop.bddAbove _)]
  swap
  · exact ⟨_, 0, h.e_zero θ, rfl⟩
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, huv⟩
    exact h.pastD (h.causal_e (WithTop.coe_lt_coe.mp huv).le θ) hv
  · intro hp
    have he : ∀ᶠ v in 𝓝[>] u, D.e (v, θ) ∈ S.D :=
      mem_nhdsWithin_of_mem_nhds ((continuousAt_id.prodMk_nhds tendsto_const_nhds)
        (h.cut_open.mem_nhds hp))
    obtain ⟨v, hv, huv⟩ := (he.and eventually_mem_nhdsWithin).exists
    exact ⟨_, ⟨v, hv, rfl⟩, WithTop.coe_lt_coe.mpr huv⟩

lemma cut_dom : D.cut.dom = D.e ⁻¹' S.D := ext fun _ => h.lt_last

lemma truncated : D.cut.Frame S.retained where
  isOpen := h.cut_dom.symm ▸ h.cut_open
  image := by
    rw [h.cut_dom, show D.cut.e = D.e from rfl, image_preimage_eq_inter_range, h.range_e]
    exact ext fun _ =>
      ⟨fun hp => ⟨hp.1, fun hr => hp.2.2 hr.2⟩,
        fun hp => ⟨hp.1, h.DA hp.1, fun hw => hp.2 ⟨hp.1, hw⟩⟩⟩
  emb := h.embedding.comp IsEmbedding.subtypeVal
  cd := h.frame.cd.mono (fun _ _ => all_dom D _)
  scale_pos _ _ := h.frame.scale_pos _ (all_dom D _)
  scale_cd := h.frame.scale_cd.mono (fun _ hp => ⟨h.DA hp.1, fun hw => hp.2 ⟨hp.1, hw.2⟩⟩)
  round _ _ := h.frame.round _ (all_dom D _)
  normalization _ _ := h.frame.normalization _ (all_dom D _)

lemma complete (hc : ∀ z ∈ D.cyl.dom, x z = 0 → z ∉ D.cyl.future D.cap) :
    D.cut.Complete ∧ S.scri ⊆ S.D := by
  have sub : S.scri ⊆ S.D := by
    intro p hp
    rcases hp.1 with he | hl
    · exact S.E0D (h.early ⟨hp, he⟩)
    · exact (h.D_iff hl).mpr (hc _ (h.halfL hl).1 ((h.scri_iff hl).mp hp))
  refine ⟨fun θ => ?_, sub⟩
  change D.last θ = ⊤
  by_contra hn
  obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp hn
  exact ne_of_lt (h.lt_last.mpr (sub (h.e_scri (u, θ)))) hu

lemma finite (hc : ∀ n, rad n = 1 → ∃ t ≥ 0, D.pt t n ∈ D.cyl.future D.cap)
    (θ : sph 2) : ∃ u : ℝ, (u : WithTop ℝ) = D.last θ := by
  obtain ⟨t, ht, hp⟩ := hc _ (rad_eq_one.mpr (D.lab θ).property)
  have hu : 0 ≤ (D.tau θ).symm t := (D.tau θ).le_symm_apply.mpr ((h.zero θ).trans_le ht)
  refine WithTop.ne_top_iff_exists.mp fun he => ?_
  have bad : D.e ((D.tau θ).symm t, θ) ∈ S.D :=
    h.lt_last.mp (he.symm ▸ WithTop.coe_lt_top _)
  rw [h.D_iff (h.e_late hu), h.chart_pt ht θ] at bad
  exact bad hp

/-! ## No delayed edge -/

variable [PushAPI] [ArrivalsAPI] [GeoAPI] [NormalAPI]

omit [API] in
lemma delayed (hp : D.e (u, θ) ∉ S.D) (huv : u < v) :
    D.e (v, θ) ∉ closure S.D := by
  -- Reception from the physical cap gives strict chronological access
  -- just beyond. Openness rules out even approximation by retained points.
  have hs := h.e_scri (u, θ)
  have hl : D.e (u, θ) ∈ S.L :=
    hs.1.resolve_left fun he => hp (S.E0D (h.early ⟨hs, he⟩))
  obtain ⟨p, hc, hcp⟩ := not_not.mp (mt (h.D_late hl).mpr hp)
  have ha := S.LA hc.1.2
  have hw : p ∈ S.W := by
    by_contra hn
    exact hc.2 (h.early ⟨⟨ha, hn⟩, hc.1.1⟩)
  have hcv : S.h.Chron S.A p (D.e (v, θ)) :=
    (Reception.of_sound h.full h.outflow.pushUp).push ⟨ha, hw⟩
      (h.frame.mem (all_dom D (u, θ))) (h.embedding.injective.ne
        (fun eq => huv.ne (congrArg Prod.fst eq))) (hcp.mono S.LA) (h.causal_e huv.le θ)
  intro cl
  obtain ⟨q, hq, hk⟩ := ((mem_closure_iff_frequently.mp cl).and_eventually
    (eventually_nhdsWithin_iff.mp (h.outflow.eventually_right hcv))).exists
  have hr := h.pastD ((hk (h.DA hq)).causal h.goodOn) hq
  exact hc.2 ((S.D_early hc.1.1).mp hr)

omit [API] in
lemma density : S.scri \ S.D ⊆ closure (S.scri \ closure S.D) := by
  rintro p ⟨hs, hp⟩
  obtain ⟨⟨u, θ⟩, rfl⟩ := h.range_e.symm ▸ hs
  have c : Continuous fun v => D.e (v, θ) :=
    h.embedding.continuous.comp (continuous_id.prodMk continuous_const)
  have hc := mem_closure_image c.continuousAt
    (show u ∈ closure (Ioi u) by rw [closure_Ioi]; exact self_mem_Ici)
  refine closure_mono (image_subset_iff.mpr ?_) hc
  exact fun _ huv => ⟨h.e_scri _, h.delayed hp huv⟩

lemma cts_last {l : sph 2 → ℝ} (he : ∀ θ, (l θ : WithTop ℝ) = D.last θ) :
    Continuous l := by
  have iff (θ) (v) : v < l θ ↔ D.e (v, θ) ∈ S.D := by rw [← h.lt_last, ← he, WithTop.coe_lt_coe]
  refine continuous_iff_continuousAt.mpr fun θ => tendsto_order.mpr ⟨?_, ?_⟩
  · intro u hu
    filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id)
      (h.cut_open.mem_nhds ((iff θ u).mp hu))] using fun _ ha => (iff _ _).mpr ha
  · intro v hv
    obtain ⟨u, hl, huv⟩ := exists_between hv
    have hn := h.delayed (mt (iff θ (l θ)).mpr (lt_irrefl _)) hl
    have c : Continuous fun η => D.e (u, η) :=
      h.embedding.continuous.comp (continuous_const.prodMk continuous_id)
    filter_upwards [c.continuousAt (isClosed_closure.isOpen_compl.mem_nhds hn)] with η heta
    exact lt_of_le_of_lt (le_of_not_gt fun g => heta (subset_closure ((iff η u).mp g))) huv

end Ok

public theorem sky_provider [API] [PathTheory] [PushAPI] [ArrivalsAPI] [GeoAPI] [NormalAPI] :
    SkyAPI where
  sound h := h.retained
  chart3 h := (h.collar_sound h.DA h.retain.nhdsD h.retain.openR).2
  full_sound h := h.full
  emb h := h.embedding
  cut_frame h := h.truncated
  mem_cut h _ := h.lt_last
  zero_lt_last h θ := h.lt_last.mpr (h.e_zero θ)
  beyond h := h.density
  continuous_time h := h.time_cts
  eventually_time h := h.time_high
  last_complete h := h.complete
  last_finite h hc := by
    choose l he using h.finite hc
    exact ⟨l, h.cts_last he, fun θ => (he θ).symm⟩
  mg_iso {S D _} h i := by
    obtain ⟨U, s, t, j⟩ := h.iso_phys
    refine ⟨U ∩ D.c.symm ⁻¹' S.R, (fun _ hz => ⟨s hz.1, (h.R_symm hz.1.1).mpr
      ⟨hz.2, hz.1.2⟩⟩), inter_subset_left.trans t, (fun _ hz => hz.2), i.comp ?_⟩
    exact j.mono ((D.c.continuousOn_symm.mono t).isOpen_inter_preimage
      j.isOpen i.isOpen) inter_subset_left (fun _ hz => hz.2)

end Physical.Deck
end

public section
namespace Assembly.Main
attribute [scoped instance] BlackHoleFormation.Physical.Deck.sky_provider
end Assembly.Main

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
