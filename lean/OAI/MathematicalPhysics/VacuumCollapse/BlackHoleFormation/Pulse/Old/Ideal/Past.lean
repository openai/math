module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Ideal.Static
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Neck

/-!
# Past part of the ideal slab (VI §JC2)

We want the quiet solution up to the ingoing cone of the shot.
This module deals with its past half (before the horizontal slice).
Keep the rig metric and chart so the rig can later be perturbed by
changing the news. Identify the static AP solution near our cut face
and continuing out along all of ℐ⁻ yet to come.

* `patch`: the past slab in the rig chart.
* `pool`: both the AP face and the ℐ⁻ tail.
* `pair`: conformal gauge relation between AP and rig metrics.
* `time_run`: inward temporal orientation in the rig chart.
* `early`, `metric_pool`, `tail`: packaged conditions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Ideal

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

/-!
## The quiet side of the cut

We cut the Leg off by radius; then use the Neck identification to
obtain a compact slab with its marks.
-/

open SmoothBranching.NP SmoothBranching.Static Side

variable {r : Rig} {s : Shot}

def threshold (n : Neck r) : ℝ := max n.l.r (rad (sp n.l.v))

def strip (n : Neck r) (s : Shot) : Set (V 4) :=
  n.l.K ∩ {q | rad (sp q) ≤ s.J}

/-- Setup for the past slab. -/
structure Past (r : Rig) (s : Shot) where
  n : Neck r
  large : threshold n < s.J
  lt : s.seam < 2

namespace Past
open SmoothBranching.Extensions
open scoped SmoothBranching.RealArith
variable (a : Past r s) {p q : V 4} {x : V 3}

/-- DN to rig. -/
def over : V 4 → V 4 := a.n.α ∘ a.n.l.bend

def χ : V 4 → V 4 := a.over ∘ s.land past

def t₀ : ℝ := s.low (threshold a.n)

/-- In the exterior this measures AP advanced time exactly; in
the interior we need only a strictly negative label. -/
def tag (q : V 4) := s.low (max (threshold a.n) (rad (sp q)))

def patch : Part where
  K := a.n.α '' strip a.n s
  f := a.tag ∘ a.n.β
  χ := a.χ

lemma chart (hq : q ∈ a.n.l.K) : Chart ∞ a.n.α q :=
  ⟨by simp, (a.n.chart _ hq).mono fun _ h => h.1, (a.n.chart _ hq).self_of_nhds.2.1⟩

lemma compact : IsCompact a.patch.K :=
  (a.n.leg.compact s.J).image_of_continuousOn fun _ h =>
    (a.chart h.1).cont.continuousWithinAt

lemma thresh : threshold a.n ∈ largeR := by
  have h := a.n.leg.bend_radius
  rw [a.n.mass] at h
  change 20000 * (1 : ℝ) < threshold a.n
  rarith [h, a.n.leg.threshold, show a.n.l.r ≤ threshold a.n from le_max_left ..]

lemma margin : a.t₀ < 0 :=
  (s.low_mono a.thresh s.large a.large).trans_eq s.low_J

lemma far {ρ} (h : threshold a.n < ρ) : a.n.l.r < ρ :=
  (le_max_left ..).trans_lt h

lemma max_large {ρ} : max (threshold a.n) ρ ∈ largeR :=
  lt_of_lt_of_le a.thresh (le_max_left (threshold a.n) ρ)

lemma tag_sign :
    (a.tag q ≤ 0 ↔ rad (sp q) ≤ s.J) ∧
    (a.tag q = 0 ↔ rad (sp q) = s.J) := by
  rw [tag, s.low_le a.max_large, s.low_eq a.max_large]
  rcases le_total (threshold a.n) (rad (sp q)) with h | h
  · rw [max_eq_right h]; exact ⟨.rfl, .rfl⟩
  · have h' := h.trans_lt a.large
    simp [max_eq_left h, a.large.le, a.large.ne, h'.le, h'.ne]

lemma tag_neg (h : rad (sp q) < s.J) : a.tag q < 0 :=
  lt_of_le_of_ne (a.tag_sign.1.mpr h.le) fun he => h.ne (a.tag_sign.2.mp he)

lemma label_eq (hq : q ∈ strip a.n s) : a.patch.f (a.n.α q) = a.tag q :=
  congrArg a.tag (a.n.left _ hq.1).eq_of_nhds

lemma sign (hq : q ∈ strip a.n s) :
    a.patch.f (a.n.α q) = 0 ↔ rad (sp q) = s.J := by
  rw [a.label_eq hq]; exact a.tag_sign.2

lemma inner (hq : q ∈ a.n.l.K) (hx : rad (sp q) < s.J) :
    a.n.α q ∈ a.patch.K ∧ a.patch.f (a.n.α q) < 0 := by
  have h : q ∈ strip a.n s := ⟨hq, hx.le⟩
  exact ⟨mem_image_of_mem _ h, (a.label_eq h).trans_lt (a.tag_neg hx)⟩

lemma vertex : 0 ∈ a.patch.K ∧ a.patch.f 0 < 0 := by
  simpa only [a.n.vertex] using
    a.inner a.n.leg.vertex.1 ((le_max_right ..).trans_lt a.large)

lemma mem (hq : q ∈ a.n.l.K) : a.n.α q ∈ a.patch.K ↔ rad (sp q) ≤ s.J := by
  refine ⟨?_, fun hx => ⟨q, ⟨hq, hx⟩, rfl⟩⟩
  rintro ⟨p, hp, he⟩
  exact (a.n.inj hp.1 hq he) ▸ hp.2

lemma bottom (x) : r.σ x ∈ a.patch.K ↔ rad x ≤ s.J := by
  rw [← a.n.seam, a.mem (a.n.leg.base_mem _), Leg.sp_base]

lemma disk (hx : rad x ≤ 0.2) : r.σ x ∈ a.patch.K ∧ a.patch.f (r.σ x) < 0 := by
  have hj : rad x < s.J :=
    hx.trans_lt ((show (0.2 : ℝ) < 20000 * 1 by norm_num).trans s.large)
  rw [← a.n.seam]
  refine a.inner (a.n.leg.base_mem _) ?_
  rwa [Leg.sp_base]

lemma local_iff (hq : q ∈ a.patch.K) :
    ∀ᶠ z in 𝓝 q, z ∈ a.patch.K ↔ z ∈ r.K ∧ 0 ≤ r.F z ∧ a.patch.f z ≤ 0 := by
  obtain ⟨q, hq, rfl⟩ := hq
  apply (a.chart hq.1).transfer
  filter_upwards [a.n.local_iff q hq.1] with p hp
  rw [← and_assoc]
  refine ⟨?_, fun h => (a.mem (hp.mp h.1)).mpr (a.tag_sign.1.mp ?_)⟩
  · rintro ⟨q, hq, he⟩
    rw [← he, a.label_eq hq]
    exact ⟨(a.n.local_iff _ hq.1).self_of_nhds.mpr hq.1, a.tag_sign.1.mpr hq.2⟩
  · exact (congrArg a.tag (a.n.left _ (hp.mp h.1)).eq_of_nhds).symm.trans_le h.2

lemma bottom_iff (hq : q ∈ a.n.l.K) :
    r.F (a.n.α q) = 0 ↔ a.n.l.depth q = 0 := (a.n.seam_local _ hq).self_of_nhds

lemma ev_rad (h : threshold a.n < rad (sp q)) :
    ∀ᶠ p in 𝓝 q, threshold a.n < rad (sp p) :=
  (continuous_rad.comp continuous_sp).continuousAt.eventually (lt_mem_nhds h)

lemma tag_cont : ContinuousAt a.tag q :=
  (s.low_cd a.max_large).continuousAt.comp
    (f := fun p => max (threshold a.n) (rad (sp p)))
    (continuous_const.max (continuous_rad.comp continuous_sp)).continuousAt

lemma tag_cd (he : rad (sp q) = s.J) : ContDiffAt ℝ ∞ a.tag q := by
  have h : rad (sp q) ∈ largeR := he.symm ▸ s.large
  have hc := (contDiffAt_rad (k := ∞) (rad_pos_iff.mp (large_pos h))).comp q contDiff_sp.contDiffAt
  refine ((s.low_cd h).comp (f := rad ∘ sp) _ hc).congr_of_eventuallyEq ?_
  exact (a.ev_rad (he.symm ▸ a.large)).mono fun _ hx => congrArg s.low (max_eq_right hx.le)

lemma label {k} (hk : k ≤ ∞) : Label k a.patch.K a.patch.f := by
  rintro _ ⟨q, hq, rfl⟩
  have hc := (a.chart hq.1).inverse (a.n.left _ hq.1)
  exact ⟨(a.label_eq hq).trans_le (a.tag_sign.1.mpr hq.2),
    fun h => (a.tag_cont.comp hc.cont).eventually (gt_mem_nhds h),
    fun h => ((a.tag_cd (by
      rw [show a.n.β (a.n.α q) = q from (a.n.left _ hq.1).eq_of_nhds]
      exact (a.sign hq).mp h)).comp _ hc.cd).of_le hk⟩

/-!
## Past part: the two faces

The pool is the union of the incoming cone (static part up
to the seam) and the late tail of past null infinity, with both faces
included.
-/

variable {z : V 4}

def pond : Set (V 4) := {z | a.t₀ < z 0 ∧ W z = 0}
def pool : Set (V 4) := s.lower ∪ a.pond

structure Run (p : V 4) : Prop where
  dom : s.Dom past p
  far : threshold a.n < rad (sp p)
  leg : a.n.l.bend p ∈ a.n.l.K

lemma leg (hx : threshold a.n < rad (sp p)) :
    a.n.l.bend p ∈ a.n.l.K ↔ p 0 ∈ Icc 0 (F 1 (sp p)) := by
  rw [a.n.leg.K_tail _ (by rw [Leg.sp_bend]; exact a.far hx),
    Leg.bend_bend, a.n.mass, Leg.sp_bend]

lemma belowFar (h : s.Below p) : threshold a.n < rad (sp p) :=
  h.radius.symm ▸ a.large

lemma below (h : s.Below p) : a.Run p :=
  ⟨h.dom a.lt, a.belowFar h, (a.leg (a.belowFar h)).mpr h.time⟩

lemma below_mem (h : s.Below p) : a.n.l.bend p ∈ strip a.n s :=
  ⟨(a.below h).leg, by simpa using h.radius.le⟩

lemma cover (hz : z ∈ a.pool) : ∃ p, a.Run p ∧ s.fly past p = z := by
  rcases hz with hz | hz
  · obtain ⟨p, h, rfl⟩ := Shot.lower_cover a.lt hz
    exact ⟨p, a.below h, rfl⟩
  · obtain ⟨p, h, -, hp, rfl⟩ := Shot.tail_cover a.thresh hz.1.le hz.2
    have hx := (s.low_mono.lt_iff_lt a.thresh h.zone.outer.2).mp hz.1
    exact ⟨p, ⟨h, hx, (a.leg hx).mpr ⟨hp.ge, hp.trans_le h.zone.outer.F_pos.le⟩⟩, rfl⟩

lemma hit (hp : s.Dom past p) : a.χ (s.fly past p) = a.n.α (a.n.l.bend p) :=
  congrArg a.over hp.land_fly

lemma inj : InjOn a.χ a.pool := by
  intro z hz w hw he
  obtain ⟨p, hp, rfl⟩ := a.cover hz
  obtain ⟨q, hq, rfl⟩ := a.cover hw
  rw [a.hit hp.dom, a.hit hq.dom] at he
  rw [Function.LeftInverse.injective a.n.l.bend_bend (a.n.inj hp.leg hq.leg he)]

lemma cut : BijOn a.χ s.lower {q ∈ a.patch.K | a.patch.f q = 0} := by
  refine ⟨?_, a.inj.mono subset_union_left, ?_⟩
  · intro z hz
    obtain ⟨p, hp, rfl⟩ := Shot.lower_cover a.lt hz
    have hb := a.below_mem hp
    rw [a.hit (hp.dom a.lt)]
    exact ⟨mem_image_of_mem _ hb, (a.sign hb).mpr (by rw [Leg.sp_bend]; exact hp.radius)⟩
  · rintro _ ⟨⟨q, hq, rfl⟩, h⟩
    have hx : rad (sp (a.n.l.bend q)) = s.J := by
      rw [Leg.sp_bend]; exact (a.sign hq).mp h
    have hp : s.Below (a.n.l.bend q) :=
      ⟨hx, (a.leg (hx.symm ▸ a.large)).mp (by rw [Leg.bend_bend]; exact hq.1)⟩
    exact ⟨_, hp.fly_mem a.lt, by rw [a.hit (hp.dom a.lt), Leg.bend_bend]⟩

lemma base (hx : threshold a.n < rad (sp p)) :
    a.n.l.depth (a.n.l.bend p) = 0 ↔ AtBase p := by
  rw [a.n.leg.depth_tail (by rw [Leg.sp_bend]; exact a.far hx),
    Leg.sp_bend, Leg.bend_bend, a.n.mass, sub_eq_zero, eq_comm]
  rfl

lemma at_bottom (hz : z ∈ s.lower) : r.F (a.χ z) = 0 ↔ W z = s.seam := by
  obtain ⟨p, h, rfl⟩ := Shot.lower_cover a.lt hz
  have hp := a.below h
  rw [a.hit hp.dom, a.bottom_iff hp.leg, a.base hp.far, hp.dom.fly_W, h.base]

lemma bend_chart [Static.API] (hp : Zone 1 p) : Chart ∞ a.n.l.bend p := by
  rw [Leg.bend, a.n.mass]
  exact ⟨by simp, hp.eventually.mono fun _ h => Static.API.bend_cd _ h.outer,
    Static.API.bend_det _ hp.outer⟩

variable [Static.API]

lemma chart_χ (hp : a.Run p) : Chart ∞ a.χ (s.fly past p) := by
  have hc : Chart ∞ a.over p := (a.chart hp.leg).comp (a.bend_chart hp.dom.zone)
  exact Chart.comp (by rwa [hp.dom.land_fly]) hp.dom.land_chart

lemma calibration (hz : z ∈ s.lower) : ∀ᶠ w in 𝓝 z, a.patch.f (a.χ w) = w 0 := by
  obtain ⟨p, h, rfl⟩ := Shot.lower_cover a.lt hz
  have hp := a.below h
  apply hp.dom.chart.transfer
  filter_upwards [hp.dom.ev, a.ev_rad hp.far,
    (a.bend_chart hp.dom.zone).cont.eventually (a.n.left _ hp.leg)] with q hq hx he
  rw [a.hit hq]
  refine (congrArg a.tag he).trans ?_
  rw [tag, id_eq, Leg.sp_bend, max_eq_right hx.le]
  rfl

/-- Local seam correspondence. Future AP landing is tested against
the DN horizontal slice `AtBase`. -/
lemma seam (hz : z ∈ s.lower) (hw : W z = s.seam) :
    ∀ᶠ w in 𝓝 z, (r.F (a.χ w) = 0 ↔ AtBase (s.land future w)) ∧
      (AtBase (s.land future w) → r.σ (sp (s.land future w)) = a.χ w) := by
  obtain ⟨p, h, rfl⟩ := Shot.lower_cover a.lt hz
  have hp := a.below h
  have hb := h.base.mpr (hp.dom.fly_W.symm.trans hw)
  have hg := a.n.seam_local _ hp.leg
  apply hp.dom.chart.transfer
  filter_upwards [hp.dom.ev, a.ev_rad hp.far, (a.bend_chart hp.dom.zone).cont.eventually hg,
    hp.dom.chart.cont.eventually (Shot.seamNear hp.dom hb)] with q hq hx hg hs
  rw [hq.land_fly] at hs
  rw [a.hit hq, hg, a.base hx]
  refine ⟨hs.1, fun h => ?_⟩
  rw [← hs.2 h]
  have hq' := a.n.l.depth_eq_zero.mp ((a.base hx).mpr (hs.1.mpr h))
  rw [hq', a.n.seam, Leg.sp_bend]

/-!
## Gauge and orientation on the lower part
-/

open SmoothBranching.Coord

/-- W between AP and rig satisfies W = factor × Ω.
Works even at Scri (no division at zero). -/
def factor (z : V 4) : ℝ :=
  let p := s.land past z
  (L 1 p * a.n.scale (a.n.l.bend p) * a.n.l.R * s.ε)⁻¹

lemma leg_metric (hp : Zone 1 p) (hx : threshold a.n < rad (sp p)) :
    a.n.l.Ω (a.n.l.bend p) = a.n.l.R * Far.y p ∧
      pullback a.n.l.bend a.n.l.g p = a.n.l.R ^ 2 • h 1 p := by
  have hx' : a.n.l.r < rad (sp (a.n.l.bend p)) := by rw [Leg.sp_bend]; exact a.far hx
  have hp' : Zone a.n.l.m (a.n.l.bend (a.n.l.bend p)) := by rwa [Leg.bend_bend, a.n.mass]
  rw [a.n.leg.Ω_tail _ hx' hp', Leg.bend_bend,
    pull_scaled (a.n.leg.g_tail _ hx' hp'), a.n.mass,
    (a.bend_chart hp).pull_left (g := a.n.l.bend) (Eventually.of_forall (a.n.l.bend_bend))]
  exact ⟨rfl, rfl⟩

structure Pair (z : V 4) : Prop where
  cd : ContDiffAt ℝ ∞ a.factor z
  pos : 0 < a.factor z
  scalar : a.factor z * r.Ω0 (a.χ z) = W z
  tensor : model s.ε z = (s.ε * a.factor z) ^ 2 • pullback a.χ r.g0 z

lemma pair (hp : a.Run p) : ∀ᶠ z in 𝓝 (s.fly past p), a.Pair z := by
  apply hp.dom.chart.transfer
  filter_upwards [hp.dom.ev, a.ev_rad hp.far,
    (a.bend_chart hp.dom.zone).cont.eventually (a.n.chart _ hp.leg)] with q hq hx hg
  obtain ⟨ha, -, hc, hs, hΩ, hg⟩ := hg
  have hL := hq.zone.L_pos
  have hR := a.n.leg.R_pos
  have hε := s.pos
  have hb := a.bend_chart hq.zone
  have hd := ha.differentiableAt (by simp)
  have hm := a.leg_metric hq.zone hx
  constructor
  · suffices h : ContDiffAt ℝ ∞
        (fun p => (L 1 p * a.n.scale (a.n.l.bend p) * a.n.l.R * s.ε)⁻¹) q by
      rw [← hq.land_fly] at h
      exact h.comp _ hq.land_chart.cd
    exact (((hq.zone.L_smooth.cd.mul (hc.comp _ hb.cd)).mul contDiffAt_const).mul
      contDiffAt_const).inv (by dsimp; positivity)
  · rw [factor, hq.land_fly]
    positivity
  · rw [factor, hq.land_fly, a.hit hq, hΩ, hm.1, hq.fly_W, Shot.w]
    field_simp
  · have h : pullback a.over r.g0 q =
        (a.n.scale (a.n.l.bend q) * a.n.l.R) ^ 2 • Static.h 1 q := by
      rw [over, pullback_comp hd hb.diff, pull_scaled hg, hm.2, smul_smul, mul_pow]
    have ho : DifferentiableAt ℝ a.over (s.land past (s.fly past q)) := by
      rw [hq.land_fly]
      exact hd.comp _ hb.diff
    rw [χ, pullback_comp ho hq.land_chart.diff,
      pull_scaled (H := Static.h 1) (c := (a.n.scale (a.n.l.bend q) * a.n.l.R) ^ 2)
        (by rwa [hq.land_fly]),
      hq.pull_land, smul_smul, ← mul_pow, factor, hq.land_fly]
    congr 2
    field_simp

lemma boundary (hp : a.Run p) :
    ∀ᶠ z in 𝓝 (s.fly past p), (a.χ z ∈ cone ↔ 0 ≤ W z) ∧ (a.χ z ∈ scri ↔ W z = 0) := by
  have hv : a.n.l.bend p ≠ a.n.l.v := by
    intro he
    apply hp.far.not_ge
    rw [← Leg.sp_bend a.n.l p, he]
    exact le_max_right ..
  apply hp.dom.chart.transfer
  filter_upwards [hp.dom.ev, a.ev_rad hp.far, (a.bend_chart hp.dom.zone).cont.eventually
    (a.n.scri_local _ hp.leg hv)] with q hq hx hb
  have hR := a.n.leg.R_pos
  rw [a.hit hq, hb.1, hb.2, hq.fly_W, s.w_nonneg hq.zone, s.w_zero hq.zone,
    (a.leg_metric hq.zone hx).1]
  exact ⟨mul_nonneg_iff_of_pos_left hR, by simp [hR.ne']⟩

lemma bend_vert (hp : Zone 1 p) : fderiv ℝ a.n.l.bend p (tx 1 0) = -tx 1 0 := by
  have hd := (hasDerivAt_id' (p 0)).tx (hasDerivAt_const _ (sp p))
  refine ((a.bend_chart hp).diff.hasFDerivAt.comp_hasDerivAt_of_eq _ hd (tx_sp p).symm).unique ?_
  simpa [Function.comp_def, Leg.bend, bend, ← tx_neg] using
    ((hasDerivAt_id' (p 0)).const_sub (B a.n.l.m a.n.l.R (sp p))).tx (hasDerivAt_const _ (sp p))

/-- Inward is a positive multiple of +vertical in past DN, hence
of −vertical in the leg chart. It's null, so the orientation
statement follows from time reversal between leg and rig. -/
lemma time_run (hp : a.Run p) :
    0 < fderiv ℝ a.χ (s.fly past p) (inward (s.fly past p)) 0 := by
  obtain ⟨c, hc, he⟩ := s.past_inward hp.dom
  let ξ : V 4 := tx 1 0
  have hn : bil (h 1 p) ξ ξ = 0 := by
    have h := congrArg (fun g => bil g ξ ξ) hp.dom.pull_model
    simp only [ξ] at h
    rw [bil_pull, he, bil_smul_left, bil_smul_right, model_cross _ hp.dom.fly_lt, inward,
      tx_zero, neg_zero, mul_zero, mul_zero, smul_bil] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ (inv_ne_zero hp.dom.zone.L_pos.ne'))
  have ht : (Cone.ofSlice (a.n.l.g (a.n.l.bend p))).causal ξ := by
    refine (a.n.leg.eqs hp.leg).sliced.causal_iff.mpr ⟨?_, zero_le_one⟩
    have h := congrArg (fun g => bil g ξ ξ) (a.leg_metric hp.dom.zone hp.far).2
    simp only [ξ] at h hn
    rw [bil_pull, a.bend_vert hp.dom.zone, bil_neg_left, bil_neg_right, neg_neg, smul_bil,
      hn, mul_zero] at h
    exact h.le
  have hv := a.n.reverse _ hp.leg ξ ht (fun h =>
    one_ne_zero (congrArg (fun v : V 4 => v 0) h))
  have hd := eval_chain (h := a.over) (a.chart_χ hp).diff hp.dom.fly_diff
    (hp.dom.ev.mono fun _ h => a.hit h) (tx 1 0)
  rw [he, map_smul, over, fderiv_comp p (a.chart hp.leg).diff (a.bend_chart hp.dom.zone).diff,
    ContinuousLinearMap.comp_apply, a.bend_vert hp.dom.zone, map_neg] at hd
  apply pos_of_mul_pos_right _ hc.le
  rw [← smul_eq_mul, ← Pi.smul_apply, hd, Pi.neg_apply,
    eval_time (a.chart hp.leg).diff EventuallyEq.rfl]
  rw [d_dot, ← neg_dotProduct]
  exact hv

lemma chart_pool (hz : z ∈ a.pool) : Chart ∞ a.patch.χ z := by
  obtain ⟨p, hp, rfl⟩ := a.cover hz
  exact a.chart_χ hp

lemma time (hz : z ∈ s.lower) : 0 < fderiv ℝ a.patch.χ z (inward z) 0 := by
  obtain ⟨p, hp, rfl⟩ := a.cover (Or.inl hz)
  exact a.time_run hp

lemma scri_pool (hz : z ∈ a.pool) :
    ∀ᶠ w in 𝓝 z, (a.patch.χ w ∈ cone ↔ 0 ≤ W w) ∧ (a.patch.χ w ∈ scri ↔ W w = 0) := by
  obtain ⟨p, hp, rfl⟩ := a.cover hz
  exact a.boundary hp

lemma early {k} (hk : k ≤ ∞) {b : Slab} (hv : b.v = 0)
    (hl : b.lo = s.lower) (hs : b.seam = fun _ => s.seam)
    (hb : b.past = a.patch) : b.Early k r := by
  constructor
  · rw [hb, hv, hl]
    refine ⟨a.compact, a.label hk, a.cut, fun hz => ?_, fun hz => ?_⟩
    · simp only [sub_zero]; exact a.calibration hz
    · have h := a.chart_pool (Or.inl hz)
      exact ⟨h.cd.of_le hk, h.det⟩
  · rw [hb]; exact a.vertex
  · rw [hb]; exact a.local_iff
  · rw [hb]; exact a.disk
  · rw [hb, hl, hs]; exact a.at_bottom
  · rw [hb, hl]; exact fun hz => a.scri_pool (Or.inl hz)

variable [CurvatureAPI]

lemma metric_pool (hz : z ∈ a.pool) {μ : V 4 → Mat 4 4} (he : μ =ᶠ[𝓝 z] model s.ε) :
    ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ a.factor w ∧ 0 < a.factor w ∧
      (0 ≤ W w →
        a.factor w * r.Ω0 (a.patch.χ w) = W w ∧
        μ w = (s.ε * a.factor w) ^ 2 • pullback a.patch.χ r.g0 w) ∧
      ValidAt ∞ μ w ∧ SchwarzAt s.ε μ w := by
  obtain ⟨p, hp, rfl⟩ := a.cover hz
  filter_upwards [a.pair hp, hp.dom.valid_near, he.eventuallyEq_nhds] with w h hv he
  exact ⟨h.cd, h.pos, fun _ => ⟨h.scalar, he.eq_of_nhds.trans h.tensor⟩, hv.congr he,
    fun ξ η => by rw [he.eq_of_nhds]; exact model_schwarz _ _ _ _⟩

lemma tail {b : Slab} {g : Fields} (hv : b.v = 0) (hb : b.past = a.patch)
    (hg : g.g = r.g0) (ho : g.Ω = r.Ω0) (hr : g.R = a.factor)
    (he : ∀ z, W z = 0 → g.a =ᶠ[𝓝 z] model s.ε) : Tail s.ε a.t₀ b g := by
  constructor
  · rw [hv]; exact a.margin
  · rw [hb]
    exact fun ht hw => (a.scri_pool (Or.inr ⟨ht, hw⟩)).self_of_nhds.2.mpr hw
  · rw [hb, hg, ho, hr]
    intro p ht hw
    have hp : p ∈ a.pool := Or.inr ⟨ht, hw⟩
    exact ((a.chart_pool hp).ev.and (a.metric_pool hp (he p hw))).mono fun _ ⟨hc, hm⟩ =>
      ⟨hc.cd, hc.det, hm⟩

end Past

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Ideal
