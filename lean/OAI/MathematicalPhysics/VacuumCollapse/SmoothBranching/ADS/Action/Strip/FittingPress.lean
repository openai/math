module

import Mathlib.Data.Set.Finite.List
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectPastActionStripFittingFibre

/-!
# Preparing the strip

Construction and prices for the ungauged history (ADS `xlocal`, strip).
Two successive turn-ons: first the smoother phase, then the actual one,
using the pair prices from `Fibre` and the algebra of `Dye`.

Then pass through the `Solver` interface, choosing the two albums
(input, and solved). Extract the seed, including the explicit choice
of slide from the solved point-map of the quieter problem.
This file also settles the basic and parity estimates on it; we
include some ingredients of the finer ribbon costs, which still need
converting to slid conormal coordinates.

* `makePilot`: prices for the light flare.
* `makePreparation`: the ungauged history and estimates.
* `makeBoarding` / `makeSeed`: albums / actual data chosen.
* `View`: working at a point of the costing slab and a parameter.
* `makeBasic`: continuity, exact history, classical bounds.
* `makeParity`: pricing the smoother incoming force up to even flares.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip

set_option autoImplicit false
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix Ultra.Auction

section
namespace Fitting

open Set Filter
open Ultra Years WGeo Canvas CEFE Align Launch Ruler Soft.Geo
open scoped Real Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise
open scoped Launch.Price
sb_fix_matrix

open Adapter

/-! ## Temporal activation toolkit -/

lemma step_cd : ContDiff ℝ ∞ Real.smoothTransition :=
  Real.smoothTransition.contDiff

def rise (t : ℝ) := Real.smoothTransition (t + 8)
def fall (t : ℝ) := Real.smoothTransition (-t)
def leap (t : ℝ) := Real.smoothTransition (t + 5)

lemma rise_cd : ContDiff ℝ ∞ rise := step_cd.comp (by fun_prop)
lemma fall_cd : ContDiff ℝ ∞ fall := step_cd.comp (by fun_prop)
lemma leap_cd : ContDiff ℝ ∞ leap := step_cd.comp (by fun_prop)

section
variable [Request] [Design] [Moment]

def now (t : ℝ) := (t - r0) / r2

lemma now_time (u : ℝ) : now (time u) = u := by
  rw [now, time, add_sub_cancel_left, mul_div_cancel_right₀ _ r2_pos.ne']

lemma now_mono : Monotone now := fun _ _ h =>
  div_le_div_of_nonneg_right (sub_le_sub_right h _) r2_pos.le

lemma now_fabric {t : ℝ} (ht : t ∈ fabric) : now t ∈ Icc (-80) 12 :=
  ⟨(now_time _).symm.trans_le (now_mono ht.1), (now_mono ht.2).trans_eq (now_time _)⟩

lemma veil_rise : veil = rise ∘ now := by
  funext t
  refine congrArg Real.smoothTransition ?_
  unfold time now
  field_simp [r2_pos.ne']
  ring

lemma gate_fall : gate = fall ∘ now := by
  funext t
  refine congrArg Real.smoothTransition ?_
  unfold time now
  ring

lemma now_cd : ContDiff ℝ ∞ now := by unfold now; fun_prop

lemma veil_cd : ContDiff ℝ ∞ veil := veil_rise ▸ rise_cd.comp now_cd
lemma gate_cd : ContDiff ℝ ∞ gate := gate_fall ▸ fall_cd.comp now_cd

/-- Temporal sample of a fixed profile. -/
def tick (f : ℝ → ℝ) (p : ESU) := f (now p.1)

/-- Its slope. -/
def tickD (f : ℝ → ℝ) (p : ESU) := r2⁻¹ * tick (deriv f) p

lemma tick_cm {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : Cm ESU ∞ (tick f) :=
  fun p => (ESU.cm_fst p).postcomp (hf.comp now_cd).contDiffAt

lemma tickD_eq {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (p : ESU) :
    tickD f p = deriv (f ∘ now) p.1 := by
  rw [deriv_comp _ (hf.differentiable (by decide) _) (now_cd.differentiable (by decide) _),
    tickD, tick, mul_comm]
  unfold now
  rw [deriv_div_const, deriv_sub_const, deriv_id'', one_div]

lemma tickD_veil (p : ESU) : tickD rise p = deriv veil p.1 :=
  veil_rise ▸ tickD_eq rise_cd p

lemma Ed_tick {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (p : ESU) :
    Ed (tick f) p = tickD f p • ESU.leg 0 := by
  rw [tickD_eq hf]
  funext i
  refine (frD_postcomp _ (ESU.cm_fst p)
    ((hf.comp now_cd).differentiable (by decide) _) i).trans ?_
  change fderiv ℝ _ _ (Ederiv i Prod.fst p) = _
  rw [Ederiv_fst, Pi.smul_apply, smul_eq_mul, ESU.leg, Pi.single_apply]
  split
  · rw [mul_one]
    rfl
  · rw [map_zero, mul_zero]

lemma rise_veil (p : ESU) : tick rise p = veil p.1 := veil_rise ▸ rfl
lemma fall_gate (p : ESU) : tick fall p = gate p.1 := gate_fall ▸ rfl

lemma leap_zero {p : ESU} (h : p.1 ≤ time (-5)) : tick leap p = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith only [(now_mono h).trans_eq (now_time _)])

lemma leap_one {p : ESU} (h : time (-4) ≤ p.1) : tick leap p = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith only [now_mono h, now_time (-4)])

lemma veilD_zero {t : ℝ} (ht : t ∉ Icc (time (-8)) (time (-7))) :
    deriv veil t = 0 := by
  rcases not_and_or.mp ht with h|h
  · have he : veil =ᶠ[𝓝 t] fun _ => 0 :=
      (gt_mem_nhds (lt_of_not_ge h)).mono fun _ hx => veil_zero hx.le
    rw [he.deriv_eq, deriv_const]
  · have he : veil =ᶠ[𝓝 t] fun _ => 1 :=
      (lt_mem_nhds (lt_of_not_ge h)).mono fun _ hx => veil_one hx.le
    rw [he.deriv_eq, deriv_const]

lemma gate_tickD (p : ESU) : gate p.1 * tickD rise p = tickD rise p := by
  by_cases h : p.1 ∈ Icc (time (-8)) (time (-7))
  · rw [gate_one (h.2.trans (time_mono.monotone (by norm_num))), one_mul]
  · rw [tickD_veil, veilD_zero h, mul_zero]

/-- Outside the costing span the field is silent. -/
def Hush {F : Type} [Zero F] (f : ESU → F) : Prop :=
  ∀ p : ESU, p.1 ∉ span → f p = 0

lemma Hush.germ {F : Type} [Zero F] {f : ESU → F} (hf : Hush f)
    {p : ESU} (hp : p.1 ∉ span) :
    f =ᶠ[𝓝 p] fun _ => 0 :=
  (continuous_fst.continuousAt.eventually (isClosed_Icc.isOpen_compl.mem_nhds hp)).mono hf

lemma Hush.sub {F : Type} [AddGroup F] {f g : ESU → F} (hf : Hush f) (hg : Hush g) :
    Hush (f - g) :=
  fun p hp => by rw [Pi.sub_apply, hf p hp, hg p hp, sub_self]

lemma flare_hush (f : ESU → Phase) : Hush (flare f) := by
  intro p hp
  rw [flare, veilD_zero (fun h => hp (Icc_subset_Icc
    (time_mono.monotone (by norm_num)) (time_mono.monotone (by norm_num)) h)), zero_smul]

end

section

variable [Request] [Design] [Scene]

lemma hush_tube {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c : Budget} {A : Hy ℝ} {f : Hy (ESU → F)} (hf : Ev (Hush f))
    (hs : Tube span c A f) :
    Tube univ c A f := by
  intro x hx
  by_cases he : Ev (x 0 ∈ span)
  · exact hs x (he.and hx.right)
  · exact AllJetAt.zero.congr ((hf.and (ev_not.mpr he)).mono fun z =>
      (z.1.germ (p := ESU.exp x) z.2).comp_tendsto tendsExp)

/-- Patches reading on the fabric at scale at most its duration.
Normalized time thus priced at 1 uniformly. -/
structure Clocked (c : Patch) : Prop where
  when : Ev (c.x 0 ∈ fabric)
  scale : c.l ≲[c.b] r2

namespace Clocked
variable {c : Patch} (h : Clocked c)
include h

lemma now_pay : Pay c 1 (fun p => now p.1) := by
  intro k _ _ _ X hp
  have hc : ‖now (c.x 0)‖ ≲[c.b] 1 := by
    have hs := h.when.mono fun h => now_fabric h
    aprice [hs.left, hs.right]
  refine ((JetAt.const hc).add (((hp.mov.map (ContinuousLinearMap.proj 0)).const_smul
    (.refl (r2⁻¹))).mono (show _ ≲[c.b] 1 by
      aprice [h.scale, show Ev (0 < r2) from .of_forall r2_pos]))).congr ?_
  exact .of_forall (Eventually.of_forall fun z => by
    change now (X z 0) = now (c.x 0) + r2⁻¹ * (X z 0 - c.x 0)
    unfold now
    ring)

lemma tick_pay {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    Pay c 1 (tick f) := by
  have he := h.when.mono fun h => now_fabric h
  intro k _ _ _ X hp
  exact (h.now_pay k hp).ruMap
    (AllJetAt.of_compact isCompact_Icc (fun _ _ => hf.contDiffAt) he k)
    (hp.through.mono fun e => congrArg (fun x : V 4 => now (x 0)) e)

lemma tickD_pay {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    Pay c r2⁻¹ (tickD f) := by
  simpa only [mul_one] using! (h.tick_pay (ContDiff.deriv' hf)).scale r2⁻¹

lemma ed_pay {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    Pay c r2⁻¹ (Ed (tick f)) :=
  ((h.tickD_pay hf).linear
    (LinearMap.isLinear (LinearMap.toSpanSingleton ℝ _ (ESU.leg 0)))).at_all (Ed_tick hf)

lemma gate_pay : Pay c 1 (fun p => gate p.1) :=
  (h.tick_pay fall_cd).at_all fun p => (fall_gate p).symm

lemma flare_pay {A : Hy ℝ} {f : Hy (ESU → Phase)} (hf : Pay c A f) :
    Pay c (r2⁻¹ * A) (flare f) :=
  ((h.tickD_pay rise_cd).smul (hf.linear instant_linear)).at_all fun p =>
    congrArg (· • _) (tickD_veil p).symm

end Clocked

variable [Sparse] {x : Hy (V 4)}

lemma plain_clock (hx : Ev (x 0 ∈ fabric)) (hd : Ev (x ∈ dish)) {c : Budget}
    (hc : strap ≤ c) : Clocked (plain c hd) :=
  ⟨hx, show 1 ≲[c] r2 by aprice [hc, r2Pay]⟩

omit [Sparse] in
lemma span_cut (hx : Ev (x ∈ plate span)) : OnCut x :=
  hx.mono fun h => matFabric last (spanMat h)

/-! ## Pilot (smooth and cheap light flares) -/

lemma bright_span : Ev (iSlab span ⊆ lightSlab) := by
  refine ev_forall.mpr fun p => ev_imp.mpr fun hp => ?_
  have hm := sample (span_cut (hp.mono fun h => mapsLog h))
  filter_upwards [hp, hm.bright] with i hp hb
  rwa [halfEL hp.2] at hb

section
variable [UIdx]

omit [Sparse] in
lemma flare_cm (hs : iSlab span ⊆ lightSlab) {f : ESU → Phase}
    (hf : ∀ p ∈ lightSlab, ∀ᶠ t in 𝓝 p, CmAt ESU ∞ f t) :
    ∀ p ∈ ESU.half, ∀ᶠ t in 𝓝 p, CmAt ESU ∞ (flare f) t := by
  intro p hp
  by_cases ht : p.1 ∈ span
  · have hc : ContDiff ℝ ∞ instant :=
      (instant_linear.mk' _).toContinuousLinearMap.contDiff
    exact (hf p (hs ⟨ht, hp⟩)).mono fun t h =>
      ((ESU.cm_fst t).postcomp (ContDiff.deriv' veil_cd).contDiffAt).smul
        (h.postcomp hc.contDiffAt)
  · exact ((flare_hush f).germ ht).eventually_nhds.mono fun _ he =>
      cmAt_const.congr_of_eventuallyEq he

end

theorem makePilot [Dial] [Motives] [LightLift] : Pilot where
  smooth := (bright_span.and LightLift.smooth).mono fun z a => flare_cm z.1 (z.2 a)
  price a := by
    apply hush_tube (.of_forall (flare_hush _))
    intro x hx
    have hx' := span_cut hx
    have h := sample hx'
    have hc := plain_clock (hx'.left) h.here le_rfl
    have hf : Fine x (linLight a) := (LightLift.smooth.and h.bright).mono fun z =>
      (z.1 a _ z.2).self_of_nhds
    have hp : AllJetAt strap ‖a‖ (read (linLight a)) x := fun _ =>
      (viaWords h.here hf).mpr fun v _ =>
        (LightLift.price v a h.bright).mono (b0_le_b1.trans coinStrap.le)
    exact (hc.flare_pay (Patch.pay _ hp)).ordinary.mono (by price [r2Pay])

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Action.Strip.Fitting.makePilot

end

/-! ## Exact activation -/

lemma vat_at {p} {s : ESU → ℝ} {f f' g g' : ESU → Phase}
    (hf : f p = f' p) (hg : g p = g' p) :
    vat s f g p = vat s f' g' p := by
  simp only [vat, toSplit, hf, hg]

section
variable [Request] [Design] [Scene] [Dial]

section
variable [Stage] [UIdx]

lemma strings {f : Control → ESU → Phase} (hf : Weft controlSet cut f)
    (hp : Sound pump)
    (he : ∀ q ∈ controlSet, ∀ p : ESU, p.1 ≤ time (-8) → f q p = pump p) :
    Strings f := by
  intro v p h
  have ht : ContinuousAt (fun q : Control × ESU => q.2.1) p :=
    continuous_fst.continuousAt.comp continuous_snd.continuousAt
  by_cases ha : p.2.1 < time (-8)
  · refine ((hp.cm.Ederivs v _).continuousAt.comp
      continuous_snd.continuousAt).continuousWithinAt.congr_of_eventuallyEq_of_mem ?_ h
    filter_upwards [self_mem_nhdsWithin,
      (ht.eventually (gt_mem_nhds ha)).filter_mono nhdsWithin_le_nhds] with q hq ht
    exact frDs_congr _ _ ((continuous_fst.continuousAt.eventually (gt_mem_nhds ht)).mono
      fun _ hy => he _ hq.1 _ hy.le)
  · have ht' : time (-80) < p.2.1 := (time_mono (by norm_num)).trans_le (not_lt.mp ha)
    have hs : iSlab fabric ⊆ ESU.exp '' cut.region :=
      fun _ hy => ⟨_, mapsLog hy, halfEL hy.2⟩
    apply ((hf.words v).cont p ⟨h.1, hs ⟨⟨ht'.le, h.2.1⟩, h.2.2⟩⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,
      (ht.eventually (lt_mem_nhds ht')).filter_mono nhdsWithin_le_nhds] with q hq ht
    exact ⟨hq.1, hs ⟨⟨ht.le, hq.2.1⟩, hq.2.2⟩⟩

end

variable [Fleet] [Stage] [Decks] [Wave.Puffer] [Yard] [Stands] [Voyage]

section
variable [UIdx]

def Bolt.quiet (b : Bolt) (q : Control) : ESU → Phase :=
  vat (tick rise) pump (b.soft q)

def Bolt.live (b : Bolt) (q : Control) : ESU → Phase :=
  vat (tick leap) (b.quiet q) (b.rich q)

def Bolt.paired (b : Bolt) (q : Control) : Diptych :=
  ⟨b.quiet q, b.live q, b.hatch, b.hatch⟩

namespace Grade
variable {b : Bolt} (h : Grade b) {q : Control} (hq : q ∈ controlSet) {p : ESU}
include h hq

lemma quiet_sound : Sound (b.quiet q) :=
  h.pump_clear.toSound.vat (h.soft_clear hq).toSound (tick_cm rise_cd)

lemma live_early (ht : p.1 ≤ time (-5)) : b.live q p = b.quiet q p :=
  vat_zero (leap_zero ht) ((h.quiet_sound hq).good p)

lemma quiet_late (ht : time (-7) ≤ p.1) : b.quiet q p = b.soft q p :=
  vat_one ((rise_veil p).trans (veil_one ht)) ((h.soft_clear hq).good p)

lemma before (ht : p.1 ≤ time (-8)) :
    b.quiet q p = pump p ∧ b.live q p = pump p := by
  rw [h.live_early hq (ht.trans (time_mono.monotone (by norm_num))), and_self]
  exact vat_zero ((rise_veil p).trans (veil_zero ht)) (h.pump_clear.good p)

lemma full_germ (ht : time (-7) < p.1) :
    b.quiet q =ᶠ[𝓝 p] b.soft q ∧
      b.live q =ᶠ[𝓝 p] vat (tick leap) (b.soft q) (b.rich q) := by
  have he : b.quiet q =ᶠ[𝓝 p] b.soft q :=
    (continuous_fst.continuousAt.eventually (lt_mem_nhds ht)).mono fun _ ht =>
      h.quiet_late hq ht.le
  exact ⟨he, he.mono fun _ e => vat_at e rfl⟩

lemma edge [EdgeAPI] (hr : Rim b) (ht : p.1 ≤ time 12) (hz : ESU.z p = 0) :
    Edge p (b.quiet q p - pump p) ∧ Edge p (b.live q p - pump p) := by
  have he : Edge p (pump p - pump p) := by rw [sub_self]; exact EdgeAPI.edge_zero p
  rcases le_total p.1 (time (-8)) with ha|ha
  · rw [(h.before hq ha).1, (h.before hq ha).2]
    exact ⟨he, he⟩
  · obtain ⟨hf, hg⟩ := hr q hq p
      ⟨⟨(time_mono.monotone (by norm_num)).trans ha, ht⟩, hz.ge⟩ hz
    exact ⟨vat_edge he hf, vat_edge (vat_edge he hf) hg⟩

variable [SplitAPI]

lemma same (he : q.1 ≤ 1/2) : b.live q = b.quiet q := by
  funext p
  rcases le_total p.1 (time (-5)) with ha|ha
  · exact h.live_early hq ha
  · have ht : time (-7) < p.1 := (time_mono (by norm_num)).trans_le ha
    rw [(h.full_germ hq ht).1.self_of_nhds, (h.full_germ hq ht).2.self_of_nhds, h.half hq he]
    exact vat_same ((h.soft_clear hq).good p)

variable [Gauge.API] [Theory]

omit hq in
lemma continuity [Quantitative] : Strings b.quiet ∧ Strings b.live := by
  have hs := h.pump_clear.toSound
  have hf := (Weft.const hs.cm).vat h.soft_weft (tick_cm rise_cd)
  have hg := hf.vat h.rich_weft (tick_cm leap_cd)
  exact ⟨strings hf hs (fun _ hq _ ht => (h.before hq ht).1),
    strings hg hs (fun _ hq _ ht => (h.before hq ht).2)⟩

variable [RawAPI]

omit [Gauge.API] [Theory] in
lemma live_sound : Sound (b.live q) :=
  (h.quiet_sound hq).vat (h.rich_sound hq) (tick_cm leap_cd)

omit [Gauge.API] [Theory] in
lemma live_late (ht : time (-3) ≤ p.1) : b.live q =ᶠ[𝓝 p] b.rich q :=
  (continuous_fst.continuousAt.eventually
    (lt_mem_nhds (show time (-4) < _ from (time_mono (by norm_num)).trans_le ht))).mono
      fun y ht => vat_one (leap_one ht.le) ((h.rich_sound hq).good y)

lemma tag [EdgeAPI] [Atlas] (hr : Rim b) (ht : 0 ≤ time (-8)) :
    Tagged (-8) (-3) 12 q (b.paired q) := by
  have hf := h.quiet_sound hq
  have hg := h.live_sound hq
  have hp (p : ESU) (hp : p ∈ iSlab (Icc (time (-3)) (time 12))) :
      ESU.log p ∈ plate fabric :=
    plate_mono (Icc_subset_Icc (time_mono.monotone (by norm_num)) le_rfl) (mapsLog hp)
  refine ⟨⟨hf.cm, fun _ hh => (h.before hq (le_trans hh.1 ht)).1,
      fun p _ => hf.good p, fun _ ht hz => (h.edge hq hr ht hz).1, ?_⟩,
    ⟨hg.cm, fun _ hh => (h.before hq (le_trans hh.1 ht)).2,
      fun p _ => hg.good p, fun _ ht hz => (h.edge hq hr ht hz).2, ?_⟩,
    h.smooth, h.smooth, fun _ => h.before hq, h.same hq, ?_⟩
  · intro p hh
    exact (not_le_of_gt (time_mono (by norm_num)) (hh.1.1.trans hh.1.2)).elim
  · intro p hh
    refine (residual_germ (h.live_late hq hh.1.1)).trans ?_
    rw [←halfEL hh.2]
    exact h.rich_zero (hp p hh) hq
  · intro p hh
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h.dock (hp p hh) hq
    dsimp only at h₁ h₂ h₃ h₄
    rw [halfEL hh.2] at h₁ h₂ h₃ h₄
    refine ⟨h₁, h₂, h₃, fun _ => ?_⟩
    change _ • (b.live q p).metric = _
    rw [(h.live_late hq hh.1.1).self_of_nhds, rich_metric, h₄]
    rfl

end Grade
end
end

section
variable [Request] [Design] [Moment] [StagePt]

lemma head_gap (f g u v : ESU → Phase) (p : ESU) :
    (head g - flare u - flare v) p =
      gate p.1 • ((residual g p - tickD rise p • instant (f p - pump p)) -
        residual pump p) +
      flare (f - pump - u - v) p := by
  simp only [Pi.sub_apply, head, flare, ← tickD_veil, smul_sub,
    instant_linear.map_sub, smul_smul, gate_tickD]
  abel

end

/-! ## Quote the two turn-ons -/

section

variable {c : Patch} {A B : Hy ℝ} {f g : Hy (ESU → Phase)}

structure Charge (c : Patch) (A B : Hy ℝ) (f g : Hy (ESU → Phase)) : Prop where
  phase : Pay c (A/c.w) (g - f)
  conn : Pay c A (Phase.a ∘ (g - f))
  res : Pay c (B/c.w) (residual g - residual f)
  row : Pay c B (Res.F ∘ (residual g - residual f))

lemma Charge.congr {f' g' : Hy (ESU → Phase)}
    (h : Charge c A B f g)
    (hf : Ev (f' =ᶠ[𝓝 (ESU.exp c.x)] f)) (hg : Ev (g' =ᶠ[𝓝 (ESU.exp c.x)] g)) :
    Charge c A B f' g' := by
  have e := (hg.and hf).mono fun z => z.1.sub z.2
  have r := (hg.and hf).mono fun z => (residual_germs z.1).sub (residual_germs z.2)
  exact ⟨h.phase.congr e, h.conn.congr (e.mono fun h => h.fun_comp _),
    h.res.congr r, h.row.congr (r.mono fun h => h.fun_comp _)⟩

lemma Charge.refl : Charge c A B f f where
  phase := Pay.zero.at_all fun _ => sub_self _
  conn := Pay.zero.at_all fun _ => congrArg Phase.a (sub_self _)
  res := Pay.zero.at_all fun _ => sub_self _
  row := Pay.zero.at_all fun _ => congrArg Res.F (sub_self _)

lemma PairPay.charge (h : PairPay c A (dyed c.w f) (dyed c.w g))
    (hf : Ev (Sound f)) (hg : Ev (Sound g))
    (hf' : Pay c (c.w * B) (stamped c.w f)) (hg' : Pay c (c.w * B) (stamped c.w g)) :
    Charge c A B f g where
  phase := Pay.unscale ((h.decoded hf hg).diff.at_all fun p => smul_sub c.w (g p) (f p)) c.sp.pos
  conn := h.conn.diff
  res := hg'.whole.sub hf'.whole
  row := hg'.row.sub hf'.row

variable [Request] [Design] [Scene]

lemma bundle {x : Hy (V 4)} {q : Hy (V 4 → ℝ)} (sp : Spot coin q r2 (waist q m x) x)
    (h : Charge ⟨_, _, _, _, _, sp⟩ m (m/r2) f g) (k : ℕ) :
    Bill q m m f g k x :=
  ⟨h.phase k, h.conn k, h.res k, h.row k⟩

lemma unbundle {x : Hy (V 4)} {q : Hy (V 4 → ℝ)} (sp : Spot coin q r2 (waist q m x) x)
    (hs : ∀ k, Bill q m m f g k x) :
    Charge ⟨_, _, _, _, _, sp⟩ m (m/r2) f g :=
  ⟨fun k => (hs k).phase, fun k => (hs k).conn,
    fun k => (hs k).res, fun k => (hs k).row⟩

lemma PairPay.leap_charge [GeoExterior]
    (h : PairPay c A (dyed c.w f) (dyed c.w g))
    (hf : Ev (Sound f)) (hg : Ev (Sound g))
    (hf' : Pay c B (residual f)) (hg' : Pay c B (residual g))
    (hc : Clocked c)
    (ha : A^2 ≲[c.b] c.w * B) (hb : r2⁻¹ * A ≲[c.b] B) :
    Charge c A B f (vat (tick leap) f g) := by
  have hs := hc.tick_pay leap_cd
  exact (h.dye_vat hs).charge hf
    ((hf.and hg).mono fun z => z.1.vat z.2 (tick_cm leap_cd)) hf'.stamp
    (h.cost hf hg hs (.of_forall (tick_cm leap_cd)) (hc.ed_pay leap_cd)
      hf'.stamp hg'.stamp ha (by aprice [hb]))

end

section
variable [Request] [Design] [Scene] [Dial] [Fleet] [Stage]
  [Wave.Puffer] [Yard] [Decks] [Stands] [Motives]

-- Fixed working assumptions in these internal lemmas.

set_option linter.unusedSectionVars false

variable [Sparse] [StageOK] [Match] [Arenas] [StandsAPI]
  [Atlas] [Theory] [Quantitative]
  [LightBase] [WC.LightEuler] [DeckPrice] [Gauge.API] [Canvas.EmptyAPI]
  [ReflectionAPI]

variable [Voyage] [GeoExterior] [RawAPI] [SplitAPI]
variable {b : Hy Bolt} {q : Hy Control} {x : Hy (V 4)}

namespace Eye
variable (h : Eye b q x)
include h

lemma clock {c : Budget} (hc : strap ≤ c) : Clocked (h.flat c) :=
  plain_clock h.mem.left _ hc

lemma leap_fee :
    Charge h.motif m (m/r2) (b.soft q) (vat (tick leap) (b.soft q) (b.rich q)) := by
  have hw : Ev (m ≤ h.motif.w) := by
    exact (sharpScales.facts (optic ∘ read b.hatch) x).1.mono fun z => z.2.2.1
  exact h.duet.leap_charge h.soft_sound h.rich_sound
    (h.ink_pay (h.soft_res.mono (by price []))) (h.ink_pay h.rich_res)
    ⟨h.mem.left, show r2 ≲[coin] r2 from .refl _⟩
    (show m^2 ≲[coin] h.motif.w * (m/r2) by price [hw])
    (show r2⁻¹ * m ≲[coin] m/r2 by price [])

lemma live_fee :
    Charge h.motif m (m/r2) (b.quiet q) (b.live q) := by
  by_cases ht : Ev (time (-7) < x 0)
  · have he := ((h.grade.and h.playing.mem).and ht).mono fun z =>
      z.1.1.full_germ z.1.2 (p := ESU.exp x) z.2
    exact h.leap_fee.congr he.left he.right
  · refine (Charge.refl (f := b.quiet q)).congr (.of_forall .rfl) ?_
    filter_upwards [h.grade, h.playing.mem, ev_not.mpr ht] with i hg hq ht
    have he : (ESU.exp x).1 < time (-5) :=
      (not_lt.mp ht).trans_lt (time_mono (by norm_num))
    exact (continuous_fst.continuousAt.eventually (gt_mem_nhds he)).mono fun _ ht =>
      hg.live_early hq ht.le

lemma pump_clear : Ev (Clear pump) :=
  h.room.mono fun h => h.pump_clear

lemma pump_sound : Ev (Sound pump) :=
  h.pump_clear.mono fun h => h.toSound

lemma pump_cheap : AllJetAt coin 1 (read pump) x :=
  (pump_price h.sample.here).mono (by price [])

lemma pump_res : AllJetAt coin m (read (residual pump)) x := by
  simpa only [pow_one] using residue_price h.sample.here 1

lemma pair {c : Budget} {A : Hy ℝ} (hc : coin ≤ c)
    (hd : AllJetAt c A (read (b.soft q - pump)) x) :
    PairPay (h.flat c) A pump (b.soft q) :=
  ⟨h.pay (h.pump_cheap.mono_budget hc), h.pay (h.soft_cheap.mono_budget hc), h.pay hd⟩

lemma quote : Quote (b.paired q) x := by
  have hc : PairPay (h.flat rope) m pump (b.quiet q) :=
    (h.pair coinRope.le h.soft_fee).vat_one h.pump_sound h.soft_sound
      ((h.clock strapRope.le).tick_pay rise_cd) (.of_forall (tick_cm rise_cd))
  have hs := hc.residual_one h.pump_sound
    ((h.grade.and h.playing.mem).mono fun z => z.1.quiet_sound z.2)
  exact ⟨⟨hc.diff.ordinary, (h.pump_res.mono_budget coinRope.le).fitAfter
      (f := read (residual (b.quiet q))) hs.diff.ordinary,
    h.hatch_quote⟩, bundle (h.sees.cell.spot sharpScales) (f := b.quiet q) (g := b.live q)
      h.live_fee⟩

lemma flash :
    Pay (h.flat strap) m (fun p =>
      residual (vat (tick rise) pump (b.soft q)) p -
        tickD rise p • instant (b.soft q p - pump p)) :=
  (h.pair coinStrap.le (h.soft_fee.fitCash (show m ≺[rope] m ^ (0.5:ℝ) by
    price [mSmall]))).flash (s := tick rise) (r := tickD rise) h.pump_clear h.soft_clear
    (h.pay (h.pump_res.mono_budget coinStrap.le))
    (h.pay (h.soft_res.mono_budget coinStrap.le))
    ((h.clock le_rfl).tick_pay rise_cd) (.of_forall (tick_cm rise_cd))
    (.of_forall (Ed_tick rise_cd)) (by price [])

lemma fitted :
    AllJetAt strap (m + M ^ (0.05:ℝ) * ‖Launch.amp q‖)
      (read (head (b.paired q).quiet - flare (linLight (Launch.amp q)) - flare (b.even q))) x := by
  have hc := h.clock le_rfl
  have ha := hc.gate_pay.shade (h.flash.sub (h.pay (h.pump_res.mono_budget coinStrap.le)))
  have hb := hc.flare_pay (h.pay (h.parity.mono_budget coinStrap.le))
  simp only [Bolt.paired, Bolt.quiet]
  refine Pay.ordinary (hx := h.sample.here)
    (((ha.mono ?_).add (hb.mono ?_)).at_all (head_gap (b.soft q) _ _ _))
  · change _ ≲[strap] _
    price []
  · change _ ≲[strap] _
    simp only [slack, mul_add]
    price [r2Pay]

end Eye

variable [LightLift] [EdgeAPI]

lemma admission (hg : Ev (Grade b)) : Admission b.paired where
  input := {
    valid := by
      filter_upwards [hg, Eye.rim hg, fabTime] with i hg hr ht
      exact fun _ hq => ⟨hg.tag hq hr (ht.1.le.trans (time_mono.monotone (by norm_num))), rfl⟩
    cont := hg.mono fun h => h.continuity
    price := fun hq _ hx => Eye.quote ⟨hg, hq, hx⟩
  }
  stand := hg.mono fun h _ _ => h.at_hatch
  parity {w} hw := ⟨b.even w,
    ((bright_span.and (Eye.even_near hg hw)).mono fun z => flare_cm z.1 z.2).and
      (Eye.even_invariant b w),
    fun _ hx => Eye.fitted ⟨hg, hw, span_cut hx⟩⟩

end

/-! ## Delivery -/

variable [Request] [Design] [Scene] [Dial] [Fleet] [Stage]
  [Wave.Puffer] [Yard] [Decks] [Stands] [Motives]

variable [Sparse] [StageOK] [Match] [Arenas] [StandsAPI]
  [Atlas] [Theory] [Quantitative]
  [LightBase] [WC.LightEuler] [DeckPrice] [Gauge.API] [Canvas.EmptyAPI]
  [ReflectionAPI]

variable [GeoExterior] [RawAPI] [SplitAPI] [DeckBase] [LightLift] [EdgeAPI]

theorem makePreparation : Preparation where
  albums := by
    intro
    obtain ⟨b, hg⟩ := exists_bolt
    exact ⟨_, admission hg⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Action.Strip.Fitting.makePreparation

end Fitting
end

section
open Fitting
open Ultra Years WGeo Launch Align

/-! ## Boarding and choice of seed

Choose the two albums together. The history parts of the seed are
just projections.
-/

class Boarding [Request] [Design] [Scene] [Dial] [Fleet] [Stage]
    [Wave.Puffer] [Yard] [Decks] [Stands] [Motives] [RM.Primitive] where
  draft [Voyage] [UIdx] : Album
  voyage [Voyage] [UIdx] : Album
  admits [Voyage] : Admission draft
  sew [Voyage] : Stitched draft voyage

end

namespace Fitting
open scoped PolyFamily

open Set Filter
open Ultra Years WGeo Canvas CEFE Align Launch Ruler Soft.Geo
open scoped Real Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise
open scoped Launch.Price
sb_fix_matrix

export Boarding (draft voyage)

section
variable [Request] [Design] [Scene] [Dial] [Fleet] [Stage]
  [Wave.Puffer] [Yard] [Decks] [Stands] [Motives]

variable [RM.Primitive]

theorem has_boarding [Preparation] [Solver] : Nonempty Boarding := by
  have hd (v : Voyage) : ∃ a b : Hy Album, Admission a ∧ Stitched a b := by
    obtain ⟨a, ha⟩ := Preparation.albums
    obtain ⟨b, hb⟩ := Solver.stitch a ha.input
    exact ⟨a, b, ha, hb⟩
  choose a b h using hd
  exact ⟨⟨a inferInstance, b inferInstance, (h _).1, (h _).2⟩⟩

@[instance_reducible] def makeBoarding [Preparation] [Solver] : Boarding :=
  Classical.choice has_boarding

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Action.Strip.Fitting.makeBoarding

end

section

/-- Cutoff for slide; temporal support strictly within costing times. -/
def clip (t : ℝ) :=
  Real.smoothTransition (t + 12) * Real.smoothTransition (14 - 2*t)

/-- Angular cutoff, active near the unit sphere. -/
def hem (r : ℝ) :=
  Real.smoothTransition (4*r - 2) * Real.smoothTransition (8 - 4*r)

/-- Normalize (only used away from the origin). -/
def unify (θ : V 3) := (rad θ)⁻¹ • θ

/-- Straight radius. -/
def ray [Request] [Design] [Moment] (t : ℝ) := t - edgeTime

def spoke (t : ℝ) (θ : V 3) (χ : ℝ) := vecT t (χ • θ)

def slope (a : V 4 → ℝ) (θ : V 3) (x : V 4) :=
  -fderiv ℝ a x (vecT 0 θ)

/-- We will adjust the straight radius by a Newton step in `a`.
Slide is *straight minus adjusted*, with extra cutoffs for global use. -/
def run [Request] [Design] [Moment] (a : V 4 → ℝ) (t : ℝ) (θ : V 3) :=
  let x := spoke t (unify θ) (ray t)
  clip (now t) * hem (rad θ) * (-(pin1 (slope a (unify θ) x) * a x))

variable [Request] [Design] [Scene] [Dial] [Fleet] [Stage]
  [Wave.Puffer] [Yard] [Decks] [Stands] [Motives]
variable [RM.Primitive] [Boarding]

@[instance_reducible] def makeSeed : Seed where
  seed q := (voyage q).live
  calm q := (voyage q).quiet
  seam q := (voyage q).exit
  slide q := run (voyage q).opt

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Action.Strip.Fitting.makeSeed

end

attribute [local instance] makeSeed

/-! ## On the graph -/

def action (a : Frm TAlg) (i j : Fin 4) := (ESU.A₀ i).br (a j)

lemma action_linear : IsLinearMap ℝ action := by poly_fam

lemma grad_eq (a : ESU → Frm TAlg) (p : ESU) :
    connGrad a p = Ed a p - christ₁ (a p) + action (a p) := by
  rw [← ED₁_eq]
  rfl

section
variable {c : Patch} {A : Hy ℝ} {f : Hy (ESU → Phase)}

lemma Pay.a (hf : Pay c A f) : Pay c A (Phase.a ∘ f) :=
  hf.fst

lemma graph_pay (hs : Fine c.x f)
    (hf : Pay c (A/c.w) f) (ha : Pay c A (Phase.a ∘ f)) :
    Pay c (A/c.w) (graph f) := by
  have he : Pay c (A/c.w) (Ed (Phase.a ∘ f)) :=
    fun k => .pi (c.sp.der (hs.mono fun h => h.fst) (ha (k+1)))
  refine hf.prod ?_
  exact ((he.sub (hf.a.linear christ₁_linear)).add (hf.a.linear action_linear)).at_all
    (grad_eq _)

lemma sub_price {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c : Budget} {x : Hy (V 4)} {f g : Hy (ESU → F)}
    (hf : AllJetAt c A (read f) x) (hg : AllJetAt c A (read g) x) :
    AllJetAt c A (read (f - g)) x :=
  hf.sub hg

lemma graph_price {c : Budget} {x : Hy (V 4)}
    (hx : Ev (x ∈ dish)) (hs : Fine x f) (hf : AllJetAt c A (read f) x) :
    AllJetAt c A (read (graph f)) x := by
  have hp := (plain c hx).pay hf
  have h := (graph_pay hs (hp.mono (show A ≲[c] A / 1 by aprice [])) hp.a).ordinary
  exact h.mono (show A / 1 ≲[c] A by aprice [])

end

private lemma five_fees {r : Budget} {a b c d e A B : Hy ℝ}
    (ha : a ≲[r] A) (hb : b ≲[r] A) (hc : c ≲[r] B) (hd : d ≲[r] B) (he : e ≲[r] A) :
    max (a/A) (max (b/A) (max (c/B) (max (d/B) (e/A)))) ≲[r] 1 := by
  aprice [ha, hb, hc, hd, he]

lemma graph_zero (p : ESU) : graph 0 p = 0 := by
  have he : Ed (0 : ESU → Frm TAlg) p = 0 := by
    funext i
    exact congr_fun (frDs_zero _ [i]) p
  refine Prod.ext ?_ ?_
  · rfl
  change connGrad 0 p = 0
  rw [grad_eq, he, Pi.zero_apply, christ₁_linear.map_zero, action_linear.map_zero,
    sub_zero, add_zero]

lemma quiet_germ [StagePt] {f : ESU → Phase} {p} (hf : f =ᶠ[𝓝 p] pump) :
    paper f =ᶠ[𝓝 p] 0 ∧ residual f - residual pump =ᶠ[𝓝 p] 0 :=
  ⟨hf.eventually_nhds.mono fun _ h =>
    (graph_germ (h.mono fun _ e => sub_eq_zero.mpr e)).trans (graph_zero _),
   (residual_germs hf).mono fun _ => sub_eq_zero.mpr⟩

lemma silent {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ESU → E} {p} (hf : f =ᶠ[𝓝 p] 0) (v : List (Fin 4)) :
    Ederivs v f p = 0 :=
  (frDs_congr _ v hf).trans (congr_fun (frDs_zero ..) p)

/-! ## Invoice for the voyage -/

section
variable [Request] [Design] [Scene] [Dial] [Fleet] [Stage]
  [Wave.Puffer] [Yard] [Decks] [Stands] [Motives]
variable [RM.Primitive] [Boarding]

variable [Voyage]

section
variable [UIdx]

lemma calm_eq (q : Control) : calm q = (voyage q).quiet := rfl
lemma seed_eq (q : Control) : seed q = (voyage q).live := rfl

def seamWidth (q : Control) := waist (voyage q).opt m

abbrev Marked (q : Control) := Tagged (-9) (-1) 6 q (voyage q)

/-- Paper, residual and connection costs combined. -/
def dues (v : List (Fin 4)) (q : Control) (p : ESU) : ℝ :=
  max (‖Ederivs v (paper (calm q)) p‖ / m)
    (max (‖Ederivs v (residual (calm q) - residual pump) p‖ / m)
      (max (‖Ederivs v (paper (seed q)) p‖ / m⁻¹^v.length)
        (max (‖Ederivs v (residual (seed q) - residual pump) p‖ / m⁻¹^v.length)
          (‖(paper (seed q) p).vals.a‖ / m))))

lemma certainly_paid {v : List (Fin 4)} {q : Control} {p : ESU} {c : ℝ}
    (h : dues v q p ≤ M ^ c) : Cost q v c p := by
  have hm : 0 < m⁻¹^v.length := pow_pos (inv_pos.mpr m_pos) _
  simp only [dues, max_le_iff, div_le_iff₀' m_pos, div_le_iff₀' hm] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

lemma dues_old {q : Control} (h : Marked q) {p : ESU} (hp : p.1 < time (-9))
    (v : List (Fin 4)) : dues v q p = 0 := by
  have ht := (continuous_fst.continuousAt.eventually (gt_mem_nhds hp)).mono
    (fun p hp => h.before p hp.le)
  obtain ⟨h₁, h₂⟩ := quiet_germ (f := calm q) (ht.mono fun _ h => h.1)
  obtain ⟨h₃, h₄⟩ := quiet_germ (f := seed q) (ht.mono fun _ h => h.2)
  rw [dues, silent h₁, silent h₂, silent h₃, silent h₄, h₃.self_of_nhds,
    show ((0 : ESU → State) p).vals.a = 0 from rfl]
  simp

end

structure View (q : Hy Control) (x : Hy (V 4)) : Prop where
  play : Playing q
  mem : Ev (x ∈ mat (time 7))

variable {q : Hy Control} {x : Hy (V 4)}

/-! ### Receipt prices in conormal cells -/

-- Fixed working assumptions in these internal lemmas.

set_option linter.unusedSectionVars false
variable [StageOK] [Match] [Sparse]

lemma in_span (hq : Playing q) (hx : Ev (x ∈ plate span)) : View q x :=
  ⟨hq, hx.mono fun h => spanMat h⟩

lemma Playing.marked (h : Playing q) : Ev (Marked q) :=
  (h.mem.and Boarding.sew.valid).mono fun z => (z.2 _ z.1).1

lemma Playing.cm (h : Playing q) :
    Ev (Cm ESU ∞ (seed q) ∧ Cm ESU ∞ (calm q) ∧ Cm ESU ∞ pump) :=
  (h.marked.and StageOK.background).mono fun z =>
    ⟨z.1.live.smooth, z.1.quiet.smooth, z.2.smooth⟩

namespace View
variable (h : View q x)
include h

lemma fab : OnCut x := h.mem.mono fun h => matFabric last h
lemma here : Ev (x ∈ dish) := matDish (.of_forall last) h.mem

lemma smooth_quote : SmoothQuote x (voyage q) :=
  (Boarding.sew.price h.play.mem h.mem).1.1

lemma cell : Cell (voyage q).opt x :=
  opticCell h.fab (h.play.marked.mono fun h => cd_read (h.pale _))
    (h.smooth_quote.2.2.mono (by price []))

abbrev rack : Patch := ⟨coin, x, _, _, _, h.cell.spot sharpScales⟩

lemma charge : Charge h.rack m (m/r2) (calm q) (seed q) :=
  unbundle h.rack.sp (Boarding.sew.price h.play.mem h.mem).1.2

lemma rack_graph :
    Pay h.rack (m/h.rack.w) (graph (seed q - calm q)) :=
  graph_pay (h.play.cm.mono fun z => (z.1.sub z.2.1) _) h.charge.phase h.charge.conn

lemma rack_clock : Clocked h.rack :=
  ⟨Ev.left h.fab, show r2 ≲[coin] r2 from .refl _⟩

lemma delta_calm : AllJetAt rope m (read (calm q - pump)) x :=
  h.smooth_quote.1

lemma paper_calm : AllJetAt rope m (read (paper (calm q))) x :=
  graph_price h.here (h.play.cm.mono fun z => (z.2.1.sub z.2.2) _) h.delta_calm

lemma error_calm : AllJetAt rope m (read (residual (calm q) - residual pump)) x := by
  simp only [calm_eq]
  exact sub_price h.smooth_quote.2.1
    ((residue_price h.here 1).mono_budget coinRope.le |>.mono (by price []))

abbrev box : Patch := ⟨rope, x, _, _, _, h.rack.sp.wider coinRope.le⟩

lemma box_rack {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {A : Hy ℝ}
    {f : Hy (ESU → F)} (hf : Pay h.rack A f) : Pay h.box A f :=
  fun k => h.rack.sp.send (hf k) coinRope.le

lemma width : Ev (0 < seamWidth q x ∧ m ≤ seamWidth q x ∧ seamWidth q x ≤ r2) :=
  (sharpScales.facts _ _).1.mono fun z => ⟨z.1.trans_le z.2.2.1, z.2.2⟩

lemma box_conn : Pay h.box m (Phase.a ∘ (seed q - pump)) := by
  have ha : Pay h.box m (Phase.a ∘ seed q - Phase.a ∘ calm q) :=
    h.box_rack h.charge.conn
  exact ha.link (h.box.pay h.delta_calm).a

lemma paper_seed : Pay h.box 1 (paper (seed q)) := by
  have hf := (h.box_rack h.charge.phase).link
    ((h.box.pay h.delta_calm).mono (show m ≲[rope] m / seamWidth q x by price [h.width]))
  exact (graph_pay (h.play.cm.mono fun z => (z.1.sub z.2.2) _) hf h.box_conn).mono
    (show m / seamWidth q x ≲[rope] 1 by price [h.width])

lemma error_seed : Pay h.box 1 (residual (seed q) - residual pump) :=
  ((h.box_rack h.charge.res).mono
    (show m / r2 / seamWidth q x ≲[rope] 1 by price [h.width, mFine])).link
    ((h.box.pay h.error_calm).mono (show m ≲[rope] 1 by price []))

lemma rough {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Hy (ESU → F)}
    (hs : Fine x f) (hf : Pay h.box 1 f) (v : List (Fin 4)) :
    ‖Ederivs v f (ESU.exp x)‖ ≲[rope] m⁻¹^v.length :=
  (h.box.sp.words hs (hf _) v le_rfl).trans
    (show 1 / seamWidth q x ^ v.length ≲[rope] m⁻¹^v.length by price [h.width])

lemma dues_bound (v : List (Fin 4)) :
    dues v q (ESU.exp x) ≲[rope] 1 := by
  have ha := h.rough (f := paper (seed q))
    (h.play.cm.mono fun z => graph_cm (z.1.sub z.2.2) _) h.paper_seed v
  have hb := h.rough (f := residual (seed q) - residual pump)
    (h.play.cm.mono fun z => ((residual_cm z.1).sub (residual_cm z.2.2)) _) h.error_seed v
  have hf : Fine x (paper (calm q)) :=
    h.play.cm.mono fun z => graph_cm (z.2.1.sub z.2.2) _
  have hg : Fine x (residual (calm q) - residual pump) :=
    h.play.cm.mono fun z => ((residual_cm z.2.1).sub (residual_cm z.2.2)) _
  have hc := (viaWords h.here hf).mp (h.paper_calm _) v le_rfl
  have hd := (viaWords h.here hg).mp (h.error_calm _) v le_rfl
  have he : ‖(paper (seed q) (ESU.exp x)).vals.a‖ ≲[rope] m :=
    h.box.sp.val (h.box_conn 0)
  exact five_fees hc hd ha hb he

end View

lemma bound_dues (hq : Playing q) {p : Hy ESU}
    (hp : Ev (p ∈ iSlab (Iic (time 6)))) (v : List (Fin 4)) : dues v q p ≲[rope] 1 := by
  by_cases ht : Ev (p.1 < time (-9))
  · exact (.trans (.of_ev_eq ((hq.marked.and ht).mono fun z => dues_old z.1 z.2 v))
      (show 0 ≲[rope] 1 by aprice []))
  · have h : View q (ESU.log p) :=
      ⟨hq, (hp.and (ev_not.mpr ht)).mono fun z =>
        mapsLog ⟨⟨(time_mono.monotone (by norm_num)).trans (not_lt.mp z.2),
          le_trans z.1.1 (time_mono.monotone (by norm_num))⟩, z.1.2⟩⟩
    exact .trans (.of_ev_eq (hp.mono fun z => congrArg (dues v q) (halfEL z.2).symm))
      (h.dues_bound v)

lemma dues_control (j : ℕ) : ∃ c : ℝ, Ev (∀ v : List (Fin 4), v.length ≤ j →
    ∀ w ∈ controlSet, ∀ p ∈ iSlab (Iic (time 6)), Cost w v c p) := by
  obtain ⟨C, hC, _, hu⟩ := rope.uniform
    (fun t : List (Fin 4) × Control × ESU =>
      t.1.length ≤ j ∧ t.2.1 ∈ controlSet ∧ t.2.2 ∈ iSlab (Iic (time 6)))
    (fun t => dues t.1 t.2.1 t.2.2) (fun _ => 1)
    (fun t ht => by
      have hv : ∃ v, Ev (t.1 = v) := by
        by_contra h
        have hf : Ev (∀ v : List (Fin 4), v.length ≤ j → t.1 ≠ v) :=
          (eventually_all_finite (List.finite_length_le _ _)).mpr fun v _ =>
            ev_not.mpr (fun e => h ⟨v, e⟩)
        obtain ⟨_, hf, ht⟩ := (hf.and ht).exists
        exact hf _ ht.1 rfl
      obtain ⟨v, hv⟩ := hv
      exact .trans (.of_ev_eq (hv.mono fun e => by rw [e]))
        (bound_dues ht.right.left ht.right.right v))
  obtain ⟨c, hc⟩ := rope_iff.mp (rope.bound_one.mpr hC)
  simp only [abs_one, mul_one] at hc hu
  refine ⟨c, (hu.and hc).mono fun z v hv q hq p hp => certainly_paid ?_⟩
  exact ((le_abs_self _).trans (z.1 (v, q, p) ⟨hv, hq, hp⟩)).trans ((le_abs_self _).trans z.2)

end

section
variable [Request] [Design] [Scene] [Dial] [Fleet] [Stage]
  [Wave.Puffer] [Yard] [Decks] [Stands] [Motives]
variable [RM.Primitive] [Boarding]

theorem makeBasic [StageOK] [Match] [Sparse] : Basic where
  valid := Boarding.sew.valid.mono fun h q hq => by
    obtain ⟨ht, hg⟩ := h q hq
    exact ⟨ht.live, hg, fun _ hp => (ht.before _ hp.1).2, ht.quiet.smooth,
      fun _ hp => (ht.before _ hp.1).1, ht.same⟩
  cont := Boarding.sew.cont.mono fun h => ⟨h.2, h.1⟩
  cost := dues_control

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Action.Strip.Fitting.makeBasic

end

/-! ## Transport the head price -/

section
variable [Request] [Design]

section
variable [Moment] [StagePt]

lemma head_support {f : ESU → Phase} (hf : ∀ p : ESU, p.1 ≤ time (-9) → f p = pump p)
    {p : ESU} (ht : p.1 ∉ Icc (time (-9)) (time 0)) : head f p = 0 := by
  rcases not_and_or.mp ht with h|h
  · have e : f =ᶠ[𝓝 p] pump :=
      (continuous_fst.continuousAt.eventually (gt_mem_nhds (lt_of_not_ge h))).mono
        fun _ h => hf _ h.le
    rw [head, residual_germ e, sub_self, smul_zero]
  · rw [head, gate_zero (le_of_not_ge h), zero_smul]

lemma head_cm {f : ESU → Phase} (hf : Cm ESU ∞ f) (hg : Cm ESU ∞ pump) :
    Cm ESU ∞ (head f) :=
  fun p => ((ESU.cm_fst p).postcomp gate_cd.contDiffAt).smul
    ((residual_cm hf p).sub (residual_cm hg p))

lemma head_sub (f g : ESU → Phase) (p : ESU) :
    (head f - head g) p = gate p.1 • (residual f - residual g) p := by
  rw [Pi.sub_apply, head, head, ←smul_sub, sub_sub_sub_cancel_right]
  rfl

end

variable [Scene] [Stage] {c : Patch} {A : Hy ℝ} {f g : Hy (ESU → Phase)}

omit [Request] [Design] [Scene] [Stage] in
lemma tube_link {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g u v : Hy (ESU → E)} {i : Hy (Set ℝ)} {c : Budget}
    (hf : Tube i c A (f - g)) (hg : Tube i c A (g - u - v)) :
    Tube i c A (f - u - v) :=
  fun _ hx => ((hf _ hx).add (hg _ hx)).fitAll fun _ => by
    simp only [Function.comp_apply, Pi.sub_apply]
    abel

lemma Clocked.head_gap (hc : Clocked c) (h : Pay c A (residual f - residual g)) :
    Pay c A (head f - head g) :=
  (hc.gate_pay.shade h).at_all (head_sub f g)

lemma Clocked.head_row (hc : Clocked c) (h : Pay c A (Res.F ∘ (residual f - residual g))) :
    Pay c A (Res.F ∘ (head f - head g)) :=
  (hc.gate_pay.shade h).at_all fun p => congrArg Res.F (head_sub f g p)

end

section
variable [Request] [Design] [Scene] [Dial] [Fleet] [Stage]
  [Wave.Puffer] [Yard] [Decks] [Stands] [Motives]
variable [RM.Primitive] [Boarding]

section
variable [Voyage] {q : Hy Control} {x : Hy (V 4)}

lemma support [UIdx] {q : Control} (h : Marked q)
    {p : ESU} (ht : p.1 ∉ Icc (time (-9)) (time 0)) :
    sm q p = 0 ∧ pu q p = 0 := by
  have h₁ : sm q p = 0 := head_support (f := calm q) (fun p hp => (h.before p hp).1) ht
  have h₂ := head_support (f := seed q) (fun p hp => (h.before p hp).2) ht
  exact ⟨h₁, by rw [pu, Pi.sub_apply, h₁, h₂, sub_self]⟩

lemma Playing.hush (h : Playing q) : Ev (Hush (sm q) ∧ Hush (pu q)) := by
  -- directly from validity
  filter_upwards [Boarding.sew.valid, h.mem] with i hv hq
  have hs (p : ESU) (ht : p.1 ∉ span) :=
    support (p := p) (hv q hq).1 (fun e => ht (Icc_subset_Icc
      (time_mono.monotone (by norm_num)) (time_mono.monotone (by norm_num)) e))
  exact ⟨fun p ht => (hs p ht).1, fun p ht => (hs p ht).2⟩

section
variable [StageOK] [Match] [Sparse]

lemma Playing.tubes (h : Playing q) :
    Tube span rope m (graph (calm q - pump)) ∧ Tube univ rope m (sm q) := by
  refine ⟨fun _ hx => (in_span h hx).paper_calm,
    hush_tube h.hush.left (fun _ hx => ?_)⟩
  have hv := in_span h hx
  have hc := plain_clock (Ev.left hv.fab) hv.here strapRope.le
  exact (hc.gate_pay.shade (Patch.pay _ hv.error_calm)).ordinary

lemma View.pulse (h : View q x) :
    Pay h.rack (m/r2/h.rack.w) (pu q) :=
  h.rack_clock.head_gap h.charge.res

lemma View.bell (h : View q x) :
    Pay h.rack (m/r2) (Res.F ∘ pu q) :=
  h.rack_clock.head_row h.charge.row

end

variable [Sparse]

lemma Playing.drift (h : Playing q) :
    Tube span strap (m + M ^ (0.05:ℝ) * ‖Launch.amp q‖)
      (sm q - head (draft q).quiet) := by
  intro x hx
  have hm : Ev (x ∈ mat (time 7)) := hx.mono fun h => spanMat h
  have hr := (Boarding.sew.price h.mem hm).2.2.2
  have hc := plain_clock (Ev.left (span_cut hx)) (matDish (.of_forall last) hm) le_rfl
  simp only [sm, calm_eq]
  exact (hc.head_gap (Patch.pay _ (hr.fitCash (by price [mSmall])))).ordinary

end

theorem makeParity [Sparse] : Parity where
  split := by
    intro _ q hq
    obtain ⟨g, hg, h⟩ := Boarding.admits.parity hq
    refine ⟨g, hg, hush_tube ?_ (tube_link (Playing.drift hq) h)⟩
    exact (Playing.hush hq).mono fun z => (z.1.sub (flare_hush _)).sub (flare_hush _)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Action.Strip.Fitting.makeParity

end

end Fitting

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip
