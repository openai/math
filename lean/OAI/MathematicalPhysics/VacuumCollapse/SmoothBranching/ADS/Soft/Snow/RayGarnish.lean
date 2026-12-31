module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Snow.RayPlot

/-!
# Sheet kernel estimates

See ADS xray and ysoft.

Estimate the packets after changing launch angle to the current
sheet angle. We use the glaze kernel primitives *along the
trajectories*: integration by parts in time precedes the change
of angles. This permits both a small-cost estimate on a combination
of current and response, and its small-cost comparison to the empty
background.

On the sheets, the covector takes the model form. Hence, at matching
tip angles, we have the right input for the kernel estimates, including
the comparison of errors along ray paths (small derivative costs thanks
to near-static tip angle).

The key L² estimate here is `Bath.cylinder`. On the combination of
current J and corrected response T at scale k, with Hessian band-truncated
after application, we get a gain of k to the power -2/3. Passing this
through an operator of order 1/2 still leaves some power gain and enough
room for a (tiny) positive Sobolev order: `Bath.pods_low`.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Snow

set_option autoImplicit false
noncomputable section

open scoped Extensions.Matrix Ultra.Grow

set_option genSizeOf false
set_option genInjectivity false

open Micro Ultra RM Years Action Matrix Set Filter MeasureTheory
open WGeo Null Packet
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open scoped Real Years.TimePrice Bay

open Null.RayPrice
open scoped Null.RayPrice.RailPrices

open Null.Glaze
open scoped Null.RayPrice.Prices

/-! ## Kinematics of the sheet -/

private lemma pack {x y : S3} {A} (hn : ‖S3.xyz x - S3.xyz y‖ ≤ A) (hz : |S3.z x - S3.z y| ≤ A) :
    dist x y ≤ A := by
  rw [Subtype.dist_eq, dist_eq_norm]
  have hh := (norm_nonneg _).trans hn
  refine (pi_norm_le_iff_of_nonneg hh).mpr fun i => ?_
  have hn := (pi_norm_le_iff_of_nonneg hh).mp hn
  fin_cases i
  · exact hn 0
  · exact hn 1
  · exact hn 2
  · exact hz

lemma sheet_lip (b) (t s : ℝ) (n m : S2) :
    dist (Packet.sheet b t n) (Packet.sheet b s m) ≤ |t-s| + ‖n.1 - m.1‖ := by
  have hl := le_add_of_nonneg_right (a := |t-s|) (norm_nonneg (n.1 - m.1))
  refine max_le hl (pack ?_ ?_)
  · rw [xyz_sheet, xyz_sheet]
    apply le_trans (norm_sub_le_norm_sub_add_norm_sub _ (Real.sin s • n.1) _)
    rw [← sub_smul, ← smul_sub, norm_smul, norm_smul]
    apply add_le_add
    · exact (mul_le_of_le_one_right (norm_nonneg _)
        ((norm_le_rad _).trans (rad_n _).le)).trans (Real.abs_sin_sub_sin_le ..)
    · exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)
  · rw [z_sheet, z_sheet]
    cases b
    · change |-Real.cos t - -Real.cos s| ≤ _
      rw [neg_sub_neg, abs_sub_comm]
      exact (Real.abs_cos_sub_cos_le t s).trans hl
    · exact (Real.abs_cos_sub_cos_le t s).trans hl

def arrow (b : Bool) (n : S2) := vecT (-1) (angle b n).1

lemma arrow_lip (b) (n m : S2) : ‖arrow b n - arrow b m‖ ≤ ‖n.1 - m.1‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  rw [Pi.sub_apply, arrow, arrow]
  cases i using Fin.cases
  · rw [vecT_zero, vecT_zero, sub_self, norm_zero]; exact norm_nonneg _
  · rw [vecT_succ, vecT_succ]
    refine le_trans (norm_le_pi_norm ((angle b n).1 - (angle b m).1) _) ?_
    cases b
    · exact le_of_eq (by change ‖-n.1 - -m.1‖ = _; rw [neg_sub_neg, norm_sub_rev])
    · exact le_rfl

def trip (b) (u : ℝ → S2) (t : ℝ) := Packet.sheet b t (u t)

def spear (bg : RayBG) (b : Bool) (t : ℝ) (n : S2) : Tip :=
  let y := Packet.sheet b t n
  ⟨y, bg.solder y, bg.cov y (angle b n), bg.dir y (angle b n)⟩

lemma spear_on (bg b t n) : On bg.solder (spear bg b t n) :=
  ⟨rfl, .pos, _, rad_n _, rfl, rfl⟩

def track (bg : RayBG) (b : Bool) (u : ℝ → S2) (t : ℝ) := spear bg b t (u t)

structure Hat (bg : RayBG) : Prop where
  cm : Cm ESU 2 bg.solder
  cov (b t n) : (spear bg b t n).π = arrow b n

lemma Hat.embed {bg} (h : Hat bg) (b x) :
    Continuous (fun z : ℝ × S2 => embed x (spear bg b z.1 z.2)) := by
  have ha : LipschitzWith 1 (arrow b) := lipschitzWith_iff_dist_le_mul.mpr fun n m => by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
    exact arrow_lip ..
  simp only [Glaze.embed, h.cov]
  have hp := sheet_cts b
  exact continuous_const.prodMk ((hp.fst.prodMk
    (continuous_subtype_val.comp hp.snd)).prodMk
    ((h.cm.continuous.comp hp).prodMk (ha.continuous.comp continuous_snd)))

def spinRate (u : ℝ → S2) (t : ℝ) := ‖deriv (fun v => (u v).1) t‖

lemma spinRate_const (n t) : spinRate (fun _ => n) t = 0 := by simp [spinRate]

structure Hop (bg : RayBG) (b : Bool) (u : ℝ → S2) (t : ℝ) : Prop where
  diff : DifferentiableAt ℝ (fun v => (u v).1) t
  dx : HasDerivAt (fun v => (trip b u v).2.1)
    (mulQ (packQ (space (track bg b u t).n) 0) (trip b u t).2.1) t

section
variable [Period] [RawKit]

lemma pure (x) : RayBG.clear.metric x = ESU.eta := by
  simp [RayBG.clear, RayBG.metric, solderMetric]

lemma clear_hat : Hat .clear :=
  ⟨cm_const, fun b t n => by
    change rootCov (RayBG.clear.metric _) _ _ = _
    rw [pure, rootCov, Ray.hroot_eta, rad_n, mul_one]; rfl⟩

lemma clear_hop (b n t) : Hop .clear b (fun _ => n) t where
  diff := differentiableAt_const _
  dx := by
    change HasDerivAt _ (mulQ (packQ (space (rootRay (RayBG.clear.metric _) _ _)) 0) _) t
    rw [pure, Ray.space_rootRay_eta, SmoothBranching.dir, rad_n, inv_one, one_smul,
      show Sense.pos.val = 1 from rfl, one_smul]
    cases b
    · change HasDerivAt _ (mulQ _ (-(S3.polar t (-n)).1)) _
      rw [mulQ_neg]
      exact (S3.hasDerivAt_polar t (-n)).neg
    · exact S3.hasDerivAt_polar t n

lemma clear_rate (b n t) : rate (track .clear b (fun _ => n)) t = 0 := by
  simp only [rate, track, clear_hat.cov]
  change deriv (fun _ => ((1 : Mat 4 4), _)) t = _
  rw [deriv_const]

end

namespace Hop
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {bg b u t} (h : Hop bg b u t)
include h

lemma pull {f : ESU → E} {k : ℕ∞ω} (hf : Cm ESU k f) (hk : k ≠ 0) :
    DifferentiableAt ℝ (f ∘ trip b u) t := by
  refine (((Ray.cd_lift_incl (hf (trip b u t))).differentiableAt hk).comp
    (f := fun s => Ray.incl (trip b u s)) _
    (differentiableAt_id.prodMk h.dx.differentiableAt)).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun s => (Ray.lift_incl ..).symm

lemma trip_cts : ContinuousAt (trip b u) t :=
  continuousAt_id.prodMk (tendsto_subtype_rng.mpr h.dx.continuousAt)

lemma pair_diff (p : Hat bg) :
    DifferentiableAt ℝ (fun v => ((track bg b u v).e, (track bg b u v).π)) t := by
  refine (h.pull p.cm (by decide)).prodMk ?_
  simp only [track, p.cov, arrow]
  apply differentiableAt_pi.mpr
  intro i
  cases i using Fin.cases
  · simp only [vecT_zero]; exact differentiableAt_const _
  · simp only [vecT_succ]
    cases b
    · exact differentiableAt_pi.mp h.diff.neg _
    · exact differentiableAt_pi.mp h.diff _

lemma advances (p : Hat bg) : Advances (track bg b u) t :=
  ⟨hasDerivAt_id _, h.dx, h.pair_diff p⟩

lemma speed {f : ℝ → E} {A B : ℝ} (hf : DifferentiableAt ℝ f t)
    (hl : ∀ v, ‖f v - f t‖ ≤ A * |v-t| + B * ‖(u v).1 - (u t).1‖) :
    ‖deriv f t‖ ≤ A + B * spinRate u t := by
  apply le_of_tendsto_of_tendsto (hasDerivAt_iff_tendsto_slope_zero.mp hf.hasDerivAt).norm
    (tendsto_const_nhds.add (tendsto_const_nhds.mul
      (hasDerivAt_iff_tendsto_slope_zero.mp h.diff.hasDerivAt).norm))
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [norm_smul, norm_smul, norm_inv, Real.norm_eq_abs]
  have hl := hl (t+r)
  rw [add_sub_cancel_left] at hl
  have hr : 0 < |r| := abs_pos.mpr hr
  field_simp
  rwa [mul_comm |r| A]

lemma rate_bound (p : Hat bg) {C} (hc : 0 ≤ C)
    (hs : ∀ x y, dist (bg.solder x) (bg.solder y) ≤ C * dist x y) :
    ‖rate (track bg b u) t‖ ≤ C + (C+1) * spinRate u t := by
  refine h.speed (h.pair_diff p) fun v => ?_
  simp only [track, p.cov]
  rw [← dist_eq_norm]
  refine max_le ?_ ?_
  · refine (hs ..).trans ((mul_le_mul_of_nonneg_left (sheet_lip ..) hc).trans ?_)
    rw [mul_add]
    gcongr
    exact le_add_of_nonneg_right zero_le_one
  · rw [dist_eq_norm]
    exact (arrow_lip ..).trans (le_add_of_nonneg_of_le (by positivity)
      (le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_left hc)))

end Hop

variable [Request] [Design]
section
variable [Moment] [Horizon]

def coat (l : Label) (t n) := (ticket l).signed (Packet.sheet l.north t n)

def stripe (l : Label) (u : ℝ → S2) (t : ℝ) := coat l t (u t)

lemma coat_bound {C l} (p : Site C (ticket l)) (t n) : |coat l t n| ≤ 1 :=
  signed_le p _

namespace Hop
variable {C : ℝ} {l : Label} {bg u t} (h : Hop bg l.north u t)
  (p : Site C (ticket l))
include h p

lemma line : DifferentiableAt ℝ (stripe l u) t :=
  (h.pull p.smooth (by decide)).mul (h.pull p.sign.smooth (by decide))

variable (hn : 1 ≤ C) (hr : l.tile.R = 1)
include hn hr

omit h in
lemma coat_lip (t n m) :
    |coat l t n - coat l t m| ≤ C * ‖n.1 - m.1‖ := by
  let y := Packet.sheet l.north t n
  let z := Packet.sheet l.north t m
  have he : smoothSign (ticket l).k y = smoothSign (ticket l).k z := by
    have e : ESU.z y = ESU.z z := (z_sheet ..).trans (z_sheet ..).symm
    simpa [e, sub_eq_zero] using p.sign.lip y z
  have hd : cdist y z ≤ ‖n.1 - m.1‖ := by
    refine le_trans (max_le_max (arc_le ..) le_rfl) ?_
    have h := sheet_lip l.north t t n m
    rw [sub_self, abs_zero, zero_add] at h
    exact h
  change |(ticket l).weight y * smoothSign (ticket l).k y -
    (ticket l).weight z * smoothSign (ticket l).k z| ≤ _
  rw [he, ← sub_mul, abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) (p.sign.le _)).trans
    ((p.lip y z).trans ?_)
  rw [show (ticket l).tile.R = 1 from hr, div_one]
  exact mul_le_mul_of_nonneg_left hd (zero_le_one.trans hn)

lemma drift_bound [RawKit] :
    |deriv (stripe l u) t - deriv (stripe l (fun _ => u t)) t| ≤ C * spinRate u t := by
  have dv := h.line p
  have dw := (clear_hop l.north (u t) t).line p
  rw [← deriv_sub dv dw, ← zero_add (C * _)]
  refine h.speed (dv.sub dw) fun v => ?_
  simp only [zero_mul, zero_add, stripe, Pi.sub_apply, sub_self, sub_zero]
  exact coat_lip p hn hr ..

omit hn hr h p [Request] [Design] [Moment] [Horizon] in
private lemma zrate (b u t) :
    DifferentiableAt ℝ (ESU.z ∘ trip b u) t ∧
    |deriv (ESU.z ∘ trip b u) t| ≤ 1 ∧
    |ESU.z (trip b u t)| = |Real.cos t| := by
  have e v : ESU.z (trip b u v) = zCos b v := z_sheet ..
  rw [show ESU.z ∘ trip b u = zCos b from funext e, e]
  cases b
  · rw [show zCos false = -Real.cos from rfl]
    exact ⟨(Real.hasDerivAt_cos t).neg.differentiableAt,
      by rw [(Real.hasDerivAt_cos t).neg.deriv, neg_neg]; exact Real.abs_sin_le_one _,
      abs_neg _⟩
  · rw [show zCos true = Real.cos from rfl]
    exact ⟨(Real.hasDerivAt_cos t).differentiableAt,
      by rw [(Real.hasDerivAt_cos t).deriv, abs_neg]; exact Real.abs_sin_le_one _, rfl⟩

lemma stripe_bound :
    |deriv (stripe l u) t| ≤
      C + C * spinRate u t + 2 * C / nib l.k t := by
  let w := (ticket l).weight ∘ trip l.north u
  let f := smoothSign l.k ∘ trip l.north u
  have hn' := zero_le_one.trans hn
  have hw : DifferentiableAt ℝ w t := h.pull p.smooth (by decide)
  have hw' : |deriv w t| ≤ C + C * spinRate u t := by
    refine h.speed hw fun v => (p.lip _ _).trans ?_
    rw [show (ticket l).tile.R = 1 from hr, div_one, ← mul_add]
    exact mul_le_mul_of_nonneg_left ((max_le_max (arc_le ..) le_rfl).trans
      (sheet_lip ..)) hn'

  obtain ⟨hz, hs, he⟩ := zrate l.north u t
  obtain ⟨hf, hh, ho⟩ := p.sign.deriv_bound hz
  have hp : 0 < hWall l.k := p.sign.wall.1
  have hnib : 0 < nib l.k t := add_pos_of_pos_of_nonneg hp (abs_nonneg _)
  have hf' : |deriv f t| ≤ 2 * C / nib l.k t := by
    rcases lt_or_ge (hWall l.k) |Real.cos t| with hlt|hle
    · rw [show deriv f t = 0 from ho (he.symm ▸ hlt), abs_zero]
      positivity
    refine hh.trans (le_trans (b := C / hWall l.k)
      (mul_le_of_le_one_right (by change 0 ≤ C / hWall l.k; positivity) hs)
      ((div_le_div_iff₀ hp hnib).mpr ?_))
    rw [mul_comm 2, mul_assoc, two_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hle) hn'
  change DifferentiableAt ℝ f t at hf
  change |deriv (w * f) t| ≤ _
  rw [deriv_mul hw hf]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ w t from (p.range _).1)]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (p.sign.le _)).trans hw')
    ((mul_le_of_le_one_left (abs_nonneg _) (p.range _).2).trans hf')

end Hop
end

section
variable [Scene]

lemma Calm.spin [Ray.FlowTheory] {g : Hy Ray.Metric} (h : Calm g)
    {s t : Hy ℝ} (ht : Ev (|t-s| ≤ 200)) (n : Hy S2) :
    Ev (DifferentiableAt ℝ (fun v => ((stream g s).u v n).1) t) ∧
    spinRate (fun v => (stream g s).u v n) t ≲[puff] √M := by
  have hn : JetAt puff 1 1 (fun _ => n.1) t :=
    .const (by price [show Ev (‖n.1‖ ≤ 1) from .of_forall ((norm_le_rad _).trans (rad_n _).le)])
  have hj : JetAt puff 1 1 (fun v => v - t) t := by
    simp only [sub_eq_neg_add]
    exact JetAt.comp_add_left (-t) (f := fun v => v) (.id (by price []))
  let f : Hy (ℝ → V 3) := fun v => ((stream g s).u v n).1
  have hu : JetAt puff 1 (√M) (fun v => f v - tor n.1) t :=
    h.through (fun _ => cd_tor) (τ := fun v => v) (n := fun _ => n) hj hn ht
  constructor
  · filter_upwards [hu.cd] with _ hd
    have he := (hd.differentiableAt (by decide)).add_const (tor n.1)
    simp only [sub_add_cancel] at he
    exact he

  · have hp := (JetAt.fderiv (k := 0) hu).val
    have hd : Ev (deriv f t = fderiv ℝ (fun v => f v - tor n.1) t 1) := by
      filter_upwards with i
      exact (deriv_sub_const (f := f) (x := t) (tor n.1)).symm
    change ‖deriv f t‖ ≲[puff] √M
    vprice [hp, hd]

variable [Stage] [Kit] [Yard]

structure Weather : Prop extends Calm Yard.dome where
  both : Ev (bothMetric = Yard.dome)
  incidence : Ev (Incidence Yard.dome)
  cm : Ev (Cm ESU 2 RayBG.actual.solder)
  lip : Ev (∀ x y, dist (RayBG.actual.solder x) (RayBG.actual.solder y) ≤ kitSize * dist x y)

lemma weather [YardOK] [Leak.Rays.RayShape] [Geo.Match]
    [StageDuo] [Sparse] [DoubleTheory] [Ray.ShortTheory] : Weather :=
  ⟨calm_dome, both_eq, calm_dome.incidence, StageDuo.cm,
    StageDuo.lip.mono fun h => h [] (by decide)⟩

lemma Weather.hat (h : Weather) : Ev (Hat .actual) := by
  filter_upwards [h.cm, h.incidence, h.both] with _ hc hi he
  refine ⟨hc, fun b t n => ?_⟩
  change rootCov (bothMetric _) _ _ = _
  rw [he]
  exact hi.cov ..

omit [Stage] [Kit] [Yard] in
lemma kit [Sparse] : Ev (0 < kitSize) ∧ kitSize ≲[puff] √M := by
  unfold kitSize
  price []

structure Sail (b : Hy Bool) (u : Hy (ℝ → S2)) (t : Hy ℝ) : Prop where
  hop : Ev (Hop .actual b u t)
  spin : spinRate u t ≲[puff] √M
  rate : ‖rate (track .actual b u) t‖ ≲[puff] √M

lemma Weather.sail [Sparse] [Ray.FlowTheory] [Ray.GaugeTheory] (h : Weather)
    {s t : Hy ℝ} (hs : Ev (Bell s)) (ht : Ev (|t-s| ≤ 200)) (b : Hy Bool) (n : Hy S2) :
    Sail b (fun v => (stream Yard.dome s).u v n) t := by
  let u : Hy (ℝ → S2) := fun v => (stream Yard.dome s).u v n
  obtain ⟨hd, hr⟩ := h.spin ht n
  have hp : Ev (Hop .actual b u t) := by
    filter_upwards [hd, h.incidence, h.both, hs] with _ hd hi he hs
    have hx := (hi.follows hs b n).dx hi.good t
    rw [Rail.vel _ hi.good] at hx
    refine ⟨hd, ?_⟩
    change HasDerivAt _ (mulQ (packQ (space (rootRay (bothMetric _) _ _)) _) _) t
    rw [he]
    exact hx
  refine ⟨hp, hr, ?_⟩

  have hl := ((hp.and h.hat).and (kit.1.and h.lip)).mono fun e =>
    e.1.1.rate_bound e.1.2 e.2.1.le e.2.2
  vprice [hl, hr, kit]

end

/-! ## Kernel primitives -/

inductive Color
  | piece (i : Side)
  | combo

def Color.gain (c : Color) (k : ℝ) : ℝ :=
  match c with
  | .piece _ => 1
  | .combo => k ^ (-2/3 : ℝ)

abbrev Goo := ESU → Tip → RayPrice.Fiber

def paste (g : Goo) : Color → Goo
  | .piece _ => 0
  | .combo => g

section
open scoped DecArith
variable [Moment] [Horizon]

def rind (g : Goo) (bg : RayBG) (l : Label) (x : ESU) (t n) :=
  coat l t n • g x (spear bg l.north t n)

omit [Horizon] in
lemma active_src {bg C l t n} (hs : Site C (ticket l))
    (ha : active (ticket l) (Packet.sheet l.north t n)) :
    source l.tile (spear bg l.north t n) := by
  apply hs.chart
  change cdist (Packet.sheet l.north t n) (ticket l).center ≤ _
  unfold RayPrice.active at ha
  darith [ha, hs.hi]

lemma rind_cts [LocalGeoAPI] {bg C l} (hs : Site C (ticket l))
    (hc : Continuous (ticket l).signed) (hat : Hat bg) (g : Goo) (x : ESU)
    (nice : ∀ w, On bg.solder w → source l.tile w → Nice g x w) :
    Continuous (Function.uncurry (rind g bg l x)) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases ha : active (ticket l) (Packet.sheet l.north z.1 z.2)
  · obtain ⟨f, hf, e⟩ := nice _ (spear_on bg l.north z.1 z.2) (active_src hs ha)
    unfold Function.uncurry rind
    simp only [e]
    exact (hc.comp (sheet_cts _)).continuousAt.smul
      (hf.continuousAt.comp (f := fun v : ℝ × S2 => embed x (spear bg l.north v.1 v.2))
        (hat.embed _ x).continuousAt)
  · apply continuousAt_const (y := 0) |>.congr
    filter_upwards [(sheet_cts l.north).continuousAt.eventually (signed_zero_near hs ha)]
      with u hu
    change coat l u.1 u.2 = 0 at hu
    rw [Function.uncurry, rind, hu, zero_smul]

def readAt (x : ESU) : RawField →ₗ[ℂ] RayPrice.Fiber :=
  (LinearMap.proj x).comp toFn

def adjust (bg : RayBG) (k : ℝ) : RawField →ₗ[ℂ] RawField :=
  (vent k).run.comp bg.hessian.run

variable [RawKit] [TieSym]

def pigment (bg : RayBG) (l : Label) : Color → Goo
  | .piece .J => currentK l.k
  | .piece .T => tieK l.tile l.k
  | .combo => comboK bg.hessian l.tile l.k

def colorize (bg : RayBG) (a : Cloud) (l : Label) : Color → RawField
  | .piece i => seedling bg a l i
  | .combo => seedling bg a l .J + adjust bg l.k (seedling bg a l .T)

def fruit (bg : RayBG) (l : Label) (c : Color) := rind (pigment bg l c) bg l

lemma fruit_piece (bg l i x) :
    fruit bg l (.piece i) x = fun t n => readAt x (flake bg l i t n) := by
  funext t n
  simp only [fruit, rind, flake, ← Complex.coe_smul, map_smul]
  cases i <;> rfl

lemma fruit_combo (bg l x) :
    fruit bg l .combo x = fun t n => readAt x (flake bg l .J t n) +
      ((readAt x).comp (adjust bg l.k)) (flake bg l .T t n) := by
  funext t n
  rw [LinearMap.comp_apply, ← map_add]
  simp only [fruit, rind, flake, ← Complex.coe_smul, map_smul, ← smul_add]
  rfl

lemma Sight.fruit_cts [CutAPI] {bg l} (h : Sight bg l) (x) (c : Color) :
    Continuous (Function.uncurry (fruit bg l c x)) := by
  cases c with
  | piece i =>
    rw [fruit_piece]
    exact (h.palette i).map _
  | combo =>
    rw [fruit_combo]
    exact ((h.palette .J).map _).add ((h.palette .T).map _)

lemma Sight.color [CutAPI] {bg l} (h : Sight bg l) {s} {a : Cloud} (ha : a.Clean s)
    (x) (c : Color) :
    readAt x (colorize bg a l c) = a.avg (fruit bg l c x) := by
  cases c with
  | piece i =>
    rw [fruit_piece]
    exact h.map ha i _
  | combo =>
    rw [fruit_combo, colorize, map_add, ← LinearMap.comp_apply, h.map ha, h.map ha]
    exact (ha.add ((h.palette .J).map _) ((h.palette .T).map _)).symm

end

section
variable [Scene] {E : Type} [NormedAddCommGroup E]

/-- Paired estimate in actual and empty geometry. -/
structure Duet (x y : Hy E) (A : Hy ℝ) : Prop where
  left : ‖x‖ ≲[puff] A
  diff : ‖x-y‖ ≲[puff] A * √M

namespace Duet
variable {x y x' y' : Hy E} {A B : Hy ℝ} (h : Duet x y A)
include h

lemma right : ‖y‖ ≲[puff] A := by
  conv_lhs => intro; rw [← sub_sub_cancel x y]
  vprice [h.left, h.diff]

lemma weaken (le : A ≲[puff] B) : Duet x y B := ⟨h.left.trans le, h.diff.trans (by ugrow [le])⟩

lemma congr (hx : Ev ((x:E) = x')) (hy : Ev ((y:E) = y')) : Duet x' y' A :=
  ⟨by vgrow [hx, h.left], by vgrow [((hx.and hy).mono fun e => congrArg₂ (· - ·) e.1 e.2), h.diff]⟩

omit h in
lemma zero : Duet (E := E) 0 0 A := ⟨by vgrow [], by vgrow []⟩

lemma sub (g : Duet x' y' A) : Duet (x-x') (y-y') A := by
  refine ⟨by vgrow [h.left, g.left], ?_⟩
  conv_lhs => intro; rw [sub_sub_sub_comm]
  vgrow [h.diff, g.diff]

lemma add (g : Duet x' y' A) : Duet (x+x') (y+y') A := by
  refine ⟨by vgrow [h.left, g.left], ?_⟩
  conv_lhs => intro; rw [add_sub_add_comm]
  vgrow [h.diff, g.diff]

lemma scale [NormedSpace ℝ E] {c d : Hy ℝ} (r : Duet c d B) :
    Duet (c • x) (d • y) (B*A) := by
  refine ⟨by vgrow [h.left, r.left], ?_⟩
  conv_lhs => intro; rw [← sub_add_sub_cancel _ (c • y), ← smul_sub, ← sub_smul]
  vgrow [h.diff, h.right, r.diff, r.left]

end Duet
end

section
variable [Scene] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Trial (t : Hy ℝ) (x y : Hy E) (g j : Hy (ℝ → E)) (A : Hy ℝ) : Prop where
  diff : Ev (DifferentiableAt ℝ g t ∧ DifferentiableAt ℝ j t)
  low : Duet (g t) (j t) A
  err : Duet (x - deriv g t) (y - deriv j t) A

namespace Trial
variable {t A B : Hy ℝ} {x y : Hy E} {g j : Hy (ℝ → E)}
  (h : Trial t x y g j A)

lemma simple (t : Hy ℝ) (hz : Duet x y A) :
    Trial t x y (fun _ => 0) (fun _ => 0) A :=
  ⟨.of_forall ⟨differentiableAt_const _, differentiableAt_const _⟩, Duet.zero, by simpa⟩

lemma dark (h : Ev ((x:E) = 0 ∧ g =ᶠ[𝓝 t] 0)) (p : Ev ((y:E) = 0 ∧ j =ᶠ[𝓝 t] 0)) :
    Trial t x y g j A where
  diff := (h.and p).mono fun z =>
    ⟨z.1.2.differentiableAt_iff.mpr (differentiableAt_const _),
      z.2.2.differentiableAt_iff.mpr (differentiableAt_const _)⟩
  low := Duet.zero.congr (h.mono fun z => z.2.self_of_nhds.symm)
    (p.mono fun z => z.2.self_of_nhds.symm)
  err := Duet.zero.congr
    (h.mono fun z => by rw [z.1, z.2.deriv_eq]; simp)
    (p.mono fun z => by rw [z.1, z.2.deriv_eq]; simp)

include h

lemma weaken (le : A ≲[puff] B) : Trial t x y g j B :=
  ⟨h.diff, h.low.weaken le, h.err.weaken le⟩

lemma scale {c d : Hy (ℝ → ℝ)}
    (hd : Ev (DifferentiableAt ℝ c t ∧ DifferentiableAt ℝ d t))
    (hs : Duet (c t) (d t) B) (hv : Duet (deriv c t) (deriv d t) B) :
    Trial t (c t • x) (d t • y) (fun v => c v • g v) (fun v => d v • j v) (B*A) where
  diff := (hd.and h.diff).mono fun z => ⟨z.1.1.smul z.2.1, z.1.2.smul z.2.2⟩
  low := h.low.scale hs
  err := by
    have e {c : ℝ → ℝ} {g : ℝ → E} {t} (hc : DifferentiableAt ℝ c t)
        (hg : DifferentiableAt ℝ g t) (a : E) :
        c t • (a - deriv g t) - deriv c t • g t = c t • a - deriv (c • g) t := by
      rw [(hc.hasDerivAt.smul hg.hasDerivAt).deriv, smul_sub]; abel
    exact ((h.err.scale hs).sub (h.low.scale hv)).congr
      ((hd.and h.diff).mono fun z => e z.1.1 z.2.1 _)
      ((hd.and h.diff).mono fun z => e z.1.2 z.2.2 _)

end Trial
end

section
variable [Scene] [Stage] [Kit] [RawKit] [TieSym] [Span]

structure Tag (l : Hy Label) : Prop extends Stand (ticket l) where
  radius : Ev (l.tile.R = 1)
  low : Ev (l.k ≤ lowRadius)
  left : Ev (Sight .actual l)
  right : Ev (Sight .clear l)

lemma tag [Sparse] [Mosaic] [Pace] [GoodSpan] [CutAPI] [MosaicOK] [OpticsAPI] [SiteAPI]
    {l : Hy Label} (hl : Ev (l ∈ labels)) : Tag l :=
  ⟨stand (hl.mono fun p => ticket_mem p), radius_label hl,
    hl.mono fun p => (Finset.mem_filter.mp (labels_mem.mp p).1).2,
    (galleries.and hl).mono fun p => p.1.1.sight _ p.2,
    (galleries.and hl).mono fun p => p.1.2.sight _ p.2⟩

namespace Tag
variable {l : Hy Label} (h : Tag l)
include h

lemma k : Ev (1 ≤ l.k) := h.one
lemma wall : Ev (0 < hWall l.k) := h.hwall.1.left

lemma cone (x : Hy ESU) (w : Hy Tip) :
    let d : Hy ℝ := distK l.k x w
    Ev (0 < d) ∧ 1 ≲ l.k * d ∧
      d^3 * (1 + l.k ^ (2/3 : ℝ) * d) * hood 1 l.tile l.k x w ≲ 1 := by
  dsimp only
  unfold hood
  dsimp only
  price [h.k, h.radius]

variable {b : Hy Bool} {u : Hy (ℝ → S2)} {t : Hy ℝ}

lemma stripe_trial (p : Sail l.north u t)
    {x y : Hy RayPrice.Fiber} {g j : Hy (ℝ → RayPrice.Fiber)} {A : Hy ℝ}
    (a : Trial t x y g j A) :
    Trial t (stripe l u t • x) (stripe l (fun _ => u t) t • y)
      (fun v => stripe l u v • g v) (fun v => stripe l (fun _ => u t) v • j v)
      (ink l.k t * A) := by
  obtain ⟨C, hc, hs⟩ := h.site
  have hn : Ev (0 < nib l.k t) := h.wall.mono fun hw => add_pos_of_pos_of_nonneg hw (abs_nonneg _)
  have hi : Ev (1 ≤ ink l.k t) := hn.mono fun hp =>
    le_add_of_nonneg_right (inv_nonneg.mpr hp.le)
  refine a.scale ((p.hop.and hs).mono fun z =>
    ⟨z.1.line z.2, (clear_hop _ _ _).line z.2⟩) ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · unfold stripe
    price [hi, hs.mono fun s => coat_bound s t (u t)]
  · simp only [stripe, sub_self, norm_zero]
    ugrow []
  · unfold ink
    price [hn, p.spin, ((p.hop.and hs).and h.radius).mono
      fun z => z.1.1.stripe_bound z.1.2 hc z.2]
  · price [hi, p.spin, ((p.hop.and hs).and h.radius).mono
      fun z => z.1.1.drift_bound z.1.2 hc z.2]

end Tag

structure Sugar (l : Hy Label) (C : Hy ℝ) (g : Hy Goo) : Prop extends Tag l where
  hat : Ev (Hat .actual)
  cost : C ≲[puff] 1
  real : Ev (Single 1 C l.tile l.k RayBG.actual.solder opK g)
  pure : Ev (Single 1 C l.tile l.k RayBG.clear.solder opEmpty g)
  delta : Ev (SingleDiff 1 C l.tile l.k g)

lemma Tag.sugar [GlazeAPI] {l : Hy Label} (h : Tag l) (hat : Ev (Hat .actual)) :
    ∃ C g, Sugar l C g := by
  obtain ⟨C, _, hc, hl⟩ := GlazeAPI.uniform 1
  obtain ⟨_, _, hs⟩ := h.site
  obtain ⟨g, hg⟩ := ev_exists.mp (((h.dyad.and hs).and hl).mono fun z =>
    (z.2 _ _ z.1.1 z.1.2.toShape).1)
  exact ⟨C, g, h, hat, hc, hg.left, hg.right.left, hg.right.right⟩

namespace Sugar
variable {l : Hy Label} {C : Hy ℝ} {g : Hy Goo} (h : Sugar l C g)
include h

lemma cts [LocalGeoAPI] (x : Hy ESU) (c : Color) :
    Ev (Continuous (Function.uncurry (rind (paste g c) .actual l x)) ∧
        Continuous (Function.uncurry (rind (paste g c) .clear l x))) := by
  cases c with
  | piece =>
    filter_upwards with i
    unfold Function.uncurry rind
    simp only [paste, Pi.zero_apply, smul_zero]
    exact ⟨continuous_const, continuous_const⟩
  | combo =>
    obtain ⟨_, _, hs⟩ := h.site
    filter_upwards [hs, h.hat, h.eye, h.real, h.pure] with i s a eye l r
    exact ⟨rind_cts s eye.signed_cont a _ _ (fun _ => l.nice _),
      rind_cts s eye.signed_cont clear_hat _ _ (fun _ => r.nice _)⟩

variable [Sparse] {u : Hy (ℝ → S2)} {t : Hy ℝ}
  (p : Sail l.north u t) (x : Hy ESU)
include p

lemma bare (ha : Ev (RayPrice.active (ticket l) (Packet.sheet l.north t (u t)))) (c : Color) :
    let v : Hy (ℝ → Tip) := track .actual l.north u
    let w : Hy (ℝ → Tip) := track .clear l.north (fun _ => u t)
    Trial t (pigment .actual l c x (v t)) (pigment .clear l c x (w t))
      (fun s => paste g c x (v s)) (fun s => paste g c x (w s))
      (c.gain l.k / distK l.k x (v t)^3) := by
  intro v w
  have hc : Ev (CommonTip (v t) (w t)) := h.hat.mono fun e =>
    ⟨spear_on .., spear_on .., rfl, (e.cov ..).trans (clear_hat.cov ..).symm⟩
  obtain ⟨_, _, hs⟩ := h.site
  have hsrc : Ev (source l.tile (v t)) := (hs.and ha).mono fun e => active_src e.1 e.2
  have hv := ((h.real.and hc).and hsrc).mono fun z => z.1.1.bound x z.1.2.1 z.2
  have hd := ((h.delta.and hc).and hsrc).mono fun z => z.1.1.bound x z.1.2 z.2

  let A : Hy ℝ := C * hood 1 l.tile l.k x (v t)
  have cone := h.cone x (v t)
  dsimp only at cone
  cases c with
  | piece i =>
    refine Trial.simple t (Duet.weaken (A := A) ?_ (by
      simp only [A, Color.gain]
      price [h.cost, cone, h.k]))
    cases i <;> simp only [A, pigment]
    · exact ⟨by vgrow [hv.left], by vgrow [hd.left, kit]⟩
    · exact ⟨by vgrow [hv.right.left], by vgrow [hd.right.left, kit]⟩
  | combo =>
    have av : Ev (Advances v t) := (p.hop.and h.hat).mono fun e => e.1.advances e.2
    have aw : Ev (Advances w t) := .of_forall ((clear_hop ..).advances clear_hat)
    have sv := (((h.real.and av).and hc).and hsrc).mono fun z =>
      z.1.1.1.along x z.1.1.2 z.1.2.1 z.2
    have sw := (((h.pure.and aw).and hc).and hsrc).mono fun z =>
      z.1.1.1.along x z.1.1.2 z.1.2.2.1 z.2
    have sd := (((h.delta.and (av.and aw)).and hc).and hsrc).mono fun z =>
      z.1.1.1.along x z.1.1.2.1 z.1.1.2.2 z.1.2 z.2
    refine Trial.weaken (A := A * distK l.k x (v t)) ?_ (by
      simp only [A, Color.gain]
      price [h.cost, cone, h.k])

    have rv : ‖rate v t‖ ≲[puff] √M := p.rate
    have rw : Ev (rate w t = 0) := .of_forall (clear_rate ..)
    simp only [A, paste, pigment, RayBG.actual, RayBG.clear]
    refine ⟨sv.left.and sw.left, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · vprice [hv.right.right.right, cone]
    · vprice [hd.right.right.right, cone, kit]
    · vprice [sv.right, rv, h.radius]
    · vprice [sd, rv, rw, h.radius, kit]

variable [LocalGeoAPI]

omit p [Sparse] in
lemma shade (c : Color) {bg : Hy RayBG} (hop : Ev (Hop bg l.north u t))
    (ha : Ev (¬ RayPrice.active (ticket l) (Packet.sheet l.north t (u t)))) :
    Ev (fruit bg l c x t (u t) = 0 ∧
      (fun v => rind (paste g c) bg l x v (u v)) =ᶠ[𝓝 t] 0) := by
  obtain ⟨_, _, hs⟩ := h.site
  filter_upwards [hs, hop, ha] with i s p ha
  have hd : ∀ᶠ v in 𝓝 t, coat l v (u v) = 0 :=
    p.trip_cts.eventually (signed_zero_near s ha)
  refine ⟨?_, ?_⟩
  · rw [fruit, rind, hd.self_of_nhds, zero_smul]
  filter_upwards [hd] with v e
  rw [rind, e, zero_smul]
  rfl

lemma trial (c : Color) :
    Trial t (fruit .actual l c x t (u t)) (fruit .clear l c x t (u t))
      (fun v => rind (paste g c) .actual l x v (u v))
      (fun v => rind (paste g c) .clear l x v (u t))
      (ink l.k t * (c.gain l.k / distK l.k x (track .actual l.north u t)^3)) := by
  by_cases ha : Ev (RayPrice.active (ticket l) (Packet.sheet l.north t (u t)))
  · exact h.stripe_trial p (h.bare p x ha c)
  · exact Trial.dark (h.shade x c p.hop (ev_not.mpr ha))
      (h.shade x c (show Ev (Hop .clear l.north (fun _ => u t) t)
        from .of_forall (clear_hop ..)) (ev_not.mpr ha))

end Sugar

/-! ## The cylinder estimates -/

/-- A sheet experiment. The launch time `s` is a focus date.
`a` and `b` will be the wet and dry clouds. -/
structure Bath (s : Hy ℝ) (a b : Hy Cloud) : Prop where
  bell : Ev (Bell s)
  fresh : Ev (a.Clean s)
  clear : Ev (b.Clean s)
  hat : Ev (Hat .actual)
  sail (q : Hy Bool) (t : Hy ℝ) (ht : Ev (|t-s| ≤ 200)) (n : Hy S2) :
    Sail q (fun v => a.u v n) t
  turn : Ev (∀ t, |t-s| ≤ 200 → Turn (a.u t) ∧ Wide (a.u t))
  fee (t : Hy ℝ) (ht : Ev (|t-s| ≤ 200)) (n : Hy S2) :
    fee (a.u t) n - 1 ≲[puff] √M
  still : Ev (∀ v n, b.u v n = n)
  cost (t : Hy ℝ) (ht : Ev (|t-s| ≤ 200)) (n : Hy S2) :
    Duet (a.wt t n) (b.wt t (a.u t n)) 1 ∧ Duet (a.wt' t n) (b.wt' t (a.u t n)) 1

omit [RawKit] [TieSym] [Span] in
lemma Weather.bath [Yard] [Sparse] [Ray.FlowTheory] [Ray.GaugeTheory] (h : Weather)
    {s : Hy ℝ} {γ : Hy (ℝ → Dens)} (hs : Ev (Bell s)) (p : Window γ s) :
    Bath s (wet s γ) (dry γ) where
  bell := hs
  fresh := p.fresh h.toCalm
  clear := p.clear
  hat := h.hat
  sail q _ ht := h.sail hs ht q
  turn := ev_forall.mpr fun _ => ev_imp.mpr fun ht => h.turn ht
  fee _ ht := h.fee_cost ht
  still := .of_forall (fun _ _ => rfl)
  cost t ht n := by
    have e := p.wet_bounds h.toCalm ht n
    have d := p.delta h.toCalm ht n
    exact ⟨⟨by price [e], by price [d]⟩, ⟨by price [e], by price [d]⟩⟩

namespace Bath
omit [RawKit] [TieSym] [Span]

variable {s : Hy ℝ} {a b : Hy Cloud} (h : Bath s a b)
  {t : Hy ℝ} (ht : Ev (|t-s| ≤ 200))
include h ht

lemma through (n : Hy S2) {A : Hy ℝ} {F G J L : Hy (ℝ → S2 → RayPrice.Fiber)}
    (p : Trial t (F t (a.u t n)) (J t (a.u t n))
      (fun v => G v (a.u v n)) (fun v => L v (a.u t n)) A) :
    Ev (DifferentiableAt ℝ (fun v => a.recv G v n) t) ∧
    Ev (DifferentiableAt ℝ (fun v => b.recv L v (a.u t n)) t) ∧
    Duet (a.runoff F G t n) (b.runoff J L t (a.u t n)) A := by
  let m : Hy S2 := a.u t n
  have da := h.fresh.mono fun e => e.hasDeriv t n
  have db := h.clear.mono fun e => e.hasDeriv t m
  obtain ⟨hw, hw'⟩ := h.cost _ ht n
  have u := p.scale ((da.and db).mono fun e => ⟨e.1.differentiableAt, e.2.differentiableAt⟩)
    hw (hw'.congr (da.mono fun d => d.deriv.symm) (db.mono fun d => d.deriv.symm))
  refine ⟨u.diff.left, ?_, (u.err.weaken (by ugrow [])).congr (.of_forall rfl) ?_⟩
  · filter_upwards [u.diff.right, h.still] with i hd he
    simp only [Cloud.recv, he]
    exact hd
  · filter_upwards [h.still] with i he
    simp only [Cloud.runoff, Cloud.recv, he]
    rfl

lemma to_angle (m : Hy S2) : ∃ n : Hy S2, Ev (a.u t n = m) := by
  suffices Ev (∃ n, a.u t n = m) from ev_exists.mp this
  filter_upwards [h.turn, ht] with _ hu ht
  obtain ⟨v, e⟩ := (hu t ht).1.bij.2 m.1
  have hv : v ≠ 0 := by rintro rfl; rw [spin_zero] at e; exact ne_n m e.symm
  exact ⟨sph.toSph v, by rw [← tos_spin (f := a.u t) hv, e, tos_n]⟩

end Bath

omit [Stage] [Kit] [RawKit] [TieSym] [Span] in
lemma Duet.exchange {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : Hy E} {A r f δ : Hy ℝ}
    (h : Duet x y A) (hf : f - 1 ≲[puff] √M)
    (hr : r-1 ≲[puff] δ) (hd : √M ≲[puff] δ) :
    ‖x - (r*f) • y‖ ≲[puff] A * δ := by
  have e : 1 - r*f ≲[puff] δ := by
    have e (r f : ℝ) : 1 - r*f = -(f-1) - (r-1)*f := by ring
    conv_lhs => intro; rw [e]
    price [hf, hr, hd]
  have he (x y : E) (p : ℝ) : x - p • y = x - y + (1-p) • y := by
    rw [sub_smul, one_smul, sub_add_sub_cancel]
  conv_lhs => intro; rw [he]
  vgrow [h.diff, h.right, e, hd]

variable [CutAPI] [LocalGeoAPI] [Sparse] [GlazeAPI]

lemma Bath.cylinder {s : Hy ℝ} {a b : Hy Cloud} (h : Bath s a b) {l : Hy Label} (p : Tag l)
    (c : Color) {r δ : Hy ℝ}
    (hr : r-1 ≲[puff] δ) (hd : √M ≲[puff] δ) :
    (∫ x, ‖readAt x (colorize .actual a l c - r • colorize .clear b l c)‖^2 ∂cylVol)
      ≲[puff] (c.gain l.k * δ)^2 := by
  obtain ⟨C, g, q⟩ := p.sugar h.hat
  apply (drum h.bell (p.k.and p.low)).weigh l.north (c := b) h.fresh h.turn r
  intro x
  let F : Hy (ℝ → S2 → RayPrice.Fiber) := fruit .actual l c x
  let J : Hy (ℝ → S2 → RayPrice.Fiber) := fruit .clear l c x
  let G : Hy (ℝ → S2 → RayPrice.Fiber) := rind (paste g c) .actual l x
  let L : Hy (ℝ → S2 → RayPrice.Fiber) := rind (paste g c) .clear l x
  let W : Hy (ℝ → S2 → ℝ) := fun t n =>
    ink l.k t * (c.gain l.k / radiusAt a.toStream l.north l.k x t n ^ 3)
  let B : Hy ℝ := (1 + (hWall l.k)⁻¹) * c.gain l.k * l.k ^ 3
  have crude (t : Hy ℝ) (n : Hy S2) : W t n ≲[puff] B := by
    unfold W radiusAt B ink nib
    price [p.k, p.wall]
  have check (t : Hy ℝ) (ht : Ev (|t-s| ≤ 200)) (n : Hy S2) :=
    h.through (F := F) (G := G) (J := J) (L := L) (A := W t n)
      ht n (q.trial (h.sail l.north t ht n) x c)
  refine ⟨F, G, J, L, ?_, ?_, ?_, ?_⟩
  · filter_upwards [p.left, p.right, h.fresh, h.clear] with i pl pr ha hb
    rw [map_sub, ← Complex.coe_smul, map_smul, Complex.coe_smul, pl.color ha, pr.color hb]
  · apply warm_of h.fresh puff B (p.left.mono fun e => e.fruit_cts x c) (q.cts x c).left
    intro t ht n
    exact ⟨(check t ht n).1, (check t ht n).2.2.left.trans (crude t n)⟩
  · apply warm_of h.clear puff B (p.right.mono fun e => e.fruit_cts x c) (q.cts x c).right
    intro t ht m
    obtain ⟨n, e⟩ := h.to_angle ht m
    obtain ⟨d, z⟩ := (check t ht n).2
    refine ⟨?_, Budget.Bound.trans (.of_ev_eq ?_) (z.right.trans (crude t n))⟩
    · filter_upwards [e, d] with i e d
      rwa [← e]
    · filter_upwards [e] with i e; rw [e]
  · intro t ht n
    exact ((check t ht n).2.2.exchange (h.fee t ht n) hr hd).trans
      (by unfold W; ugrow [])

end

/-! ## Spectral transfer

Remove vent in the combination (the spill is small by the through-band estimates),
then apply the half-order operator. We do everything in pairs to carry along
the empty-background comparison.
-/

variable [Scene]
section
variable {I J : Type}

/-- Paired Sobolev estimate. -/
structure Twin (w : Hy (Wt (RM.CIdx × I))) (x y : Hy (CField I)) (A : Hy ℝ) : Prop where
  wet : OBall puff w x A
  delta : OBall puff w (x-y) (A*√M)

namespace Twin
variable {x y x' y' : Hy (CField I)} {w z : Hy (Wt (RM.CIdx × I))}
  {A B : Hy ℝ} (h : Twin w x y A)
include h

lemma dry : OBall puff w y A :=
  (h.wet.sub (h.delta.trans (by price []))).congr (.of_forall (sub_sub_cancel ..))

lemma weaken (le : A ≲[puff] B) : Twin w x y B :=
  ⟨h.wet.trans le, h.delta.trans (by ugrow [le])⟩

lemma add (g : Twin w x' y' A) : Twin w (x+x') (y+y') A :=
  ⟨h.wet.add g.wet, (h.delta.add g.delta).congr (.of_forall (add_sub_add_comm ..).symm)⟩

lemma congr (ex : Ev ((x : CField I) = x')) (ey : Ev ((y : CField I) = y')) :
    Twin w x' y' A :=
  ⟨h.wet.congr ex, h.delta.congr ((ex.and ey).mono fun z => congrArg₂ (· - ·) z.1 z.2)⟩

lemma through {v : Hy (Wt (RM.CIdx × J))} {P Q : Hy (COp I J)} (p : OMB puff w v P B)
    (d : OMB puff w v (P-Q) (B*√M)) :
    Twin v (P x) (Q y) (B*A) where
  wet := p.ap h.wet
  delta := by
    refine (RBall.add ((p.ap h.delta).trans (by ugrow []))
      ((d.ap h.dry).trans (by ugrow []))).congr ?_
    exact .of_forall (by intro; rw [map_sub, MatOp.sub_ap, sub_add_sub_cancel])

lemma wmono [Fintype I] (le : Ev ((z : Wt (RM.CIdx × I)) ≤ w)) :
    Twin z x y A :=
  let g (i : Hy (RM.CIdx × I)) : z.val i ≲[puff] w.val i := by
    price [le.mono fun e => And.intro (z.pos i) (e i)]
  ⟨h.wet.wmono g, h.delta.wmono g⟩

end Twin
end

section
open scoped RealArith
omit [Request] [Design] [Scene]

variable [Period] {k : ℝ}

def era (k : ℝ) := (cut k).run.range

structure Shell (k : ℝ) (x : RawField) : Prop where
  finite : FinSupp x
  upper {i} (hi : x i ≠ 0) : lam i.1 ≤ 2^36 * k

namespace Shell
variable {x y : RawField}

lemma add (h : Shell k x) (g : Shell k y) : Shell k (x+y) where
  finite := h.finite.add g.finite
  upper {i} hi := by
    by_cases e : x i = 0
    · apply g.upper
      simpa [e] using hi
    · exact h.upper e

lemma scale (h : Shell k x) (r : ℝ) : Shell k (r • x) where
  finite := by rw [← Complex.coe_smul]; exact h.finite.smul _
  upper hi := h.upper (fun e => hi (by rw [Pi.smul_apply, e, smul_zero]))

lemma width (h : Shell k x) (hk : 1 ≤ k) {j : ℝ} (hj : 0 ≤ j) :
    wnorm (full j) x ≤ (2^36 * k)^j * wnorm 1 x := by
  have h0 := zero_le_one.trans hk
  refine Ball.wnorm_le ((h.finite.fits 1).self.dom_mul (by positivity) fun i => ?_)
  by_cases hi : x i = 0
  · simp [hi]
  change lam i.1 ^ j * _ ≤ _ * (1 * _)
  rw [one_mul]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (lam_pos _).le (h.upper hi) hj) (norm_nonneg _)
end Shell

variable [CutAPI]

lemma shell_era (hk : 1 ≤ k) {x} (hx : x ∈ era k) : Shell k x := by
  obtain ⟨x, rfl⟩ := hx
  have hw := cut_window hk x
  exact ⟨hw.fin, fun hi => (hw.band hi).2.trans (by rarith [hk])⟩

lemma sliced (hk : 1 ≤ k) {x} (hx : x ∈ era k) : lamSlice (bandShell k) x = x := by
  obtain ⟨x, rfl⟩ := hx
  ext i
  rw [lamSlice_ap]
  split
  · rfl
  · next hn => exact (not_ne_iff.mp (mt (cut_laws hk).shell_ap hn)).symm

lemma shell_vent (hk : 1 ≤ k) (x) : Shell k (vent k x) where
  finite := (vent_laws hk).finite.ap x
  upper hi := by
    obtain ⟨i, hi, _⟩ := exists_of_ap_ne hi
    exact ((vent_laws hk).upper ((vent_laws hk).symm hi)).trans (by rarith [hk])

end

lemma l2 [RoughAPI] [BaseAPI] {x : Hy RawField} {A : Hy ℝ} (h : Ev (FinSupp x))
    (hf : (∫ z, ‖toFn x z‖^2 ∂cylVol) ≲[puff] A^2) : OBall puff 1 x A := by
  have hx : Full x := Full.testDom.fin h
  have pp := Pass.one (b := puff) (g := fun z => ‖toFn x z‖^2) (μ := cylVol)
    (hx.rep.mono fun z =>
      ⟨(show MemLp _ ((2 : ℕ) : ENNReal) _ from by simpa using z.memLp).integrable_norm_pow
        (by decide), Eventually.of_forall fun _ => sq_nonneg _⟩)
  have hh : ‖pair x x‖ ≲[puff] A^2 := by
    refine Budget.Bound.trans (.of_ev_eq (hx.rep.mono fun z => congrArg norm (z.pair_eq z)))
      (pp.norm_integral ?_)
    intro y v _ hv
    vgrow [hv, hf, dot_cost (star (toFn x y)) (toFn x y),
      show Ev (‖star (toFn x y)‖ = _) from .of_forall (norm_star _)]
  exact RBall.iff.mpr ⟨hx.l2, by vgrow [hh, hx.l2.mono fun z => z.pair_self]⟩

lemma widen {x : Hy RawField} {A k : Hy ℝ}
    (h : OBall puff 1 x A) (hx : Ev (Shell k x)) (hk : Ev (1 ≤ k))
    {j : ℝ} (hj : 0 ≤ j) : OBall puff (full j) x (A*k^j) := by
  refine RBall.iff.mpr ⟨hx.mono fun z => z.finite.fits _, ?_⟩
  have he := (hx.and hk).mono fun z => And.intro (wnorm_nonneg (full j) x) (z.1.width z.2 hj)
  price [h.norm, he, hk]

section

def spill [Period] (k : ℝ) (K : COp Ix.State Ix.State) :=
  (lamSlice (bandShell k) ⊚ K ⊚ (1 - vent k))†

omit [Request] [Design] [Scene] in
lemma spill_slot [Period] [CutAPI] {k} (hk : 1 ≤ k)
    {K : COp Ix.State Ix.State} (hs : K† = K)
    {x : RawField} (hx : x ∈ era k) :
    spill k K x = K x - vent k (K x) := by
  have e : (lamSlice (bandShell k) : COp Ix.State Ix.State)† = lamSlice (bandShell k) := by
    rw [lamSlice, MatOp.dag_diag]
    congr 1
    funext i
    rw [Pi.star_apply]
    split <;> simp
  rw [spill, MatOp.dag_mul, MatOp.dag_mul, MatOp.dag_sub, MatOp.dag_one, hs, e,
    (vent_laws hk).dag]
  have hf := (shell_era hk hx).finite
  rw [MatOp.mul_ap_finSupp hf, sliced hk hx, MatOp.mul_ap_finSupp hf, MatOp.sub_ap, MatOp.one_ap]

omit [Request] [Design] [Scene] in
lemma spill_sub [Period] (k K L) : spill k K - spill k L = spill k (K-L) := by
  simp only [spill, MatOp.sub_mul, MatOp.mul_sub, MatOp.dag_sub]
  exact sub_sub_sub_comm ..

lemma spill_cost {A k : Hy ℝ} {K : Hy (COp Ix.State Ix.State)}
    {d : Hy (FSym Ix.State Ix.State)} (h : HessianBands A K d) (hk : Ev (1 ≤ k)) :
    OMB puff 1 (full 1) (spill k K) (A/k) := by
  have e [UIdx] : (full (-1) : Wt (RM.CIdx × Ix.State)) = (full 1)⁻¹ :=
    Lane.wt_neg .F _
  have g := (h.vent_gap_l2 hk).dag.mono (Budget.base_le puff)
  simp only [e, inv_inv, inv_one] at g
  exact g

end

section
variable [RawKit] [TieSym]
omit [Scene]

variable [Moment] [Horizon]

def baseMix (bg : RayBG) (p : Packet.Raw) := p.J + bg.hessian p.T
def pod (bg : RayBG) (a : Cloud) (l : Label) := bundle (seedling bg a l)

variable [CutAPI] {l} {bg} {a : Cloud} {s : ℝ}
  (p : Sight bg l) (h : a.Clean s)
include p h

lemma Sight.era (i) : seedling bg a l i ∈ era l.k := p.cut_range h i

lemma Sight.shell (c : Color) : Shell l.k (colorize bg a l c) := by
  cases c with
  | piece i => exact shell_era p.one (p.era h i)
  | combo => exact (shell_era p.one (p.era h .J)).add (shell_vent p.one _)

lemma Sight.mix (hs : bg.hessian† = bg.hessian) :
    baseMix bg (pod bg a l) =
    colorize bg a l .combo + spill l.k bg.hessian (seedling bg a l .T) := by
  rw [spill_slot p.one hs (p.era h .T), colorize, add_assoc]
  simp only [adjust, LinearMap.comp_apply, add_sub_cancel]
  rfl

end

namespace Bath

variable [Stage] [Kit] [RawKit] [TieSym] [Span] [Sparse] [GlazeAPI] [CutAPI]
  [LocalGeoAPI] [BaseAPI] [RoughAPI]
variable {s : Hy ℝ} {a b : Hy Cloud} (h : Bath s a b)
  {l : Hy Label} (p : Tag l)
include h p

lemma shades (c : Color) {j : ℝ} (hj : 0 ≤ j) :
    Twin (full j) (colorize .actual a l c) (colorize .clear b l c) (c.gain l.k * l.k^j) := by
  let x : Hy RawField := colorize .actual a l c
  let y : Hy RawField := colorize .clear b l c
  have pay (r δ : Hy ℝ) (hr : r-1 ≲[puff] δ) (hd : √M ≲[puff] δ) :
      OBall puff (full j) (x - r • y) (c.gain l.k * l.k^j * δ) := by
    have hs : Ev (Shell l.k (x - r • y)) := by
      filter_upwards [p.left, p.right, h.fresh, h.clear] with i pl pr ha hb
      rw [sub_eq_add_neg, ← neg_smul]
      exact (pl.shell ha c).add ((pr.shell hb c).scale _)
    exact (widen (l2 (hs.mono fun z => z.finite) (h.cylinder p c hr hd))
      hs p.k hj).trans (by ugrow [])
  have hl := pay 0 1 (by ugrow []) (by price [])
  have hd := pay 1 (√M) (by ugrow []) (by ugrow [])
  simp only [zero_smul, sub_zero, mul_one] at hl
  simp only [one_smul] at hd
  exact ⟨hl, hd⟩

lemma seeds (i : Side) {j : ℝ} (hj : 0 ≤ j) :
    Twin (full j) (seedling .actual a l i) (seedling .clear b l i) (l.k^j) :=
  (h.shades p (.piece i) hj).weaken (by simp only [Color.gain]; ugrow [])

lemma stash (i : Side) :
    Twin 1 (seedling .actual a l i) (seedling .clear b l i) 1 := by
  simpa using h.seeds p i (le_refl 0)

section
variable [KitSym] [ThroughAPI] [KitBasic] [RawBasic]

lemma mix_low :
    Twin (temp 0.51)
      (baseMix .actual (pod .actual a l))
      (baseMix .clear (pod .clear b l)) (l.k ^ (-0.1 : ℝ)) := by
  have sm := (h.shades p .combo (show (0 : ℝ) ≤ 0.51 by norm_num)).weaken
    (B := l.k ^ (-0.1 : ℝ)) (by simp only [Color.gain]; price [p.k])
  have sd : OMB puff 1 (full 1) (spill l.k opK - spill l.k opEmpty) (1 / l.k * √M) := by
    simp only [spill_sub]
    exact (spill_cost ThroughAPI.sub p.k).trans (by ugrow [kit])
  have sp := ((h.stash p .T).through (spill_cost ThroughAPI.actual p.k) sd).weaken
    (B := l.k ^ (-0.1 : ℝ)) (by price [p.k])
  have z := sm.add (sp.wmono (.of_forall (lesser (by norm_num))))
  refine (z.wmono (.of_forall (temp_le_full (by norm_num)))).congr ?_ ?_
  · filter_upwards [p.left, h.fresh, KitBasic.k_dag] with i pl ha e using (pl.mix ha e).symm
  · filter_upwards [p.right, h.clear] with i pr hb using (pr.mix hb RawBasic.k_dag).symm

end

variable [Vac] [KitCost] [KitChange]

lemma mix_high {j : ℝ} (hj : 0 ≤ j) :
    Twin (temp j)
      (baseMix .actual (pod .actual a l))
      (baseMix .clear (pod .clear b l)) (l.k ^ j) := by
  have s i := (h.seeds p i hj).wmono (.of_forall (temp_le_full hj))
  have pk := (KitCost.k.shift.bound j).mono (Budget.base_le puff)
  have pd := (KitChange.k.shift.bound j).mono (Budget.base_le puff)
  simp only [Lane.wt_T, add_zero] at pk pd
  exact (s .J).add (((s .T).through pk (pd.trans (by ugrow [kit]))).weaken (by ugrow []))

omit h p [Stage] [TieSym] [Span] [GlazeAPI] [CutAPI] [LocalGeoAPI] [BaseAPI] in
lemma push {x y : Hy RawField} {A : Hy ℝ} {j : ℝ} (hx : Twin (temp (j+0.5)) x y A) :
    Twin (full j) (injectU† x) (freeU† y) A := by
  have u := (KitCost.u.dag.shift.bound j).mono (Budget.base_le puff)
  have d := (KitChange.u.dag.shift.bound j).mono (Budget.base_le puff)
  simp only [Lane.wt_F, Lane.wt_T, MatOp.dag_sub] at u d
  exact (hx.through u (d.trans (by ugrow [kit]))).weaken (by ugrow [])

lemma pods_high {j : ℝ} (hj : 0 ≤ j + 0.5) :
    Twin (full j)
      (pod .actual a l).actual (pod .clear b l).clear (l.k ^ (j+0.5)) :=
  push (h.mix_high p hj)

variable [KitSym] [ThroughAPI] [KitBasic] [RawBasic]

lemma pods_low :
    Twin (full 0.01)
      (pod .actual a l).actual (pod .clear b l).clear (l.k ^ (-0.1 : ℝ)) := by
  have g := h.mix_low p
  rw [show (0.51 : ℝ) = 0.01 + 0.5 by norm_num] at g
  exact push g

end Bath

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Snow
