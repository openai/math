module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.AngularTransit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.Solid
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Detector thresholds (Ao2.2)

The geometric `DepthLaw` implies sharp tails of depth for each
power-weighted detector and all locally comparable detectors.
In log radius, the area upper exponent is piecewise affine
with two corners, from the outer radius, slicing and the
ambient quadratic bound. Thus the optimum is at one corner
or the other. Both are attained (area and inner-radius estimates).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs

open scoped RealArith

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Filter Real Asymptotics Readings MeasureTheory
open scoped Topology

/-! ## Exponential rates -/

structure ExpRate {α : Type} (l : Filter α) (R g : α → ℝ) (a : ℝ) : Prop where
  lower (b : ℝ) (hb : b < a) : ∀ᶠ s in l, exp (R s * b) ≤ g s
  upper (b : ℝ) (hb : a < b) : ∀ᶠ s in l, g s ≤ exp (R s * b)

namespace ExpRate

variable {α β : Type} {l : Filter α} {R g k : α → ℝ} {a b : ℝ}

lemma pos (h : ExpRate l R g a) : ∀ᶠ s in l, 0 < g s :=
  (h.lower _ (sub_one_lt _)).mono fun _ hs => (exp_pos _).trans_le hs

lemma logs (h : ExpRate l R g a) (hr : ∀ᶠ s in l, 0 < R s) :
    Tendsto (fun s => log (g s) / R s) l (𝓝 a) := by
  apply tendsto_order.2
  constructor
  · intro u hu
    obtain ⟨v, huv, hv⟩ := exists_between hu
    filter_upwards [h.lower v hv, hr, h.pos] with s hs hp hq
    exact huv.trans_le ((le_div_iff₀' hp).mpr ((le_log_iff_exp_le hq).mpr hs))
  · intro u hu
    obtain ⟨v, hv, hvu⟩ := exists_between hu
    filter_upwards [h.upper v hv, hr, h.pos] with s hs hp hq
    exact ((div_le_iff₀' hp).mpr ((log_le_iff_le_exp hq).mpr hs)).trans_lt hvu

lemma of_logs (hr : ∀ᶠ s in l, 0 < R s) (hp : ∀ᶠ s in l, 0 < g s)
    (lim : Tendsto (fun s => log (g s) / R s) l (𝓝 a)) : ExpRate l R g a := by
  constructor
  · intro b hb
    filter_upwards [hr, hp, lim.eventually (le_mem_nhds hb)] with s hs hg he
    exact (le_log_iff_exp_le hg).mp ((le_div_iff₀' hs).mp he)
  · intro b hb
    filter_upwards [hr, hp, lim.eventually (ge_mem_nhds hb)] with s hs hg he
    exact (log_le_iff_le_exp hg).mp ((div_le_iff₀' hs).mp he)

lemma of_exp (hr : ∀ᶠ s in l, 0 < R s) (lim : Tendsto (fun s => g s / R s) l (𝓝 a)) :
    ExpRate l R (fun s => exp (g s)) a :=
  of_logs hr (.of_forall fun _ => exp_pos _) (by simpa only [log_exp])

lemma const (hr : Tendsto R l atTop) (ha : 0 < a) :
    ExpRate l R (fun _ => a) 0 :=
  of_logs (high_pos hr) (.of_forall fun _ => ha) (tendsto_const_nhds.div_atTop hr)

lemma comp (h : ExpRate l R g a) {m : Filter β} {u : β → α} (hu : Tendsto u m l) :
    ExpRate m (R ∘ u) (g ∘ u) a :=
  ⟨fun _ hv => hu.eventually (h.lower _ hv), fun _ hv => hu.eventually (h.upper _ hv)⟩

lemma congr (h : ExpRate l R g a) (he : g =ᶠ[l] k) : ExpRate l R k a := by
  constructor
  · intro u hu
    filter_upwards [h.lower u hu, he] with s hs eq
    exact hs.trans eq.le
  · intro u hu
    filter_upwards [h.upper u hu, he] with s hs eq
    exact eq.ge.trans hs

lemma change (h : ExpRate l R g a) {S : α → ℝ}
    (hr : ∀ᶠ s in l, 0 < R s) (hs : ∀ᶠ s in l, 0 < S s)
    (lim : Tendsto (fun s => R s / S s) l (𝓝 b)) :
    ExpRate l S g (a*b) := by
  refine of_logs hs h.pos (((h.logs hr).mul lim).congr' ?_)
  filter_upwards [hr] with s hp
  rw [← mul_div_assoc, div_mul_cancel₀ _ hp.ne']

lemma mul (hg : ExpRate l R g a) (hk : ExpRate l R k b) (hr : ∀ᶠ s in l, 0 < R s) :
    ExpRate l R (fun s => g s * k s) (a+b) := by
  have both := hg.pos.and hk.pos
  refine of_logs hr (both.mono fun _ h => mul_pos h.1 h.2)
    (((hg.logs hr).add (hk.logs hr)).congr' ?_)
  filter_upwards [both] with s hs
  rw [log_mul hs.1.ne' hs.2.ne', add_div]

lemma scale (hg : ExpRate l R g a) (hr : Tendsto R l atTop) (hb : 0 < b) :
    ExpRate l R (fun s => b * g s) a :=
  zero_add a ▸ (const hr hb).mul hg (high_pos hr)

lemma eventually_lt (hg : ExpRate l R g a) (hk : ExpRate l R k b)
    (hr : ∀ᶠ s in l, 0 < R s) (h : a < b) : ∀ᶠ s in l, g s < k s := by
  filter_upwards [(hg.logs hr).eventually_lt (hk.logs hr) h, hr, hg.pos, hk.pos]
    with s hs hp h1 h2
  exact (log_lt_log_iff h1 h2).mp ((div_lt_div_iff_of_pos_right hp).mp hs)

lemma subtract (hg : ExpRate l R g a) (hk : ExpRate l R k b) (hr : Tendsto R l atTop)
    (h : b < a) : ExpRate l R (fun s => g s - k s) a := by
  constructor
  · intro v hv
    have half := hg.scale hr (show (0 : ℝ) < 1/2 by norm_num)
    filter_upwards [hk.eventually_lt half (high_pos hr) h, half.lower v hv] with s hs hh
    rarith [hs, hh]
  · intro v hv
    filter_upwards [hk.pos, hg.upper v hv] with s hs hh
    exact (sub_le_self _ hs.le).trans hh

lemma decay (hg : ExpRate l R g a) (hr : Tendsto R l atTop) (ha : a < 0) :
    Tendsto g l (𝓝 0) := by
  obtain ⟨b, hb, hb'⟩ := exists_between ha
  exact squeeze_zero' (hg.pos.mono fun _ hp => hp.le) (hg.upper b hb)
    (tendsto_exp_atBot.comp (hr.atTop_mul_const_of_neg hb'))

end ExpRate

end
end

noncomputable section

open Set Filter Real Asymptotics Readings MeasureTheory Metric
open scoped Topology

/-! ## Log radius and powers -/

public lemma separation_bounds (θ scar : Angle) :
    separation scar θ ∈ Icc (dist θ scar) (exp π * dist θ scar) := by
  let x := arccos (θ.val ⬝ᵥ scar.val)
  let v := θ.val - scar.val
  have d : dist θ scar = ‖v‖ := dist_eq_norm_sub θ.val scar.val
  have dot := abs_dotProduct_le θ.val scar.val
  rw [θ.unit, scar.unit, one_mul, abs_le] at dot
  have r : rad v ^ 2 = 2 * (1 - cos x) := by
    unfold v x
    rw [rad_sq, sub_dotProduct, dotProduct_sub, dotProduct_sub, θ.property, scar.property,
      cos_arccos dot.1 dot.2, dotProduct_comm scar.val θ.val]
    rarith
  rw [d]
  change x ∈ Icc _ _
  constructor
  · refine (norm_le_rad v).trans (le_of_sq_le_sq ?_ (arccos_nonneg _))
    rarith [r, Real.one_sub_sq_div_two_le_cos (x := x)]
  have hp : |x| ≤ π := by
    rw [abs_of_nonneg (arccos_nonneg _)]
    exact arccos_le_pi _
  have w : x ^ 2 ≤ (π ^ 2 / 4) * rad v ^ 2 := by
    have h := Real.cos_le_one_sub_mul_cos_sq hp
    rw [div_mul_eq_mul_div, le_sub_comm, div_le_iff₀ (pow_pos pi_pos _)] at h
    rw [r]
    rarith [h]
  have hi : x ≤ π/2 * rad v := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (by positivity) (rad_nonneg _))
    rw [mul_pow, div_pow]
    norm_num
    exact w
  have bound := Solid.chord_upper θ.val scar.val
  rw [dist_eq_norm_sub] at bound
  refine hi.trans ((mul_le_mul_of_nonneg_left bound (by positivity)).trans ?_)
  rw [← mul_assoc, div_mul_cancel₀ _ two_ne_zero]
  exact mul_le_mul_of_nonneg_right (by rarith [add_one_le_exp π]) (norm_nonneg _)

variable {scar : Angle} {σ : ℝ}

def band (scar : Angle) (t d : ℝ) :=
  closedBall scar (exp (t+d)) \ closedBall scar (exp (t-d))

lemma band_meas {t d} : MeasurableSet (band scar t d) :=
  measurableSet_closedBall.diff measurableSet_closedBall

lemma band_weight {θ : Angle} {t d : ℝ} (hx : θ ∈ band scar t d) :
    weight scar σ θ ∈ Icc (exp (σ*t- |σ| *(π+d))) (exp (σ*t+ |σ| *(π+d))) := by
  have l := (lt_of_not_ge hx.2).le.trans (separation_bounds θ scar).1
  have u := (separation_bounds θ scar).2.trans (mul_le_mul_of_nonneg_left hx.1 (exp_pos _).le)
  have pos := (exp_pos _).trans_le l
  rw [← exp_add, ← log_le_iff_le_exp pos] at u
  rw [← le_log_iff_exp_le pos] at l
  have h : |log (separation scar θ) * σ - σ*t| ≤ |σ| * (π+d) := by
    rw [mul_comm _ σ, ← mul_sub, abs_mul]
    refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_, ?_⟩) (abs_nonneg _)
    · rarith [l, pi_pos]
    · rarith [u]
  rw [weight, rpow_def_of_pos pos, mem_Icc, exp_le_exp, exp_le_exp]
  constructor
  · rarith [(abs_le.mp h).1]
  · rarith [(abs_le.mp h).2]

lemma band_pickup {A} (ha : MeasurableSet A) {t d} (sub : A ⊆ band scar t d) :
    pickup scar σ A ∈ Icc
      (ENNReal.ofReal (area.real A * exp (σ*t - |σ| * (π+d))))
      (ENNReal.ofReal (area.real A * exp (σ*t + |σ| * (π+d)))) := by
  have eq (r : ℝ) : ENNReal.ofReal (area.real A * r) = ∫⁻ _θ in A, ENNReal.ofReal r ∂area := by
    rw [setLIntegral_const, ENNReal.ofReal_mul measureReal_nonneg,
      ofReal_measureReal (measure_ne_top _ _), mul_comm]
  rw [pickup, withDensity_apply _ ha, eq, eq]
  constructor
  · exact setLIntegral_mono' ha (fun θ hx => ENNReal.ofReal_le_ofReal (band_weight (sub hx)).1)
  · exact setLIntegral_mono' ha (fun θ hx => ENNReal.ofReal_le_ofReal (band_weight (sub hx)).2)

lemma cap_upper : ∃ C : ℝ, ∀ θ : Angle, ∀ t,
    area.real (closedBall θ (exp t)) ≤ exp (2*t+C) := by
  obtain ⟨_, K, _, kp, caps⟩ := Solid.caps
  refine ⟨K, fun θ t => ?_⟩
  rcases le_total t 0 with h | h
  · rw [exp_add, mul_comm, two_mul, exp_add, ← sq]
    exact (caps θ _ (exp_pos t) (exp_le_one_iff.mpr h)).2.trans
      (mul_le_mul_of_nonneg_right (by rarith [add_one_le_exp K]) (sq_nonneg _))
  · exact measureReal_le_one.trans (one_le_exp (by positivity))

public lemma area_singleton (θ : Angle) : area {θ} = 0 := by
  obtain ⟨C, cap⟩ := cap_upper
  by_contra ne
  have pos := ENNReal.toReal_pos ne (measure_ne_top _ _)
  let a := log (area.real {θ})
  have l := (measureReal_mono (μ := area)
    (singleton_subset_iff.mpr (mem_closedBall_self (exp_pos _).le))).trans (cap θ ((a-1-C)/2))
  have : a ≤ _ := (log_le_iff_le_exp pos).mpr l
  rarith [this]

lemma cover {θ} (ne : θ ≠ scar) : ∃ j : ℕ, θ ∈ band scar (-j) 2 := by
  have pos := dist_pos.mpr ne
  have u : log (dist θ scar) ≤ 1 := by
    rw [log_le_iff_le_exp pos]
    rw [Subtype.dist_eq, dist_eq_norm_sub]
    rarith [norm_sub_le θ.val scar.val, Solid.short θ, Solid.short scar, add_one_le_exp 1]
  let x := 1 - log (dist θ scar)
  use ⌊x⌋₊
  rw [band, Set.mem_sdiff, mem_closedBall, mem_closedBall, not_le,
    ← log_le_iff_le_exp pos, ← lt_log_iff_exp_lt pos]
  unfold x
  constructor
  · rarith [Nat.floor_le (sub_nonneg.mpr u)]
  · rarith [Nat.lt_floor_add_one (1-log (dist θ scar))]

/-- Sum log shells, sacrificing a bit of dimensional gain for summability. -/
lemma sum_shells (scar : Angle) (σ) {δ : ℝ} (hp : 0 < δ) :
    ∃ C : ℝ, ∀ A, MeasurableSet A → ∀ K,
      (∀ t : ℝ, t ≤ 0 → area.real (A ∩ band scar t 2) ≤ exp (K + (δ-σ)*t)) →
      pickup scar σ A ≤ ENNReal.ofReal (C * exp K) := by
  let Z (j : ℕ) := exp (-δ * j)
  have sum : Summable Z := summable_exp_nat_mul_of_ge (neg_neg_of_pos hp) (fun _ => le_rfl)
  let b := exp (|σ| * (π+2))
  refine ⟨(∑' j, Z j) * b, fun A ha K h => ?_⟩
  let B (j : ℕ) := A ∩ band scar (-j) 2
  have sub : A ⊆ {scar} ∪ ⋃ j, B j := fun θ hx => by
    by_cases e : θ = scar
    · exact .inl e
    · obtain ⟨j, hj⟩ := cover e
      exact .inr (mem_iUnion.mpr ⟨j, hx, hj⟩)
  have null : pickup scar σ {scar} = 0 :=
    withDensity_absolutelyContinuous _ _ (area_singleton scar)
  refine (measure_mono sub).trans ((measure_union_le _ _).trans ?_)
  rw [null, zero_add, mul_assoc, ← tsum_mul_right]
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => by unfold Z b; positivity) (sum.mul_right _)]
  refine (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun j => ?_)
  refine (band_pickup (A := B j) (ha.inter band_meas) inter_subset_right).2.trans
    (ENNReal.ofReal_le_ofReal ?_)
  refine (mul_le_mul_of_nonneg_right (h _ (neg_nonpos_of_nonneg (Nat.cast_nonneg j)))
    (exp_pos _).le).trans ?_
  unfold Z b
  rw [← exp_add, ← exp_add, ← exp_add]
  exact le_of_eq (congrArg exp (by ring))

public lemma pickup_finite (scar : Angle) (h : -2 < σ) : IsFiniteMeasure (pickup scar σ) := by
  obtain ⟨C, cap⟩ := cap_upper
  obtain ⟨D, bound⟩ := sum_shells scar σ (show 0 < 2 + σ by rarith [h])
  refine ⟨lt_of_le_of_lt (bound univ MeasurableSet.univ (C+4) ?_) ENNReal.ofReal_lt_top⟩
  intro t _
  refine (measureReal_mono (inter_subset_right.trans sdiff_subset)).trans
    ((cap scar _).trans (exp_le_exp.mpr ?_))
  rarith

public lemma weight_meas (scar : Angle) (σ) : Measurable (weight scar σ) := by
  unfold weight separation dotProduct
  exact (continuous_arccos.comp (continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_subtype_val).mul continuous_const)).measurable.pow_const _

lemma pickup_ne (scar : Angle) (σ) : pickup scar σ univ ≠ 0 := by
  rw [pickup, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  intro h
  have ae : ∀ᵐ θ ∂area, θ ≠ scar := by simpa [ae_iff] using area_singleton scar
  obtain ⟨θ, ne, zero⟩ := (ae.and ((lintegral_eq_zero_iff
    (weight_meas scar σ).ennreal_ofReal).mp h)).exists
  exact (ENNReal.ofReal_pos.mpr (rpow_pos_of_pos
    ((dist_pos.mpr ne).trans_le (separation_bounds θ scar).1) _)).ne' zero

public lemma detector_weighted (w : Dials) (scar : Angle) (h : -2 < σ) :
    Detector w scar (weighted scar σ) (w.threshold σ) := by
  have := pickup_finite scar h
  have hp := ENNReal.toReal_pos (pickup_ne scar σ) (measure_ne_top _ _)
  refine ⟨⟨ENNReal.inv_mul_cancel (pickup_ne scar σ) (measure_ne_top _ _)⟩, σ, h, rfl, ?_⟩
  let c := (pickup scar σ).real univ
  have pos : 0 < c := hp
  refine ⟨max c c⁻¹, lt_max_of_lt_left pos, univ, univ_mem, fun A _ _ => ?_⟩
  have eq : (weighted scar σ).real A = c⁻¹ * (pickup scar σ).real A := by
    rw [Measure.real, weighted, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_inv]
    rfl
  refine ⟨eq.trans_le (mul_le_mul_of_nonneg_right (le_max_right ..) measureReal_nonneg), ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left ..) measureReal_nonneg)
  rw [eq, mul_inv_cancel_left₀ pos.ne']

public lemma detector_area (w : Dials) (scar : Angle) : Detector w scar area w.q := by
  have eq : pickup scar 0 = area := by simp [pickup, weight]
  refine ⟨inferInstance, 0, by norm_num, by norm_num [Dials.threshold, Dials.q],
    1, zero_lt_one, univ, univ_mem, fun _ _ _ => ?_⟩
  simp only [eq, one_mul, le_refl, and_self]

public lemma Dials.threshold_two (w : Dials) : w.threshold 2 = w.q2 := by
  norm_num [threshold, q2, q, add_div]

/-! ## Upper and lower exponents -/

abbrev Rate (u : ℕ → ℝ) := ExpRate atTop (fun n : ℕ => (n : ℝ)) u

variable {w : Dials} {depth : Angle → ℕ∞} {f : Firmware}

lemma DepthLaw.area_rate (h : DepthLaw w scar depth) :
    Rate (fun n => area.real (deep depth n)) (-(w.beta * w.T)) := by
  obtain ⟨B, bill⟩ := h.creased
  obtain ⟨c, C, hp, tail⟩ := bill.tail
  have kp : 0 < C := by
    obtain ⟨_, l, u⟩ := tail.exists
    exact hp.trans_le (l.trans u)
  have price : Rate (fun n => exp (-B n)) (-(w.beta * w.T)) :=
    ExpRate.of_exp (high_pos tendsto_natCast_atTop_atTop)
      (by simpa only [neg_div] using (delta_rate bill.step).neg)
  constructor
  · intro b hb
    filter_upwards [(price.scale tendsto_natCast_atTop_atTop hp).lower b hb, tail] with n hn est
    rw [exp_neg, ← div_eq_mul_inv] at hn
    exact hn.trans ((div_le_iff₀' (exp_pos _)).mpr est.1)
  · intro b hb
    filter_upwards [(price.scale tendsto_natCast_atTop_atTop kp).upper b hb, tail] with n hn est
    rw [exp_neg, ← div_eq_mul_inv] at hn
    exact ((le_div_iff₀' (exp_pos _)).mpr est.2).trans hn

/-- Large-deviation upper exponent on a shell, optimized at either
the outer or inner radius depending on weight. -/
def optimum (x y σ : ℝ) := max (x + y + σ*x) (y + y + σ*y)

lemma shell_exponent {a b t x y : ℝ} (l : b ≤ 2*t + a) (u : b ≤ t + y + a)
    (radius : t ≤ x) (h : -2 ≤ σ) :
    b ≤ optimum x y σ + a - σ*t := by
  rcases le_total (-1) σ with hi | lo
  · have nn : 0 ≤ 1+σ := by rarith [hi]
    have opt : x+y+σ*x ≤ optimum x y σ := le_max_left ..
    rarith [u, opt, mul_le_mul_of_nonneg_left radius nn]
  · have opt : y+y+σ*y ≤ optimum x y σ := le_max_right ..
    rcases le_total t y with left | right
    · rarith [l, opt, mul_le_mul_of_nonneg_left left (show 0 ≤ 2+σ by rarith [h])]
    · rarith [u, opt, mul_le_mul_of_nonneg_left right (show 0 ≤ -1-σ by rarith [lo])]

namespace DepthLaw

variable (h : DepthLaw w scar depth) {x y : ℝ} (hx : x = -(w.slow * w.T))
  (hy : y = -(w.fast * w.T))

include h hx hy

lemma upper (hs : -2 < σ) (a : ℝ) (ha : optimum x y σ < a) :
    ∀ᶠ n in atTop, (pickup scar σ).real (deep depth n) ≤ exp (n*a) := by
  have cont : Continuous (fun d => optimum (x+2*d) (y+d) (σ-d) + d) := by
    unfold optimum
    fun_prop
  have ev : ∀ᶠ d in 𝓝[>] (0:ℝ),
      optimum (x+2*d) (y+d) (σ-d) + d < a ∧ d < 2+σ ∧ 0 < d :=
    ((cont.continuousAt.eventually (gt_mem_nhds (by simpa using ha))).filter_mono
      nhdsWithin_le_nhds).and ((eventually_nhdsWithin_of_eventually_nhds
        (gt_mem_nhds (by rarith [hs]))).and self_mem_nhdsWithin)
  obtain ⟨δ, lt, lo, hp⟩ := ev.exists
  obtain ⟨C, bound⟩ := sum_shells scar σ hp
  obtain ⟨K, cap⟩ := cap_upper
  have large := (tendsto_natCast_atTop_atTop.atTop_mul_const hp).eventually
    (eventually_ge_atTop (max 2 (4+K)))
  filter_upwards [h.closed, h.radius (x+δ) (by rarith [hx,hp]),
    h.slice (y+δ) (by rarith [hy,hp]), absorb lt C, large] with n hc rad line gap hi
  apply ENNReal.toReal_le_of_le_ofReal (exp_pos _).le
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal gap)
  refine bound _ hc.measurableSet _ (fun t _ => ?_)
  rw [max_le_iff] at hi
  let A := deep depth n ∩ band scar t 2
  rcases le_or_gt (area.real A) 0 with l | pos
  · exact l.trans (exp_pos _).le
  have l : log (area.real A) ≤ 2*t + n*δ := by
    rw [log_le_iff_le_exp pos]
    refine (measureReal_mono (inter_subset_right.trans sdiff_subset)).trans ?_
    exact (cap _ _).trans (exp_le_exp.mpr (by rarith [hi.2]))
  have u : log (area.real A) ≤ t + n*(y+δ) + n*δ := by
    rw [log_le_iff_le_exp pos]
    refine (measureReal_mono (inter_subset_inter_right _ sdiff_subset)).trans ?_
    refine (line _ (exp_pos _)).trans ?_
    rw [← exp_add]
    exact exp_le_exp.mpr (by rarith [hi.1])
  have radius : t ≤ n*(x+2*δ) := by
    obtain ⟨θ, hx, hθ⟩ := nonempty_of_measure_ne_zero (ENNReal.toReal_pos_iff.mp pos).1.ne'
    have small : t - 2 < n*(x+δ) :=
      exp_lt_exp.mp ((lt_of_not_ge hθ.2).trans_le (rad θ hx))
    rarith [small, hi.1]
  rw [← log_le_iff_le_exp pos]
  have e := shell_exponent l u radius (show -2 ≤ σ-δ by rarith [lo])
  have eq : optimum (n*(x+2*δ)) (n*(y+δ)) (σ-δ) =
      n * optimum (x+2*δ) (y+δ) (σ-δ) := by
    unfold optimum
    rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg n)]
    congr 1 <;> ring
  rw [eq] at e
  rarith [e]

lemma corner (yn : y ≤ 0) {z} (hz : z = x ∨ z = y) {δ} (hp : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, exp (n * (z+y-δ)) ≤
      area.real (deep depth n ∩ closedBall scar (exp (n*z + n*δ))) := by
  rcases hz with rfl | rfl
  · have lt : z+y-δ < -(w.beta * w.T) := by
      rw [hx, hy, Dials.fast]; rarith [hp]
    filter_upwards [h.area_rate.lower _ lt, h.radius (z+δ) (by rarith [hx,hp])]
      with n hn radius
    rw [← mul_add]
    exact hn.trans (measureReal_mono (fun θ hx => ⟨hx, radius θ hx⟩))
  · obtain ⟨c, _, cp, _, caps⟩ := Solid.caps
    have lt : z-δ/4 < -(w.fast*w.T) := by rarith [hy,hp]
    have gap := absorb (show z+z-δ < (z-δ/4)+(z-δ/4) by rarith [hp]) c⁻¹
    filter_upwards [h.inner _ lt, gap] with n inner le
    have nn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
    have low := (caps scar _ (exp_pos (n * (z-δ/4))) (exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos nn (by rarith [yn,hp])))).1
    rw [mul_add _ _ (z-δ/4), exp_add, ← sq, inv_mul_le_iff₀ cp] at le
    refine (le.trans low).trans (measureReal_mono (subset_inter inner ?_))
    exact closedBall_subset_closedBall (exp_le_exp.mpr (by rarith [mul_nonneg nn hp.le]))

lemma annulus (yn : y ≤ 0) {z} (hz : z = x ∨ z = y) {δ} (hp : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, exp (n * (z+y-δ/2)) ≤
      area.real (deep depth n ∩ band scar (n*z) (n*δ)) := by
  have lt : z+y-δ/2 < z+y-δ/4 := by rarith [hp]
  filter_upwards [h.corner hx hy yn hz (show 0 < δ/4 by positivity),
    h.slice (y+δ/2) (by rarith [hy,hp]), absorb lt 2, h.closed] with n mass line gap hc
  let D := deep depth n
  let A := D ∩ closedBall scar (exp (n*z + n*δ))
  let B := D ∩ closedBall scar (exp (n*z - n*δ))
  have nn := mul_nonneg (Nat.cast_nonneg n) hp.le
  have a : 2 * exp (n * (z+y-δ/2)) ≤ area.real A :=
    (gap.trans mass).trans (measureReal_mono (inter_subset_inter_right _
      (closedBall_subset_closedBall (exp_le_exp.mpr (by rarith [nn])))))
  have b : area.real B ≤ exp (n * (z+y-δ/2)) := by
    refine (line _ (exp_pos _)).trans ?_
    rw [← exp_add]; exact exp_le_exp.mpr (by rarith)
  have sub : B ⊆ A := inter_subset_inter_right _
    (closedBall_subset_closedBall (exp_le_exp.mpr (by rarith [nn])))
  have enough : exp (n * (z+y-δ/2)) ≤ area.real (A \ B) := by
    rw [measureReal_sdiff sub (hc.measurableSet.inter measurableSet_closedBall)]
    rarith [a, b]
  exact enough.trans (measureReal_mono
    (fun _ h => ⟨h.1.1, h.1.2, fun hx => h.2 ⟨h.1.1, hx⟩⟩))

lemma lower (hs : -2 < σ) (yn : y ≤ 0) {a} (ha : a < optimum x y σ) :
    ∀ᶠ n : ℕ in atTop, exp (n*a) ≤ (pickup scar σ).real (deep depth n) := by
  obtain ⟨z,hz,opt⟩ : ∃ z, (z = x ∨ z = y) ∧ a < z + y + σ*z :=
    (lt_max_iff.mp ha).elim (fun h => ⟨x, .inl rfl, h⟩) (fun h => ⟨y, .inr rfl, h⟩)
  obtain ⟨δ, hp, small⟩ := exists_between (div_pos (sub_pos.mpr opt)
    (show 0 < |σ| + 1 by positivity))
  have := pickup_finite scar hs
  have big := (tendsto_natCast_atTop_atTop.atTop_mul_const (half_pos hp)).eventually
    (eventually_ge_atTop (|σ| * π))
  filter_upwards [h.annulus hx hy yn hz hp, h.closed, big] with n est hc hi
  rw [Measure.real, ← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
  let A := deep depth n ∩ band scar (n*z) (n*δ)
  have bound := band_pickup (σ := σ) (A := A) (hc.measurableSet.inter band_meas)
    inter_subset_right
  refine le_trans ?_ (bound.1.trans (measure_mono inter_subset_left))
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (mul_le_mul_of_nonneg_right est (exp_pos _).le))
  rw [← exp_add, exp_le_exp]
  rw [lt_div_iff₀ (by positivity)] at small
  rarith [hi, mul_le_mul_of_nonneg_left small.le (Nat.cast_nonneg (α := ℝ) n)]

end DepthLaw

lemma price (hw : w.Valid f) (hs : -2 < σ) :
    optimum (-(w.slow*w.T)) (-(w.fast*w.T)) σ = -w.threshold σ * w.charge ∧
      0 < w.threshold σ := by
  have fpos : 0 < w.fast := hw.slow_pos.trans_le hw.rates
  have gap := sub_nonneg.mpr (mul_le_mul_of_nonneg_right
    (show w.slow ≤ w.fast from hw.rates) hw.T_pos.le)
  rw [optimum, Dials.threshold, Dials.charge, neg_mul, ← mul_assoc, div_mul_cancel₀ _ hw.chi_pos.ne']
  split_ifs with hi
  · have nn := mul_nonneg (show 0 ≤ 1+σ by rarith [hi]) gap
    rw [max_eq_left (by rarith [nn])]
    constructor
    · unfold Dials.fast; ring
    · exact div_pos (by
        unfold Dials.fast at fpos
        rarith [fpos, mul_le_mul_of_nonneg_right hi hw.slow_pos.le]) hw.chi_pos
  · have nn := mul_nonneg (show 0 ≤ -1-σ by rarith [lt_of_not_ge hi]) gap
    rw [max_eq_right (by rarith [nn])]
    exact ⟨by ring, div_pos (mul_pos (by rarith [hs]) fpos) hw.chi_pos⟩

/-- (Ao-tail), with the price written per stride: `-qσ * χ * T`. -/
public theorem DepthLaw.detector_tail (h : DepthLaw w scar depth) (hw : w.Valid f)
    {μ q} (d : Detector w scar μ q) :
    0 < q ∧ ExpRate atTop (fun n : ℕ => (n:ℝ)) (fun n => μ.real (deep depth n)) (-q*w.charge) := by
  obtain ⟨s,hs,rfl,C,cp,U,hu,like⟩ := d.kind
  obtain ⟨eq,pos⟩ := price hw hs
  have e : Rate (fun n => (pickup scar s).real (deep depth n)) (-w.threshold s * w.charge) := by
    rw [← eq]
    have neg := neg_nonpos.mpr (mul_pos (hw.slow_pos.trans_le hw.rates) hw.T_pos).le
    exact ⟨fun _ => h.lower rfl rfl hs neg, h.upper rfl rfl hs⟩
  have small : ∀ᶠ n in atTop, deep depth n ⊆ U := by
    obtain ⟨b,big,neg⟩ := exists_between (neg_neg_of_pos (mul_pos hw.slow_pos hw.T_pos))
    obtain ⟨r,hp,ball⟩ := nhds_basis_closedBall.mem_iff.mp hu
    filter_upwards [h.radius b big, absorb neg r⁻¹] with n hn gap θ hx
    rw [mul_zero, exp_zero, inv_mul_le_iff₀ hp, mul_one] at gap
    exact ball ((hn θ hx).trans gap)
  refine ⟨pos, ⟨?_, ?_⟩⟩
  · intro b hb
    filter_upwards [h.closed, small, (e.scale tendsto_natCast_atTop_atTop
      (inv_pos.mpr cp)).lower b hb] with n hc near he
    exact he.trans ((inv_mul_le_iff₀ cp).mpr (like _ hc.measurableSet near).2)
  · intro b hb
    filter_upwards [h.closed, small, (e.scale tendsto_natCast_atTop_atTop cp).upper b hb]
      with n hc near he
    exact (like _ hc.measurableSet near).1.trans he

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs
