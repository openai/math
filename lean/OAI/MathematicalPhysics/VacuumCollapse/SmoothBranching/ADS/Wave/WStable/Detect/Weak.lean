module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Detect.Shapes
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.DetectBelt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Semigroup
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Passing to a weak recurrence

ADS.
A pointwise inhomogeneous equation, even with infinitesimal errors
on the right, implies the recurrence on pairings of the previous
module.

Crucially we let neither the signal nor all derivatives of the transport
converge. To exploit iteration of the generator, we work entirely on
the test side, **replacing** transport coefficients by smoothly convergent
ones; small coefficient errors can be paid from a crude local growth
bound on the signal.

* `Echoes.recurs`: from the pointwise to the tested recurrence, as above.
* The rest sets up the belt model and signal. `sea`: nonexpansion on
  bounded belt coordinates, and all needed transport estimates.
* `Kit.echoes`: constructs the signal. The actual damping generator and
  instantaneous readings are used to define a discrete resolvent sum
  (`listen`) along contracting belt dynamics, up to an effective damping
  horizon. Apply the wire (change-of-coordinates) matrix to get `signal`.
  Taylor expansion of one damping step and the instantaneous reading and
  wiring assumptions give the pointwise recurrence. This method avoids
  convergence requirements on full resolvents or long trajectories.

Here the arrows of time follow radial transport into the past.
The step `skip` is the slow-time step divided by belt width. Thus as
damping generator in the recurrence we expect the physical one multiplied
by that width and then conjugated by the wire.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Detect

set_option autoImplicit false

@[expose] public section
noncomputable section
open Ultra.Extensions

section

open Ultra Filter MeasureTheory
open scoped ContDiff Topology

variable {δ η a y : Hy ℝ} {a₀ y₀ : ℝ} {f : Hy (ℝ → ℝ)} {f₀ : ℝ → ℝ}

/-- Scale η: signal small after multiplying by η, while coefficient
errors and step itself are much smaller than η. -/
structure Room (δ η : Hy ℝ) : Prop where
  nz : Ev (δ ≠ 0)
  room : Ev (η ≠ 0)
  small : Near (𝓝 0) η
  ratio : Near (𝓝 0) (δ / η)

theorem Room.tiny (h : Room δ η) : Near (𝓝 0) δ := by
  have H := h.ratio.mul h.small
  rw [mul_zero] at H
  apply H.congr
  filter_upwards [h.room] with _ hn using div_mul_cancel₀ _ hn

private theorem mean {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (y a : ℝ) {δ : ℝ} (hδ : δ ≠ 0) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, (f (y+δ*a)-f y) / δ = deriv f (y+δ*(a*t)) * a := by
  have hd (t : ℝ) : HasDerivAt (fun t => f (y+(δ*a)*t))
      (deriv f (y+(δ*a)*t)*(δ*a)) t :=
    (hf.differentiable (by simp) _).hasDerivAt.comp _
      (by simpa only [mul_one] using (((hasDerivAt_id' t).const_mul (δ*a)).const_add y))
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  rw [mul_one, mul_zero, add_zero, sub_zero, div_one, mul_assoc δ] at he
  refine ⟨_, Set.Ioo_subset_Icc_self ht, ?_⟩
  rw [div_eq_iff hδ, ← he, mul_assoc, mul_comm δ a]

private theorem between (hf : Flows f f₀) (h : Room δ η) (ha : Near (𝓝 a₀) a)
    (y : Hy ℝ) :
    ∃ (b : Hy ℝ) (b₀ : ℝ), Near (𝓝 b₀) b ∧
      Ev ((f (y+δ*a)-f y) / δ = deriv f (y+δ*b) * a) := by
  have he : Ev (∃ t ∈ Set.Icc (0:ℝ) 1,
      (f (y+δ*a)-f y) / δ = deriv f (y+δ*(a*t)) * a) := by
    filter_upwards [hf.smooth, h.nz] with _ hf hn using mean hf y a hn
  obtain ⟨t, ht⟩ := ev_exists.mp he
  obtain ⟨_, _, ht₀⟩ := isCompact_Icc.exists_near (ev_and.mp ht).1
  exact ⟨_, _, ha.mul ht₀, (ev_and.mp ht).2⟩

theorem Flows.slope (hf : Flows f f₀) (h : Room δ η)
    (hy : Near (𝓝 y₀) y) (ha : Near (𝓝 a₀) a) :
    Near (𝓝 (deriv f₀ y₀ * a₀)) ((f (y+δ*a)-f y) / δ) := by
  obtain ⟨b, _, hb, he⟩ := between hf h ha y
  have hc := hy.add (h.tiny.mul hb)
  rw [zero_mul, add_zero] at hc
  apply ((hf.diff.approaches.near hc).mul ha).congr
  filter_upwards [he] with _ he using he.symm

theorem Flows.step (hf : Flows f f₀) (h : Room δ η)
    (hy : Near (𝓝 y₀) y) (ha : Near (𝓝 a₀) a) :
    Near (𝓝 0) ((f (y+δ*a)-f y) / η) := by
  have hc := (hf.slope h hy ha).mul h.ratio
  rw [mul_zero] at hc
  apply hc.congr
  filter_upwards [h.nz] with _ hd
  rw [← mul_div_assoc, div_mul_cancel₀ _ hd]

theorem Flows.taylor (hf : Flows f f₀) (h : Room δ η)
    (hy : Near (𝓝 y₀) y) (ha : Near (𝓝 a₀) a) :
    Near (𝓝 0) (((f (y+δ*a)-f y) / δ - deriv f y * a) / η) := by
  obtain ⟨b, _, hb, he⟩ := between hf h ha y
  have hc := (hf.diff.step h hy hb).mul ha
  rw [zero_mul] at hc
  apply hc.congr
  filter_upwards [he] with _ he
  rw [he, div_mul_eq_mul_div, sub_mul]

/-- Equation uses the actual one-step shift `slide`, with amplitude
factor `1+δ*Q`. -/
def slide (δ : ℝ) (V : ℝ → ℝ) (y : ℝ) := y + δ * V y

def driftStep {E : Type} [SMul ℝ E] (δ : ℝ) (V Q : ℝ → ℝ) (s : ℝ → E) (y : ℝ) : E :=
  (1 + δ * Q y) • s (slide δ V y)

/-- Actual coefficients `V Q`, ideal `v q`. -/
structure Tracks (δ η : Hy ℝ) (V Q v q : Hy (ℝ → ℝ)) (v₀ : ℝ → ℝ) :
    Prop extends Drive v q v₀, Room δ η where
  smoothV : Ev (ContDiff ℝ ∞ V)
  val {y : Hy ℝ} {y₀ : ℝ} : Near (𝓝 y₀) y → Near (𝓝 0) ((V y - v y)/η)
  diff {y : Hy ℝ} {y₀ : ℝ} : Near (𝓝 y₀) y → Near (𝓝 0) ((deriv V y - deriv v y)/η)
  amp {y : Hy ℝ} {y₀ : ℝ} : Near (𝓝 y₀) y → Near (𝓝 0) ((Q y - q y)/η)

variable {V Q v q : Hy (ℝ → ℝ)} {v₀ : ℝ → ℝ}

theorem Room.near (h : Room δ η) {b : Hy ℝ} (ha : Near (𝓝 a₀) a)
    (hb : Near (𝓝 0) ((b-a)/η)) : Near (𝓝 a₀) b := by
  have he := (hb.mul h.small).add ha
  rw [mul_zero, zero_add] at he
  apply he.congr
  filter_upwards [h.room] with _ hn
  rw [div_mul_cancel₀ _ hn, sub_add_cancel]

namespace Tracks
variable (h : Tracks δ η V Q v q v₀)
include h

theorem nearV (hy : Near (𝓝 y₀) y) : Near (𝓝 (v₀ y₀)) (V y) :=
  h.near (h.drift.approaches.near hy) (h.val hy)

theorem nearDiff (hy : Near (𝓝 y₀) y) : Near (𝓝 (deriv v₀ y₀)) (deriv V y) :=
  h.near (h.drift.diff.approaches.near hy) (h.diff hy)

theorem nearQ (hy : Near (𝓝 y₀) y) : Near (𝓝 0) (Q y) :=
  h.near (h.fade.approaches.near hy) (h.amp hy)

theorem nearSlide (hy : Near (𝓝 y₀) y) : Near (𝓝 y₀) (slide δ V y) := by
  have hs := hy.add (h.tiny.mul (h.nearV hy))
  rw [zero_mul, add_zero] at hs
  exact hs

end Tracks

/-- Coefficient after pulling back a test plus δ times its ideal
turn, including the Jacobian. -/
def swept (δ : ℝ) (V f g : ℝ → ℝ) (y : ℝ) : ℝ :=
  (1 + δ*deriv V y) * (f (slide δ V y) + δ*g (slide δ V y))

private theorem swept_algebra (d e w dw p v dv q f df F G g : ℝ)
    (hd : d ≠ 0) (hg : g = f*q - (df*v + f*dv)) :
    ((F-f)/d - df*w)/e + df*((w-v)/e) + f*((dw-dv)/e) - f*((p-q)/e)
        + (G-g)/e + dw*((F-f)/e + d/e * G) =
      ((1+d*dw)*(F+d*G)-f*(1+d*p))/d/e := by
  rw [hg, div_eq_mul_inv _ d, div_eq_mul_inv _ d]
  linear_combination (-G-dw*F-d*dw*G+f*p)/e * mul_inv_cancel₀ hd

theorem Tracks.swept_error (h : Tracks δ η V Q v q v₀) (hf : Floats f f₀)
    (hy : Near (𝓝 y₀) y) :
    Near (𝓝 0) ((swept δ V f (turn v q f) y - f y * (1 + δ*Q y))/δ/η) := by
  have hw := h.nearV hy
  have hb := hf.flows.approaches.near hy
  have hd := hf.flows.diff.approaches.near hy
  have hg := (h.turns hf).flows
  have h1 := (hf.flows.taylor h.toRoom hy hw).add (hd.mul (h.val hy))
  have h2 := (h1.add (hb.mul (h.diff hy))).sub (hb.mul (h.amp hy))
  have h3 := (hf.flows.step h.toRoom hy hw).add
    (h.ratio.mul (hg.approaches.near (h.nearSlide hy)))
  have ht := (h2.add (hg.step h.toRoom hy hw)).add ((h.nearDiff hy).mul h3)
  simp only [mul_zero, zero_mul, add_zero, sub_zero] at ht
  apply ht.congr
  filter_upwards [hf.flows.smooth, h.drift.smooth, h.nz] with _ hf hv hd
  unfold swept
  apply swept_algebra _ _ _ _ _ _ _ _ _ _ _ _ _ hd
  rw [turn, Pi.sub_apply, Pi.mul_apply,
    deriv_mul (hf.differentiable (by simp) y) (hv.differentiable (by simp) y)]

open Matrix

variable {κ : Type} [Fintype κ]
variable {B : Hy (Matrix κ κ ℝ)} {s : Hy (ℝ → κ → ℝ)} {F : ℝ → κ → ℝ}

/-- Pointwise discrete recurrence with continuous limiting source `F`. -/
structure Echoes (δ η : Hy ℝ) (V Q : Hy (ℝ → ℝ))
    (B : Hy (Matrix κ κ ℝ)) (s : Hy (ℝ → κ → ℝ)) (F : ℝ → κ → ℝ) : Prop where
  cont : Ev (Continuous s)
  source : Continuous F
  bound {y : Hy ℝ} {y₀ : ℝ} : Near (𝓝 y₀) y → Near (𝓝 0) (η • s y)
  echo {y : Hy ℝ} {y₀ : ℝ} : Near (𝓝 y₀) y →
    Near (𝓝 (-F y₀)) (δ⁻¹ • (driftStep δ V Q s y - s y) - B *ᵥ s y)

/-- Pullback integrand for the weak recurrence. -/
def path (δ : ℝ) (V : ℝ → ℝ) (B : Matrix κ κ ℝ) (s : ℝ → κ → ℝ)
    (f g : ℝ → ℝ) (y : ℝ) :=
  δ⁻¹ • (swept δ V f g y • s (slide δ V y) - f y • s y) -
    B *ᵥ (f y • s y)

theorem slide_deriv {δ : ℝ} {V : ℝ → ℝ} (hv : ContDiff ℝ ∞ V) (y : ℝ) :
    HasDerivAt (slide δ V) (1 + δ*deriv V y) y :=
  (hasDerivAt_id' y).add ((hv.differentiable (by simp) y).hasDerivAt.const_mul δ)

theorem swept_cont (δ : ℝ) {V f g : ℝ → ℝ} (hv : ContDiff ℝ ∞ V)
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (swept δ V f g) :=
  (continuous_const.add (continuous_const.mul (contDiff_infty_iff_deriv.mp hv).2.continuous)).mul
    ((hf.add (continuous_const.mul hg)).comp
      (continuous_id'.add (continuous_const.mul hv.continuous)))

theorem Echoes.path_approaches (hs : Echoes δ η V Q B s F) (h : Tracks δ η V Q v q v₀)
    (hf : Floats f f₀) :
    Approaches (path δ V B s f (turn v q f)) (fun y => -(f₀ y • F y)) where
  cont := by
    filter_upwards [h.smoothV, hs.cont, hf.flows.approaches.cont,
      (h.turns hf).flows.approaches.cont] with _ hv hs hf hg
    have hc : Continuous (slide δ V) :=
      continuous_id'.add (continuous_const.mul hv.continuous)
    have hu := hf.smul hs
    exact ((continuous_const (y := δ⁻¹)).smul (((swept_cont δ hv hf hg).smul (hs.comp hc)).sub hu)).sub
      ((continuous_const (y := B)).matrix_mulVec hu)
  cont₀ := (hf.flows.approaches.cont₀.smul hs.source).neg
  near hy := by
    have h1 := (h.swept_error hf hy).smul (hs.bound (h.nearSlide hy))
    have h2 := h1.add ((hf.flows.approaches.near hy).smul (hs.echo hy))
    rw [smul_zero, smul_neg, zero_add] at h2
    apply h2.congr
    filter_upwards [h.room] with _ hn
    rw [smul_smul, div_mul_cancel₀ _ hn, path, driftStep, mulVec_smul]
    module

theorem test_on {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ} {r a b : ℝ} (s : ℝ → E) (hw : ∀ y, r < |y| → f y = 0)
    (ha : a ≤ -r) (hb : r ≤ b) :
    ∫ y in Set.Icc a b, f y • s y = sound s f := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  have h : r < |y| := lt_of_not_ge fun h =>
    hy ⟨ha.trans (abs_le.mp h).1, (abs_le.mp h).2.trans hb⟩
  rw [hw _ h, zero_smul]

theorem swept_integrate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {δ : ℝ} {V f g : ℝ → ℝ} {s : ℝ → E}
    (hv : ContDiff ℝ ∞ V) (hs : Continuous s)
    (hf : Continuous f) (hg : Continuous g) {r a b : ℝ} (hr : -r ≤ r)
    (hw : ∀ y, r < |y| → f y = 0) (hw' : ∀ y, r < |y| → g y = 0)
    (hab : a ≤ b) (ha : slide δ V a ≤ -r) (hb : r ≤ slide δ V b) :
    ∫ y in Set.Icc a b, swept δ V f g y • s (slide δ V y) =
      sound s f + δ • sound s g := by

  let k y := (f y + δ * g y) • s y
  have hc : Continuous k := (hf.add (continuous_const.mul hg)).smul hs
  have hfg : ∫ y in Set.Icc (slide δ V a) (slide δ V b), k y =
      sound s f + δ • sound s g := by
    simp_rw [k, add_smul, mul_smul]
    rw [integral_add, integral_smul, test_on _ hw ha hb, test_on _ hw' ha hb]
    · exact (hf.smul hs).continuousOn.integrableOn_compact isCompact_Icc
    · exact (continuous_const.smul (hg.smul hs)).continuousOn.integrableOn_compact isCompact_Icc
  have hd : Continuous (fun y => 1 + δ*deriv V y) :=
    continuous_const.add (continuous_const.mul (contDiff_infty_iff_deriv.mp hv).2.continuous)
  simp_rw [swept, mul_smul]
  rw [← hfg, integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hab,
      ← intervalIntegral.integral_of_le (ha.trans (hr.trans hb))]
  exact intervalIntegral.integral_deriv_smul_comp (fun y _ => slide_deriv hv y)
    hd.continuousOn hc

theorem path_integrate
    {δ : ℝ} {V f g : ℝ → ℝ} (B : Matrix κ κ ℝ) {s : ℝ → κ → ℝ}
    (hδ : δ ≠ 0) (hv : ContDiff ℝ ∞ V) (hs : Continuous s)
    (hf : Continuous f) (hg : Continuous g) {r a b : ℝ} (hr : -r ≤ r)
    (hw : ∀ y, r < |y| → f y = 0) (hw' : ∀ y, r < |y| → g y = 0)
    (ha : a ≤ -r) (hb : r ≤ b) (ha' : slide δ V a ≤ -r) (hb' : r ≤ slide δ V b) :
    ∫ y in Set.Icc a b, path δ V B s f g y =
      sound s g - B *ᵥ sound s f := by
  classical
  have hi : Integrable (fun y => f y • s y) (volume.restrict (Set.Icc a b)) :=
    (hf.smul hs).continuousOn.integrableOn_compact isCompact_Icc
  have hc : Continuous (slide δ V) :=
    continuous_id'.add (continuous_const.mul hv.continuous)
  have hj : Integrable (fun y => swept δ V f g y • s (slide δ V y))
      (volume.restrict (Set.Icc a b)) :=
    ((swept_cont _ hv hf hg).smul (hs.comp hc)).continuousOn.integrableOn_compact isCompact_Icc
  let L := (toLin' B).toContinuousLinearMap
  have he : ∫ y in Set.Icc a b, B *ᵥ (f y • s y) =
      B *ᵥ (∫ y in Set.Icc a b, f y • s y) :=
    L.integral_comp_comm hi
  unfold path
  rw [integral_sub, he, integral_smul, integral_sub hj hi, test_on _ hw ha hb,
      swept_integrate hv hs hf hg hr hw hw' (ha.trans (hr.trans hb)) ha' hb',
      add_sub_cancel_left, inv_smul_smul₀ hδ]
  · exact (hj.sub hi).smul δ⁻¹
  · exact L.integrable_comp hi

theorem Echoes.recurs (hs : Echoes δ η V Q B s F) (h : Tracks δ η V Q v q v₀) :
    Recurs v q B F s := by
  refine ⟨hs.cont, fun f f₀ hf => ?_⟩
  obtain ⟨r, hr, hw, hw₀⟩ := hf.carrier
  obtain ⟨a, ha⟩ := exists_lt (-r)
  obtain ⟨b, hb⟩ := exists_gt r
  have ht := (hs.path_approaches h hf).integrate (s := Set.Icc a b) isCompact_Icc
  rw [integral_neg, test_on _ hw₀ ha.le hb.le] at ht
  apply ht.congr
  filter_upwards [h.nz, h.smoothV, hs.cont, hf.flows.approaches.cont,
    (h.turns hf).flows.approaches.cont, hw,
    (h.nearSlide (.const a)).ev_lt (.const _) ha,
    (Near.const _).ev_lt (h.nearSlide (.const b)) hb]
    with _ hd hv hs hf hg hw ha' hb'
  exact path_integrate _ hd hv hs hf hg ((neg_nonpos.mpr hr.le).trans hr.le)
    hw (turn_out _ _ hw) ha.le hb.le ha'.le hb'.le

end

open scoped Extensions.Matrix Ultra.Auction

open Ultra Years WGeo Matrix Filter
open scoped ContDiff Topology Real InnerProductSpace
open scoped FastInstances FastInstances.Normed FastInstances.Euclidean
sb_fix_matrix

theorem tiny {E : Type*} [SeminormedAddCommGroup E] {x : Hy E} (h : ‖x‖ ≺ 1) :
    Near (𝓝 0) x :=
  tendsto_zero_iff_norm_tendsto_zero.mpr (near_zero_iff.mpr h)

variable [Request] [Design]

section
variable [Moment]

/-- Convenient slot budgets; `slack` grows and `dust` shrinks. -/
abbrev slack (u : ℚ) : ℝ := d ^ (-(c u : ℝ))
abbrev dust (u : ℚ) : ℝ := d ^ (c u : ℝ)

/-- Step in slow time. -/
abbrev tick [Tempo] : ℝ := 2*π*sigma

variable [Tempo]

/-- Step in scaled belt time. -/
def skip : ℝ := tick / belt

/-- Signal horizon. -/
def span : ℕ := ⌈listenLo⌉₊

end

attribute [local price_def] skip belt

section Timing
variable [Block] [Pace]

def Speed : Prop :=
  Ev (M ^ (1.001 : ℝ) ≤ sigma ∧ sigma ≤ M ^ (0.999 : ℝ))

namespace Speed
variable (h : Speed)
include h
attribute [local price_def] Speed span

theorem slow_pos : Ev (0 < sigma) := by price [h]
theorem tick_pos : Ev (0 < tick) := by price [h, Real.pi_pos]
theorem skip_pos : Ev (0 < skip) := by price [h, Real.pi_pos]
theorem span_large : Ev (10 ≤ span) := by
  simp only [span, listenLo, Real.log_inv]
  price [h]
theorem span_bound : Ev ((span : ℝ) ≤ M ^ (-1.002 : ℝ)) := by price [h]

theorem total : Ev (skip * span ≤ slack 40) := by
  price [h, Real.pi_pos]

theorem room : Room skip (dust 70) where
  nz := h.skip_pos.mono fun hp => hp.ne'
  room := by price []
  small := near_zero_iff.mpr (by price [])
  ratio := near_zero_iff.mpr (by price [h])

end Speed
end Timing

section Slides

variable [Moment]
variable {f : Current}

theorem drift_smooth (h : f.Base) : ContDiff ℝ ∞ (drift f) :=
  let ha : ContDiff ℝ ∞ (fun y : ℝ => belt * y) := contDiff_const.mul contDiff_id
  ((contDiff_const.sub (ha.pow 2)).mul (h.smooth_u.comp ha)).neg

variable [Tempo]

def glide (f : Current) : ℝ → ℝ := slide skip (drift f)
def factor (f : Current) (y : ℝ) : ℝ := 1 + skip * fade f y

theorem glide_cont (h : f.Base) : Continuous (glide f) :=
  continuous_id'.add (continuous_const.mul (drift_smooth h).continuous)
theorem factor_cont (h : f.Base) : Continuous (factor f) :=
  continuous_const.add (continuous_const.mul (continuous_const.mul
    (h.smooth_r.continuous.comp (continuous_const.mul continuous_id'))))

/-- Nonexpansion on a scaled latitude interval. -/
structure Calm (f : Current) (r : ℝ) : Prop where
  base : f.Base
  derivative {y} : |y| ≤ r → |1 + skip * deriv (drift f) y| ≤ 1
  damping {y} : |y| ≤ r → |factor f y| ≤ 1

variable {r x y : ℝ}

theorem Calm.lip (h : Calm f r) (hx : |x| ≤ r) (hy : |y| ≤ r) :
    |glide f x - glide f y| ≤ |x-y| := by
  have H := (convex_Icc (-r) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := glide f) (fun z _ => (slide_deriv (drift_smooth h.base) z).hasDerivWithinAt)
    (fun _ hz => h.derivative (abs_le.mpr hz)) (abs_le.mp hy) (abs_le.mp hx)
  rwa [one_mul] at H

theorem Calm.safe (h : Calm f r) (hy : |y| ≤ r) : |glide f y| ≤ r := by
  have hz : |(0:ℝ)| ≤ r := by simpa using (abs_nonneg _).trans hy
  have H := h.lip hy hz
  have he : glide f 0 = 0 := by
    simp [glide, slide, drift, Current.v, h.base.odd_u.map_zero]
  rw [he, sub_zero, sub_zero] at H
  exact H.trans hy

def route (f : Current) (j : ℕ) := (glide f)^[j]

def load (f : Current) (j : ℕ) (y : ℝ) :=
  ∏ k ∈ Finset.range j, factor f (route f k y)

theorem route_cont (h : f.Base) (j : ℕ) : Continuous (route f j) :=
  (glide_cont h).iterate j

theorem load_cont (h : f.Base) (j : ℕ) : Continuous (load f j) :=
  continuous_finsetProd _ fun k _ => (factor_cont h).comp (route_cont h k)

theorem route_push (f : Current) (j : ℕ) (y : ℝ) :
    route f (j+1) y = glide f (route f j y) :=
  Function.iterate_succ_apply' _ _ _

theorem load_push (f : Current) (j : ℕ) (y : ℝ) :
    load f (j+1) y = load f j y * factor f (route f j y) := by
  rw [load, Finset.prod_range_succ, load]

theorem load_peel (f : Current) (j : ℕ) (y : ℝ) :
    load f (j+1) y = factor f y * load f j (glide f y) := by
  rw [load, Finset.prod_range_succ', mul_comm]
  rfl

theorem Calm.route_safe (h : Calm f r) (hy : |y| ≤ r) (j : ℕ) :
    |route f j y| ≤ r := by
  induction j with
  | zero => exact hy
  | succ j ih => rw [route_push]; exact h.safe ih

theorem Calm.load_safe (h : Calm f r) (hy : |y| ≤ r) (j : ℕ) :
    |load f j y| ≤ 1 := by
  induction j with
  | zero => simp [load]
  | succ j ih =>
    rw [load_push, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ih).trans (h.damping (h.route_safe hy _))

end Slides

section LawOfMotion

variable [Block]

private theorem error_tiny {a b : Hy ℝ} (h : Ev (|b - a| ≤ dust 75)) :
    Near (𝓝 0) ((a - b) / dust 70) := by
  have g : Ev (|a - b| ≤ dust 75) := h.mono fun h => (abs_sub_comm _ _).le.trans h
  exact near_zero_iff.mpr (by price [g])

theorem near_belt : Near (𝓝 0) belt :=
  near_zero_iff.mpr (by price [])

theorem local_band {y : Hy ℝ} {y₀ : ℝ} (hy : Near (𝓝 y₀) y) :
    Near (𝓝 0) (belt * y) := by
  simpa only [zero_mul] using near_belt.mul hy

variable [Pace] [Rudder]

structure Quiet : Prop where
  speed : Speed
  calm (r : ℝ) : Ev (Calm Rudder.now r)

theorem Quiet.base (h : Quiet) : Ev Rudder.now.Base :=
  (h.calm 0).mono fun c => c.base

abbrev Guided :=
  Tracks skip (dust 70) (drift Rudder.now) (fade Rudder.now)

variable {v q : Hy (ℝ → ℝ)} {v₀ : ℝ → ℝ}
variable [RudderOK]

theorem BeltFits.guided (h : BeltFits v q v₀) (hd : DriftTail v₀)
    (speed : Speed) : Guided v q v₀ where
  toRoom := speed.room
  drift := ⟨h.smoothV, hd.smooth, fun j => h.vel j _ _⟩
  fade := ⟨h.smoothQ, contDiff_const, fun j _ _ hy => by
    simpa using h.damping j _ _ hy⟩
  odd := h.oddV
  even := h.evenQ
  odd₀ := hd.odd
  smoothV := RudderOK.base.mono fun hb => drift_smooth hb
  val hy := error_tiny ((h.near _ _ hy).mono fun g => g.1)
  diff hy := error_tiny ((h.near _ _ hy).mono fun g => g.2.1)
  amp hy := error_tiny ((h.near _ _ hy).mono fun g => g.2.2)

omit [Pace] in
theorem fade_nonpos {y : Hy ℝ} {y₀ : ℝ} (hy : Near (𝓝 y₀) y) :
    Ev (fade Rudder.now y ≤ 0) := by
  have he := local_band hy
  filter_upwards [RudderOK.base, he.open (isOpen_lt (continuous_id'.abs)
    (continuous_const (y := (1:ℝ)))) (by simp)] with _ hb he
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr belt_pos.le)
    (le_trans (by norm_num) (hb.energy _ (le_of_lt he)))

variable [Book] [BeltLaw]

theorem sea (h : Speed) : Quiet ∧ ∃ v q v₀, DriftTail v₀ ∧ Guided v q v₀ := by
  obtain ⟨a, v, q, ha, hf⟩ := BeltLaw.ideal
  have hd := current_waves book_good.width_pos _ ha
  have hg := hf.guided hd h
  refine ⟨⟨h, fun r => ?_⟩, _, _, _, hd, hg⟩
  have main {b : Hy ℝ} {b₀ : ℝ} (hb : Near (𝓝 b₀) b) (hs : Ev (b ≤ 0)) :
      Ev (|1 + skip*b| ≤ 1) := by
    have hn := (Near.const 1).add (hg.tiny.mul hb)
    filter_upwards [hn.ev_pos (by simp), hs, h.skip_pos] with _ hn hs hp
    rw [abs_of_pos hn]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hp.le hs)
  have both : Ev (∀ y, |y| ≤ r →
      |1 + skip * deriv (drift Rudder.now) y| ≤ 1 ∧ |factor Rudder.now y| ≤ 1) := by
    refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
    obtain ⟨y₀, _, hn⟩ := isCompact_Icc.exists_near (hy.mono fun h => abs_le.mp h)
    exact ev_and.mpr ⟨main (hg.nearDiff hn) (BeltLaw.slope _ _ hn),
      main (hg.nearQ hn) (fade_nonpos hn)⟩
  filter_upwards [both, RudderOK.base] with _ b hb
  exact ⟨hb, fun hy => (b _ hy).1, fun hy => (b _ hy).2⟩

end LawOfMotion

attribute [local price_def] Speed

section Tail

def rate [Tempo] (j : ℕ) := Real.exp (-sigma * j)

omit [Request] [Design] in
theorem rate_tail [Tempo] (m n : ℕ) :
    sigma * (∑ j ∈ Finset.Ico m n, rate j) ≤ Real.exp sigma * rate m := by
  rcases le_total n m with h|h
  · rw [Finset.Ico_eq_empty_of_le h, Finset.sum_empty, mul_zero]
    exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  rw [Finset.mul_sum]
  let f (j : ℕ) := Real.exp sigma * rate j
  have step (j : ℕ) : sigma * rate j ≤ f j - f (j+1) := by
    have he : f (j+1) = rate j := by
      dsimp only [f, rate]
      rw [← Real.exp_add, Nat.cast_add, Nat.cast_one]
      congr 1; ring
    rw [he, le_sub_iff_add_le]
    simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right
      (Real.add_one_le_exp sigma) (show 0 ≤ rate j from (Real.exp_pos _).le)
  apply (Finset.sum_le_sum (fun j _ => step j)).trans
  rw [Finset.sum_Ico_eq_sub _ h, Finset.sum_range_sub', Finset.sum_range_sub',
    sub_sub_sub_cancel_left]
  exact sub_le_self _ (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)

variable [Block] [Pace]

theorem Speed.rate_span (h : Speed) : Ev (rate span ≤ dust 196) := by
  filter_upwards [h.slow_pos] with _ hs
  have hv := (div_le_iff₀ hs).mp (Nat.le_ceil listenLo)
  rw [Real.log_inv] at hv
  rw [rate, dust, Real.rpow_def_of_pos d_pos, Real.exp_le_exp]
  unfold span
  linear_combination hv

theorem Speed.reserve (h : Speed) :
    Ev (∀ n, skip * (∑ j ∈ Finset.Ico span n, rate j) ≤ dust 100) := by
  have he : Ev (sigma ≤ 1) := by price [h]
  have he' : Ev (Real.exp sigma ≤ Real.exp 1) := he.mono fun h => Real.exp_le_exp.mpr h
  refine ev_forall.mpr fun n => ?_
  have hb : Ev (sigma * (∑ j ∈ Finset.Ico span n, rate j) ≤ Real.exp sigma * rate span) :=
    Ev.of_forall (rate_tail span n)
  price [h.slow_pos, hb, h.rate_span, he', Real.pi_pos]

end Tail

section Discount

variable [Dial]

abbrev Engine := Dial.V →L[ℝ] Dial.V
abbrev Wire := Dial.V →L[ℝ] Coords

def Positive (A : Engine) : Prop := ∀ x, 0.8 * ‖x‖^2 ≤ ⟪x, A x⟫_ℝ

omit [Request] [Design]
section

variable [Tempo]

def cut (A : Engine) (j : ℕ) : Engine := damping A (tick * j)

variable {A : Engine} (hp : Positive A) (hs : 0 < sigma)
include hp hs

theorem cut_bound (j : ℕ) (x : Dial.V) : ‖cut A j x‖ ≤ rate j * ‖x‖ := by
  unfold cut
  exact (damping_bound hp (by unfold tick; positivity) _).trans <|
    mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        unfold tick
        rw [← mul_assoc, ← neg_one_mul sigma]
        exact mul_le_mul_of_nonneg_right (by linarith only [Real.two_le_pi]) hs.le))
      (norm_nonneg _)

theorem cut_nonexp (j : ℕ) (x : Dial.V) : ‖cut A j x‖ ≤ ‖x‖ :=
  (cut_bound hp hs j x).trans <| mul_le_of_le_one_left (norm_nonneg _) <|
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hs.le) (Nat.cast_nonneg _))

end
end Discount

variable [Dial]

section

variable [Moment] [Tempo]

def note (A : Engine) (f : Current) (b : ℝ → Dial.V) (j : ℕ) (y : ℝ) : Dial.V :=
  cut A j (load f j y • b (route f j y))

def listen (A : Engine) (f : Current) (b : ℝ → Dial.V) (y : ℝ) : Dial.V :=
  skip • ∑ j ∈ Finset.range span, note A f b j y

def signal (A : Engine) (f : Current) (b : ℝ → Dial.V) (U : Wire) (y : ℝ) : Coords :=
  U (listen A f b y)

variable (A : Engine) (f : Current) (b : ℝ → Dial.V)

theorem listen_cont (hf : f.Base) (hb : Continuous b) : Continuous (listen A f b) :=
  (continuous_const (y := skip)).smul (continuous_finsetSum (Finset.range span) fun j _ =>
    (cut A j).continuous.comp ((load_cont hf j).smul (hb.comp (route_cont hf j))))

theorem note_zero (y : ℝ) : note A f b 0 y = b y := by
  rw [note, load, Finset.range_zero, Finset.prod_empty, one_smul, cut, Nat.cast_zero,
    mul_zero, damping_zero]
  rfl

theorem note_succ (j : ℕ) (y : ℝ) :
    note A f b (j+1) y =
      damping A tick (factor f y • note A f b j (glide f y)) := by
  rw [note, load_peel, mul_smul, cut, Nat.cast_add, Nat.cast_one, mul_add, mul_one,
    add_comm _ tick, damping_add, mul_apply_eq_comp, map_smul (damping A _)]
  rfl

def reply (y : ℝ) : Dial.V := factor f y • listen A f b (glide f y)

theorem advance (y : ℝ) :
    damping A tick (reply A f b y) - listen A f b y =
      skip • (note A f b span y - b y) := by
  rw [reply, listen, smul_comm, map_smul, Finset.smul_sum (r := factor f y),
    map_sum, listen, ← smul_sub, ← Finset.sum_sub_distrib]
  simp_rw [← note_succ]
  rw [Finset.sum_range_sub (fun j => note A f b j y), note_zero]

def recoil (A : Engine) (x : Dial.V) :=
  skip⁻¹ • (x - damping A tick x - tick • A x)

theorem shift (h : skip ≠ 0) (y : ℝ) :
    skip⁻¹ • (reply A f b y - listen A f b y) =
      recoil A (reply A f b y) + (note A f b span y - b y) + belt • A (reply A f b y) := by
  have he : skip⁻¹ • (damping A tick (reply A f b y) - listen A f b y) =
      note A f b span y - b y := by rw [advance, inv_smul_smul₀ h]
  have ht : skip⁻¹ * tick = belt := by
    rw [inv_mul_eq_iff_eq_mul₀ h, skip, div_mul_cancel₀ _ belt_pos.ne']
  rw [← he, recoil, ← ht]
  module

variable {A f b} {r y C : ℝ}

theorem note_bound (hp : Positive A) (hs : 0 < sigma)
    (hc : Calm f r) (hy : |y| ≤ r) (hb : ∀ y, ‖b y‖ ≤ C) (j : ℕ) :
    ‖note A f b j y‖ ≤ rate j * C := by
  apply (cut_bound hp hs j _).trans
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hc.load_safe hy j)).trans (hb _)

theorem note_budget (hp : Positive A) (hs : 0 < sigma)
    (hc : Calm f r) (hy : |y| ≤ r) (hb : ∀ y, ‖b y‖ ≤ C) (j : ℕ) :
    ‖note A f b j y‖ ≤ C := by
  apply (cut_nonexp hp hs j _).trans
  rw [norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hc.load_safe hy j)).trans (hb _)

theorem listen_bound (hp : Positive A) (hs : 0 < sigma)
    (hc : Calm f r) (hy : |y| ≤ r) (hb : ∀ y, ‖b y‖ ≤ C) :
    ‖listen A f b y‖ ≤ |skip| * span * C := by
  rw [listen, norm_smul, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
    norm_sum_le_of_le (Finset.range span)
      (fun j _ => note_budget hp hs hc hy hb j)

end

section Recurrence

abbrev Device := Matrix (Fin Dial.size) (Fin Dial.size) ℝ
abbrev Source := ℝ → Coords
abbrev Song := ℝ → Dial.V

variable [Block]

/-- Instantaneous and discount-generator hypotheses for signal construction. -/
structure Kit (A : Hy Engine) (b : Hy Song) (U : Hy Wire)
    (B : Hy Device) (B₀ : Device) (F : Source) : Prop where
  positive : Ev (Positive A)
  engine : Ev (‖A‖ ≤ slack 63)
  wire : Ev (‖U‖ ≤ slack 61)
  wireup (x : Hy Dial.V) : Ev (‖x‖ ≤ slack 65) →
    Near (𝓝 0) (U (belt • A x) - B *ᵥ U x)
  limit : Near (𝓝 B₀) B
  cont : Ev (Continuous b)
  song : Ev (∀ y, ‖b y‖ ≤ slack 61)
  contF : Continuous F
  source {y : Hy ℝ} {y₀ : ℝ} : Near (𝓝 y₀) y → Near (𝓝 (F y₀)) (U (b y))

variable {A : Hy Engine} {b : Hy Song} {U : Hy Wire} {B : Hy Device} {B₀ : Device}
variable {F : Source} {y : Hy ℝ} {y₀ : ℝ}

namespace Kit

variable (k : Kit A b U B B₀ F)
include k

theorem on_wire (x : Hy Dial.V) : Ev (‖U x‖ ≤ slack 61 * ‖x‖) :=
  k.wire.mono fun h => (U.le_opNorm _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

variable [Pace]

theorem recoil_tiny (h : Speed) (x : Hy Dial.V) (hx : Ev (‖x‖ ≤ slack 65)) :
    Near (𝓝 0) (U (recoil A x)) := by
  have hm : Ev (‖recoil A x‖ ≤ ‖skip⁻¹‖ * (‖A‖ * (‖A‖ * ‖x‖ * tick) * tick)) := by
    filter_upwards [h.tick_pos, k.positive] with _ ht hp
    rw [recoil, norm_smul]
    exact mul_le_mul_of_nonneg_left
      (damping_quad hp (by norm_num) ht.le x) (norm_nonneg _)
  exact tiny (by price [h, Real.pi_pos, hx, hm, k.engine, k.on_wire (recoil A x)])

variable [Rudder] (q : Quiet)
include q

theorem bounds (hy : Near (𝓝 y₀) y) :
    Ev (‖listen A Rudder.now b y‖ ≤ slack 65 ∧
      ‖reply A Rudder.now b y‖ ≤ slack 65) := by
  obtain ⟨r, _, hr⟩ := hy.bounded
  have hb : Ev (|skip| * span * slack 61 ≤ slack 65) := by
    price [q.speed.skip_pos, q.speed.total]
  filter_upwards [q.speed.slow_pos, q.calm r, hr, k.positive, k.song, hb]
    with _ hs hc hy hp hsong hb
  refine ⟨(listen_bound hp hs hc hy.le hsong).trans hb, ?_⟩
  rw [reply, norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hc.damping hy.le)).trans
    ((listen_bound hp hs hc (hc.safe hy.le) hsong).trans hb)

theorem tail (hy : Near (𝓝 y₀) y) : Near (𝓝 0) (U (note A Rudder.now b span y)) := by
  obtain ⟨r, _, hr⟩ := hy.bounded
  have hb : Ev (‖note A Rudder.now b span y‖ ≤ rate span * slack 61) := by
    filter_upwards [q.speed.slow_pos, q.calm r, hr, k.positive, k.song]
      with _ hs hc hy hp hsong using note_bound hp hs hc hy.le hsong span
  exact tiny (by price [k.on_wire (note A Rudder.now b span y), hb, q.speed.rate_span])

omit [Request] [Design] [Block] [Pace] [Rudder] k q in
private theorem stable_shift {t : Hy ℝ} {x z : Hy Coords} {g : Coords}
    (hb : Near (𝓝 B₀) B)
    (hz : Near (𝓝 0) (t • z)) (ht : Near (𝓝 0) t) (hne : Ev (t ≠ 0))
    (h : Near (𝓝 g) (t⁻¹ • (z-x) - B *ᵥ z)) :
    Near (𝓝 g) (t⁻¹ • (z-x) - B *ᵥ x) := by
  have mat {w : Hy Coords} (hw : Near (𝓝 0) w) : Near (𝓝 0) (B *ᵥ w) := by
    rw [← mulVec_zero B₀]
    exact (hb.prodMk hw).map_nhds
      (continuous_fst.matrix_mulVec continuous_snd).continuousAt
  have h1 := (ht.smul h).add (mat hz)
  rw [zero_smul, add_zero] at h1
  have h2 : Near (𝓝 0) (z-x) := h1.congr <| hne.mono fun ne => by
    rw [smul_sub, smul_inv_smul₀ ne, mulVec_smul, sub_add_cancel]
  have h3 := h.add (mat h2)
  rw [add_zero] at h3
  apply h3.congr
  filter_upwards with _
  rw [mulVec_sub, ← add_sub_assoc, sub_add_cancel]

omit [Rudder] [Pace] q in
private theorem room_wire (x : Hy Dial.V) (hx : Ev (‖x‖ ≤ slack 65)) :
    Near (𝓝 0) (dust 70 • U x) := by
  apply tiny
  simp only [norm_smul]
  price [hx, k.on_wire x]

theorem echoes : Echoes skip (dust 70) (drift Rudder.now) (fade Rudder.now)
    B (signal A Rudder.now b U) F where
  cont := by
    filter_upwards [q.base, k.cont] with _ hf hb
    exact U.continuous.comp (listen_cont A _ _ hf hb)
  source := k.contF
  bound hy := k.room_wire _ (ev_and.mp (k.bounds q hy)).1
  echo {y} {y₀} hy := by
    let x : Hy Dial.V := reply A Rudder.now b y
    have hx := (ev_and.mp (k.bounds q hy)).2
    have hd := k.wireup x hx
    have h := ((k.recoil_tiny q.speed x hx).add ((k.tail q hy).sub (k.source hy))).add hd
    rw [zero_sub, zero_add, add_zero] at h
    have first : Near (𝓝 (-F y₀)) (skip⁻¹ • (U x - signal A Rudder.now b U y) - B *ᵥ U x) :=
      h.congr <| q.speed.room.nz.mono fun hn => by
        unfold signal x
        rw [← add_sub_assoc _ (U (belt • A _)), ← map_sub, ← map_add, ← map_add,
          ← shift _ _ _ hn, map_smul, map_sub]
    have hi := q.speed.room.ratio.smul (k.room_wire x hx)
    rw [smul_zero] at hi
    have hz : Near (𝓝 0) (skip • U x) := hi.congr <| q.speed.room.room.mono fun hn => by
      rw [smul_smul, div_mul_cancel₀ _ hn]
    apply (stable_shift k.limit hz q.speed.room.tiny q.speed.room.nz first).congr
    filter_upwards with _
    rw [show U x = factor Rudder.now y • signal A Rudder.now b U (glide Rudder.now y)
      from map_smul U _ _]
    rfl

end Kit

end Recurrence

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Detect
