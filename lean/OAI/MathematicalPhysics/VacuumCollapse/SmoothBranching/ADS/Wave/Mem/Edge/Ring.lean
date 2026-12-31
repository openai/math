module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Edge.Scroll
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.WaveCircleMode

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore

/-!
# The ring expansion

Price estimates for Fourier modes of angular scrolls (pulses), with
explicit main terms. See `Sheet.high`, `Sheet.save`, `Sheet.low`:

* The periodic `pulse v R` integrates log|2 sin(t/2) + v y| against R(t,y),
  for a small parameter v and mild-amplitude R. Take mode k.
* At very large |k| this has a Poisson-wave main term on R(0, ·).
  With smallness in R near angle 0 we get the improved estimate `save`.
* At mild k, if R has extra moment cancellations, the leading contribution
  instead pairs R(0, ·) with an absolute value.

On the frequency side the pulse involves a superposition of Jensen kernel
coefficients at k-j, against the jth harmonic of a periodic amplitude.
We first have scalar expansion lemmas for these coefficients, then exploit
the amplitude's exact mild-band synthesis formula. The application is to
both the singular scroll on a determinant and the small-mixer singular
scroll, for like or crossing rays.

## Expanding the Jensen coefficients

The small z here is the perturbation of 1 in the Jensen kernel.
At high (signed) k we interpolate in k and exploit analyticity on a large
disc: the linear expansion at k of the unregularized coefficients
has a third-order error (in inverse frequency).
At low k we need the cusp term and separation off of an affine part.
These assertions concern scalar values, not liftability, since the actual
integrands will use a positively regularized kernel.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Edge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

@[expose] public section

open ZoomCalc Pack Set
open scoped ComplexConjugate

variable [Zoom]

open WGeo

section
variable {p q ζ : ℝ} {k : K} {z w : KC}

/-! ## Elementary exp tools -/

theorem exp_price_disc (hw : w.re ≤ 0) (z) (hz : z ∈ disc 0 w) : Price 0 z.exp := by
  have h := (mem_disc.mp hz).re
  rw [KC.sub_re] at h
  have h1 : z.re ≤ K.real 1 := by
    rw [map_one]
    refine (show z.re ≤ z.re - w.re from le_sub_iff_add_le.mpr
      (add_le_of_nonpos_right hw)).trans ((le_abs_self _).trans ?_)
    simpa only [abs_one] using (h.abs_lt ExactPrice.one.low).le
  have ho := (ExpOK.real 1).of_le h1
  rw [← price_norm_iff, KC.abs_exp ho]
  exact (Price.real (Real.exp 1)).of_le (K.exp_nonneg ho)
    ((K.exp_le_exp (ExpOK.real 1) h1).trans_eq (K.exp_real 1))

section

variable [ElemTheory] [ArcTheory]

theorem taylor_exp (hp : 0 < p) (hz : Price p z) :
    Price (2*p) (z.exp - (1+z)) := by
  have ho : ExpOK (0:KC).re := by simp
  have h : z ∈ disc 0 0 := mem_disc.mpr (by simpa using hz.high hp)
  have e := (hol_cexp ho).price_sub_difZ_disc (exp_price_disc (by simp)) h
    (q := p) (by simpa using hz)
  rwa [(hasDifZ_cexp ho _).difZ, KC.exp_zero, one_mul, sub_zero, sub_zero,
    sub_sub, zero_add] at e

theorem exp_error (hp : 0 < p) (hw : w.re ≤ 0) (hd : Price p (z-w)) :
    Price p (z.exp - w.exp) := by
  simpa using (hol_cexp (ExpOK.zero.of_le hw)).price_sub_disc (exp_price_disc hw)
    (mem_disc.mpr (hd.high hp)) mem_disc_self hd

/-- Local exponent coordinates with quadratic error. -/
theorem log_coords (hp : 0 < p) (hz : Price p z) :
    ∃ w : KC, w.exp = 1+z ∧ Price p w ∧ Price (2*p) (w-z) := by
  let u : KC := 1+z
  have hu : Price p (u-1) := (add_sub_cancel_left (1:KC) z).symm ▸ hz
  have he := ExactPrice.one.add (hz.high hp)
  have hab : Price p (u.abs - 1) := by
    have b (x : KC) (hx : x ∈ disc 0 1) : Price 0 x.abs := by
      have h := (mem_disc.mp hx).price.add Price.one
      rw [sub_add_cancel] at h
      exact h.norm
    simpa using (hol_norm ExactPrice.one.low).price_sub_disc b
      (mem_disc.mpr (hu.high hp)) mem_disc_self hu
  have hl : Price p u.abs.log := by
    simpa using (hol_log ExactPrice.one.low).price_sub_disc (fun x _ => Price.log x)
      (mem_disc.mpr (hab.high hp)) mem_disc_self hab
  obtain ⟨x,hx,xe⟩ := u.exists_phase_Ico
  have hph : Price p (KC.phase x - u) := by
    have h := hab.ofK.mul (Price.phase x)
    rw [KC.ofK_sub, KC.ofK_one, sub_mul, xe, one_mul, add_zero] at h
    exact h.sub_symm
  have px := price_wrapAngle_iff.mpr (hph.sub_trans hu)
  rw [wrapAngle_eq_self hx] at px
  let w : KC := .mk u.abs.log x
  have hw : Price p w := hl.mk px
  have e : w.exp = 1 + z := by
    simp only [w, KC.exp]
    simpa [K.exp_log (show 0 < u.abs from KC.abs_pos.mpr he.ne_zero)] using xe
  have d := taylor_exp hp hw
  rw [e, add_sub_add_left_eq_sub] at d
  exact ⟨w,e,hw,d.sub_symm⟩

end

/-! ## Jensen coefficient exactly in exponent coordinates -/

def ink (w : KC) (k : K) : KC :=
  .mk (-(|k| * |w.re|)) (-(k*w.im))

def fare (k : K) : K :=
  -(2*|k|)⁻¹

def rollMode (w : KC) (k : K) : KC :=
  fare k • (ink w k).exp

def lip (x : K) : K := max x 0

theorem lip_eq (x : K) : lip x = |x|/2 + x/2 := by
  rcases le_total x 0 with h|h
  · rw [lip, max_eq_right h, abs_of_nonpos h, neg_div, neg_add_cancel]
  · rw [lip, max_eq_left h, abs_of_nonneg h, add_halves]

section

variable [Jensen]

theorem radius_log (h : High 0 w) :
    K.log (ringRadius w.exp (-1) 0) = lip w.re := by
  have ho := h.re.expOK
  have hp := (K.exp_pos_iff ho).mpr h.re.neg.expOK
  rw [Jensen.ringRadius_zero, KC.abs_exp ho, KC.abs_neg, KC.abs_one, lip]
  rcases le_total w.re 0 with hn|hn
  · rw [max_eq_right ((K.exp_le_exp .zero hn).trans_eq K.exp_zero), K.log_one, max_eq_right hn]
  · rw [max_eq_left (K.exp_zero.symm.trans_le (K.exp_le_exp ho hn)), K.log_exp ho hp,
      max_eq_left hn]

theorem ring_zero (h : High 0 w) :
    ringCoef w.exp (-1) 0 0 = KC.ofK (lip w.re) := by
  rw [ringCoef, ite_eq_left rfl, radius_log h]

theorem ring_nonzero (h : High 0 w) (hk : IntK k) (hne : k ≠ 0) :
    ringCoef w.exp (-1) 0 k = rollMode w k := by
  let r := ringRadius w.exp (-1) 0
  have hr : 0 < r := by
    unfold r; rw [Jensen.ringRadius_zero, KC.abs_neg, KC.abs_one]
    exact one_pos.trans_le (le_max_right _ _)
  have ho := h.re.expOK
  have hp := (K.exp_pos_iff ho).mpr h.re.neg.expOK
  let R := w.re.exp / r^2
  have hr2 := pow_pos hr 2
  have hR : 0 < R := div_pos hp hr2
  have e : K.log R = -|w.re| := by
    unfold R r
    rw [K.log_div hp.ne' hr2.ne', K.log_pow, K.log_exp ho hp, radius_log h, lip_eq]
    push_cast
    rw [mul_add, mul_div_cancel₀ _ two_ne_zero, mul_div_cancel₀ _ two_ne_zero,
      add_comm, ← sub_sub, sub_self, zero_sub]
  have hle : R ≤ 1 := by
    rw [← K.exp_log hR, e]
    exact (K.exp_le_exp .zero (neg_nonpos.mpr (abs_nonneg _))).trans_eq K.exp_zero
  have ez : ringPoint w.exp (-1) 0 = R • KC.phase (-w.im) := by
    rw [ringPoint, mul_neg_one, neg_neg]
    change conj _ / KC.ofK (r^2) = _
    unfold R; rw [KC.smul_def, KC.ofK_div, div_mul_eq_mul_div]
    simp only [KC.exp, map_mul, KC.conj_ofK, KC.conj_phase]
  rw [ringCoef, ite_eq_right hne, ez, Jensen.discMode_phase hR hle hk, e, mul_neg, mul_neg]
  simp [rollMode, fare, KC.exp, ink, KC.smul_def]

end

@[simp] theorem ink_re (w : KC) (k : K) : (ink w k).re = -(|k| * |w.re|) := by simp [ink]
@[simp] theorem ink_im (w : KC) (k : K) : (ink w k).im = -(k*w.im) := by simp [ink]

theorem ink_sign (w : KC) (k : K) : (ink w k).re ≤ 0 := by
  rw [ink_re, neg_nonpos]; positivity

theorem ink_price (hw : Price p w) (hk : Price q k) : Price (q+p) (ink w k) :=
  ((hk.abs.mul hw.re.abs).neg).mk (hk.mul hw.im).neg

theorem price_abs_sub {x y : K} (h : Price p (x-y)) : Price p (|x| - |y|) :=
  h.of_abs_le (abs_abs_sub_abs_le_abs_sub x y)

theorem price_negmk {a b c d : K} (h : Price p (a-c)) (g : Price p (b-d)) :
    Price p (KC.mk (-a) (-b) - KC.mk (-c) (-d)) := by
  suffices KC.mk (-a) (-b) - KC.mk (-c) (-d) = KC.mk (-(a-c)) (-(b-d)) from
    this ▸ h.neg.mk g.neg
  ext <;> simp only [KC.sub_re, KC.sub_im, KC.mk_re, KC.mk_im, neg_sub']

theorem ink_error (hz : Price p (z-w)) (hk : Price q k) :
    Price (q+p) (ink z k - ink w k) := by
  have hr := hz.re
  have hi := hz.im
  rw [KC.sub_re] at hr
  rw [KC.sub_im] at hi
  exact price_negmk (by rw [← mul_sub]; exact hk.abs.mul (price_abs_sub hr))
    (by rw [← mul_sub]; exact hk.mul hi)

theorem ink_diff (hw : Price p w) {j : K} (hk : Price q (j-k)) :
    Price (q+p) (ink w j - ink w k) :=
  price_negmk (by rw [← sub_mul]; exact (price_abs_sub hk).mul hw.re.abs)
    (by rw [← sub_mul]; exact hk.mul hw.im)

theorem fare_price (h : Low p k) : Price (-p) (fare k) :=
  (lowTwo.mul h.abs).inv.neg.mono (by simp)

theorem roll_price (h : Low p k) (w : KC) : Price (-p) (rollMode w k) :=
  ((fare_price h).smul (exp_price_disc (ink_sign w k) _ mem_disc_self)).mono (by simp)

theorem roll_hol [ElemTheory] [ArcTheory]
    (hw : Price p w) (h : Low (-p) k) :
    Hol (rollMode w) (disc (-p) k) := by
  intro f hf hd
  have hl := h.add (mem_disc.mp (hd zero_mem_delta))
  rw [add_sub_cancel] at hl
  have wd (u) (hu : u ∈ delta) :=
    ((mem_disc.mp (hd hu)).sub_trans (mem_disc.mp (hd zero_mem_delta)).sub_symm).price
  have ha : Arc (fun u => |f u|) := by
    have he := hf.ofK.norm hl.ofK fun u hu => by
      rw [← KC.ofK_sub]; exact (wd u hu).ofK
    simpa only [KC.abs_ofK] using he
  have hc : Arc (fun u => fare (f u)) := by
    refine (((Arc.const 2).mul ha).inv_of_price_sub ?_ (lowTwo.mul hl.abs)).neg
    intro u hu
    rw [← mul_sub]
    exact (Price.ofNat 2).mul (price_abs_sub (wd u hu))
  have he : Arc (fun u => ink w (f u)) :=
    (ha.mul (.const _)).neg.mk (hf.mul (.const _)).neg
  exact hc.smul (he.cexp (ExpOK.zero.of_le (ink_sign ..))
    (fun u hu => (ink_diff hw (wd _ hu)).mono (by simp)))

variable [Jensen] {ε : K}

theorem ring_regularizer (a : KC) (he : Price p ε) (hk : IntK k) :
    Price p (ringCoef a (-1) ε k - ringCoef a (-1) 0 k) := by
  have h := Jensen.ringCoef_error a (-1) ε hk
  rw [KC.abs_neg, KC.abs_one] at h
  rw [← price_norm_iff]
  exact he.abs.of_le (KC.abs_nonneg _)
    ((le_mul_of_one_le_left (KC.abs_nonneg _) (le_max_right _ _)).trans h)

variable [ElemTheory] [ArcTheory]

omit [Jensen] in
theorem roll_error (hd : Price p (z-w)) (hk : ExactPrice q k) (hp : 0 < q+p) :
    Price p (rollMode z k - rollMode w k) := by
  rw [rollMode, rollMode, ← smul_sub]
  exact ((fare_price hk.low).smul (exp_error hp (ink_sign ..) (ink_error hd hk.price))).mono
    (by linarith only)

/-- Two terms near a high harmonic; the constant is itself approximated
by a Poisson wave. -/
theorem ring_high (hp : 0 < p) (hz : Price p z)
    (hk : IntK k) (kh : ExactPrice (-ζ) k) (ha : p ≤ ζ) (hb : ζ < 2*p)
    (hq : -p < q) (he : Price (3*p+2*q) ε) :
    ∃ A B : KC, Price p A ∧ Price (2*p) B ∧ Price (2*p) (A - rollMode z k) ∧
      ∀ j : K, IntK j → Price q j →
        Price (3*p+2*q) (ringCoef (1+z) (-1) ε (k-j) - A - j • B) := by
  obtain ⟨w,e,hw,he'⟩ := log_coords hp hz
  have hl := kh.low.mono (neg_le_neg ha)
  have ho := roll_hol hw hl
  have ho' : HolAt (rollMode w) k := ⟨_,ho⟩
  have low x (hx : x ∈ disc (-p) k) : Low (-p) x := by
    simpa using hl.add (mem_disc.mp hx)
  have price x (hx : x ∈ disc (-p) k) : Price p (rollMode w x) := by
    simpa using roll_price (low x hx) w
  refine ⟨_, difZ (rollMode w) k (-1), price k mem_disc_self,
    (ho.price_difZ_disc price mem_disc_self Price.one.neg).mono (by linarith only),
    roll_error he' kh (by linarith only [hb]), ?_⟩
  intro j ji jp
  rw [sub_sub]
  refine (ring_regularizer _ he (hk.sub ji)).sub_trans ?_
  have dj : Price q (k-j-k) := by simpa using jp.neg
  have hm := mem_disc.mpr (dj.high hq)
  rw [← e, ring_nonzero (hw.high hp) (hk.sub ji) (low _ hm).ne_zero, ← sub_sub]
  rw [← ho'.difZ_dir_smul, show j • (-1 : K) = k-j-k by simp]
  exact (ho.price_sub_difZ_disc price hm dj).mono (by linarith only)

omit [Jensen] [ElemTheory] [ArcTheory] in
theorem price_lip_sub {x y : K} (h : Price p (x-y)) : Price p (lip x - lip y) := by
  rw [lip_eq, lip_eq, add_sub_add_comm, ← sub_div, ← sub_div]
  exact (((price_abs_sub h).div lowTwo).add (h.div lowTwo)).mono (by simp)

omit [Jensen] [ElemTheory] [ArcTheory] in
theorem fare_ink (hne : k ≠ 0) (z : KC) :
    fare k • (1 + ink z k) =
      KC.ofK (|z.re|/2) + KC.ofK (fare k) + z.im • (-(fare k*k)) • KC.I := by
  have e : fare k * |k| = -(2⁻¹) := by
    rw [fare, mul_inv, neg_mul, mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hne), mul_one]
  apply KC.ext
  · simp only [KC.smul_re, KC.add_re, KC.one_re, ink_re, KC.ofK_re, KC.I_re,
      mul_zero, add_zero]
    rw [mul_add, mul_one, mul_neg, ← mul_assoc, e, neg_mul, neg_neg,
      div_eq_inv_mul, add_comm]
  · simp [-KC.ofK_div, mul_comm, mul_left_comm, mul_assoc]

/-- At low harmonics there is one term independent of harmonic (kink),
plus an affine function. Coefficients of the latter will not matter. -/
theorem ring_low (hq : q ≤ 0) (hp : 0 < q+p)
    (hk : IntK k) (hk' : Price q k) (he : Price (2*(q+p)) ε) :
    ∃ A B C : KC, Price q A ∧ Price q B ∧ Price q C ∧ ∀ z : KC, Price p z →
      Price (2*(q+p)) (ringCoef (1+z) (-1) ε k -
        (KC.ofK (|z.re|/2) + A + z.re • B + z.im • C)) := by
  have pp : 0 < p := by linarith only [hq,hp]
  by_cases hn : k = 0
  · subst k
    refine ⟨0, KC.ofK (1/2), 0, .zero,
      (Price.one.div lowTwo).ofK.mono (by simpa), .zero, ?_⟩
    intro z hz
    refine (ring_regularizer _ he hk).sub_trans ?_
    obtain ⟨w,e,hw,d⟩ := log_coords pp hz
    have hr := d.re
    rw [KC.sub_re] at hr
    rw [← e, ring_zero (hw.high pp), smul_zero, add_zero, add_zero, KC.smul_def,
      ← KC.ofK_mul, ← mul_div_assoc, mul_one, ← KC.ofK_add, ← lip_eq, ← KC.ofK_sub]
    exact (price_lip_sub hr).ofK.mono (by linarith only [hq])
  have hl : Low 0 k := by
    have hi : IntK |k| := by
      rcases abs_cases k with h|h <;> rw [h.1]
      · exact hk
      · exact hk.neg
    have hc := IntK.zero.add_one_le hi (abs_pos.mpr hn)
    exact ExactPrice.one.low.of_abs_le (by simpa using hc)
  have ff : Price 0 (fare k) := by simpa using fare_price hl
  refine ⟨KC.ofK (fare k), 0, (-(fare k*k)) • KC.I, ff.ofK.mono hq, .zero,
    ((ff.mul hk').neg.smul ExactPrice.I.price).mono (by simp), ?_⟩
  intro z hz
  refine (ring_regularizer _ he hk).sub_trans ?_
  obtain ⟨w,e,hw,d⟩ := log_coords pp hz
  rw [← e, ring_nonzero (hw.high pp) hk hn, smul_zero, add_zero, ← fare_ink hn,
    rollMode, ← smul_sub]
  have hd := (ink_error d hk').mono (show 2*(q+p) ≤ q+2*p by linarith only [hq])
  rw [← add_sub_add_left_eq_sub _ _ (1 : KC)] at hd
  exact (ff.smul ((taylor_exp hp (ink_price hw hk')).sub_trans hd)).mono (by simp)

end

/-! ## Sample amplitudes on the grid -/

variable {p q r ζ : ℝ} {k v ε : K} {R : K → Y → KC}

/-- Periodic amplitude with positive cost. -/
structure Current (p : ℝ) (R : K → Y → KC) : Prop extends Amplitude p R where
  pos : 0 < p
  periodic : PeriodicAngle R

def hats (R : K → Y → KC) (j : K) (y : Y) : KC :=
  modeZ (fun t => R t y) j

abbrev keys (p : ℝ) := gridBoxZ (-mon (-(2*p))) (mon (-(2*p)))

namespace Current

theorem key {j : K} (hj : j ∈ (keys p).set) : IntK j ∧ Price (-(2*p)) j :=
  let ⟨a,b,c⟩ := mem_gridBoxZ_set_k.mp hj
  ⟨a, .of_mon (abs_le.mpr ⟨b,c⟩)⟩

variable [IntegrationTheory]

theorem key_mass (hp : 0 < p) : Price (-(2*p)) (keys p).mass := by
  rw [keys, gridBoxZ_mass_k, neg_neg]
  have nn := (mon_pos (-(2*p))).le
  have h := Price.mon (-(2*p))
  refine ((h.add h).add (Price.one.mono (by linarith only [hp]))).of_le (le_max_left _ _)
    (max_le (by positivity) ?_)
  exact add_le_add (add_le_add (K.floor_le _) (K.floor_le _)) le_rfl

variable (h : Current p R)
include h

omit [IntegrationTheory] in
theorem slice (y : Y) : Lifts (fun t => R t y) :=
  (LiftsOn.id.pair (.const y)).post h.lifts

variable [FourierTheory]

theorem lifts_hats : Lifts (Function.uncurry (hats R)) :=
  liftsOn_modeZ ((LiftsOn.id.snd.pair LiftsOn.id.fst.snd).post h.lifts) LiftsOn.id.fst

theorem price_hats (j : K) (y : Y) : Price (-p) (hats R j y) :=
  price_modeZ ((h.slice y).restrict _) (fun _ _ => h.price _ _) _

theorem tight_hats (j : K) : Tight p (hats R j) := by
  refine ⟨((LiftsOn.const j).pair .id).post h.lifts_hats, fun y hy => ?_⟩
  by_contra hn
  apply hy
  have e (t) : R t y = 0 := not_ne_iff.mp (fun hz => hn (h.support t y hz))
  simp [hats, modeZ, e]

theorem compress (y : Y) {f : K → KC} (hf : Lifts f)
    (hv : ∀ j, f j ≠ 0 → hats R j y ≠ 0) :
    integralZ gridZ f = integralZ (keys p) f := by
  refine gridZ_eq_gridBoxZ (hf.restrict _) fun j hj hn => ?_
  have jp := cartInt_k.mp hj
  have price := (hol_iff_modeZ (h.slice y) (h.periodic.apply y)).mp
    (h.hol_at y) j jp (hv j hn)
  have hn' : High (-(2*p)) j := price.high (by linarith only [h.pos])
  exact mem_gridBoxZ_set_k.mpr ⟨jp,abs_le.mp hn'.abs_lt_mon.le⟩

theorem sum_phase (y : Y) (t : K) :
    (∫ᶻ j, KC.phase (j*t) * hats R j y ∂keys p) = R t y := by
  have e := congrFun (synthAngle_modeZ_of_hol (h.slice y) (h.periodic.apply y)
    (h.hol_at y)) t
  rw [synthAngle_apply] at e
  unfold hats
  rw [← h.compress y (((LiftsOn.id.mul (.const _)).phase).mul (lifts_modeZ (h.slice y)))
      (fun _ hn => right_ne_zero_of_mul hn)]
  exact e

theorem sum_hats (y : Y) :
    (∫ᶻ j, hats R j y ∂keys p) = R 0 y := by simpa using h.sum_phase y 0

end Current

open ZoomCalc.Characteristic (integral_cmul)

section

variable [IntegrationTheory] [FourierTheory]

omit [FourierTheory] in
theorem mode_swap [GenericTheory] {R : K → Y → KC}
    (hl : Lifts (Function.uncurry R))
    (hs : ∀ t y, R t y ≠ 0 → Price (-p) y) (k : K) :
    modeZ (fun t => ∫ᶻ y, R t y) k = ∫ᶻ y, modeZ (fun t => R t y) k := by
  simp only [modeZ, smul_eq_mul, ← integral_cmul]
  exact swap_vol ((((LiftsOn.const _).mul LiftsOn.id.fst).neg.phase).mul (hl.restrict _))
    (fun _ _ _ hn => hs _ _ (right_ne_zero_of_mul hn))

theorem Current.quiet_hats [GenericTheory] (h : Current p R)
    (hq : ∀ t, Quiet q r (R t)) (j : K) : Quiet q r (hats R j) := by
  constructor
  · unfold hats
    rw [← mode_swap h.lifts h.support]
    exact price_modeZ (lifts_vol (h.lifts.restrict _) (fun _ _ => h.support _))
      (fun _ _ => (hq _).mass) _
  · intro z hz
    let G t y := pairZ y z • R t y
    have hl : Lifts (Function.uncurry G) := (LiftsOn.id.snd.pairZ (.const z)).smul h.lifts
    have hs t y (hn : G t y ≠ 0) : Price (-p) y := h.support _ _ (right_ne_zero_of_smul hn)
    have pr := price_modeZ (lifts_vol (hl.restrict _) (fun _ _ => hs _))
      (fun t _ => (hq t).first hz) j
    rw [mode_swap hl hs] at pr
    simp only [G, modeZ, smul_eq_mul, mul_smul_comm, integralZ_smul] at pr
    exact pr

end

/-! ## Frequency formula -/

def voice (v ε : K) (z : Y) (j : K) : KC :=
  modeZ (fun t => KC.ofK (ringLog v ε t z)) j

def sound (v ε k : K) (R : K → Y → KC) (z : Y) : KC :=
  modeZ (fun t => ringLog v ε t z • R t z) k

def seed (v : K) (y : Y) : KC := -(KC.I * (v • xc y))

theorem voice_coef [Jensen] (hr : 0 < ε) (hk : IntK k) (y : Y) :
    voice v ε y k = ringCoef (1+seed v y) (-1) ε k := by
  unfold voice ringLog
  rw [Jensen.modeZ_logRing _ _ hr hk, center, sub_eq_add_neg]
  rfl

namespace Current

variable [IntegrationTheory] [FourierTheory]

theorem lifts_voice (hr : 0 < ε) : Lifts (Function.uncurry (voice v ε)) :=
  liftsOn_modeZ ((LiftsOn.id.snd.pair LiftsOn.id.fst.fst).post (lifts_ring hr)).ofK LiftsOn.id.snd

variable (h : Current p R)
include h

theorem tight_sound (hr : 0 < ε) : Tight p (sound v ε k R) := by
  constructor
  · exact liftsOn_modeZ ((LiftsOn.id.snd.pair LiftsOn.id.fst).post
      ((lifts_ring hr).smul h.lifts)) (.const k)
  · intro y hy
    by_contra hn
    have e (t) : R t y = 0 := not_ne_iff.mp (fun hz => hn (h.support t y hz))
    exact hy (by simp [sound, modeZ, e])

omit [FourierTheory] in
theorem tape_sound [GenericTheory] (hr : 0 < ε) :
    modeZ (tape v ε R) k = ∫ᶻ y, sound v ε k R y :=
  mode_swap (R := fun t y => ringLog v ε t y • R t y) ((lifts_ring hr).smul h.lifts)
    (fun _ _ hn => h.support _ _ (right_ne_zero_of_smul hn)) k

theorem sound_voice (hr : 0 < ε) (hk : IntK k) (y : Y) :
    sound v ε k R y = ∫ᶻ j, voice v ε y (k-j) * hats R j y ∂keys p := by
  have hl : Lifts (fun t => KC.ofK (ringLog v ε t y)) :=
    ((LiftsOn.id.pair (.const y)).post (lifts_ring hr)).ofK
  simp only [sound, KC.smul_def, mul_comm (KC.ofK _) (R _ y)]
  rw [modeZ_mul (h.slice y) (h.periodic.apply y) hl
    (((ring_periodic v ε).apply y).post KC.ofK)
    (gridSupportZ_modeZ (h.slice y) (h.periodic.apply y) (h.hol_at y)) hk]
  refine (h.compress y ((lifts_modeZ (h.slice y)).mul
    (((LiftsOn.const k).sub .id).post (lifts_modeZ hl))) (fun _ => left_ne_zero_of_mul)).trans ?_
  exact integralZ_congr (fun _ _ => mul_comm ..)

theorem price_mix [GenericTheory] (y : Y) {f : K → KC} (hl : Lifts f)
    (hp : ∀ j : K, IntK j → Price (-(2*p)) j → Price q (f j)) :
    Price (q - 3*p) (∫ᶻ j, f j * hats R j y ∂keys p) :=
  (price_integralZ_finite (key_mass h.pos)
    ((hl.mul (lifts_modeZ (h.slice y))).restrict _)
    (fun _ hj => (hp _ (key hj).1 (key hj).2).mul (h.price_hats _ _))).mono (by linarith only)

end Current

theorem seed_re (v : K) (y : Y) : (seed v y).re = v * y 1 := by simp [seed]
theorem seed_im (v : K) (y : Y) : (seed v y).im = -(v * y 0) := by simp [seed]

theorem seed_lifts (v : K) : Lifts (seed v) :=
  ((LiftsOn.const KC.I).mul ((LiftsOn.const v).smul (LiftsOn.id.linear xc))).neg

theorem seed_price {y : Y} (hy : Price (-p) y) (hv : Price q v) :
    Price (q-p) (seed v y) :=
  (ExactPrice.I.price.mul (hv.smul (price_xc.mpr hy))).neg.mono (by linarith only)

/-- Leading kernel test for high harmonics. -/
def crest (v k : K) (y : Y) : KC := (ink (seed v y) k).exp

/-- Kernel test for low harmonics. -/
def foldLine (v : K) (y : Y) : KC := KC.ofK (|(seed v y).re|/2)

theorem crest_formula (hv : 0 ≤ v) (k : K) (y : Y) :
    crest v k y = K.exp (-(|k| * v * |y 1|)) • KC.phase (k*v*y 0) := by
  rw [crest, KC.exp, ink_re, ink_im, seed_re, seed_im, abs_mul, abs_of_nonneg hv,
    mul_neg, neg_neg, mul_assoc, mul_assoc, KC.smul_def]

theorem crest_price (v k : K) (y : Y) : Price 0 (crest v k y) :=
  exp_price_disc (ink_sign ..) _ mem_disc_self

theorem crest_lifts (v k : K) : Lifts (crest v k) :=
  (((LiftsOn.const _).mul (seed_lifts v).re.abs).neg.mk
    ((LiftsOn.const k).mul (seed_lifts v).im).neg).cexp
      (fun _ _ => ExpOK.zero.of_le (ink_sign ..))

theorem fold_formula (hv : 0 ≤ v) (y : Y) :
    foldLine v y = KC.ofK (v/2 * |y 1|) := by
  rw [foldLine, seed_re, abs_mul, abs_of_nonneg hv, div_mul_eq_mul_div]

theorem fold_lifts (v : K) : Lifts (foldLine v) :=
  ((seed_lifts v).re.abs.div (.const 2) (fun _ _ => two_ne_zero)).ofK

/-! ## High harmonics -/

theorem taylor_phase [ArcTheory] [ElemTheory]
    (hp : 0 < p) {x : K} (hx : Price p x) :
    Price (2*p) (KC.phase x - 1 - KC.I * KC.ofK x) := by
  have h := taylor_exp hp ((ExactPrice.I.price.mul hx.ofK).mono (by simp))
  simpa [KC.exp, ← sub_sub] using h

/-- Linear-moment correction for high k. To estimate it, we can even
use a small second sample of the amplitude (rather than its derivative). -/
def hatSlope (p : ℝ) (R : K → Y → KC) (y : Y) : KC :=
  ∫ᶻ j, KC.ofK j * hats R j y ∂keys p

section

variable [IntegrationTheory] [FourierTheory] [GenericTheory]

namespace Current

variable (h : Current p R)
include h

theorem slope_price (y : Y) : Price (-(5*p)) (hatSlope p R y) :=
  (h.price_mix y LiftsOn.id.ofK (fun _ _ hp => hp.ofK)).mono (by linarith only)

variable [ArcTheory] [ElemTheory]

theorem slope_small (hr : 2*p < r) {t : K} (ht : ExactPrice r t) {y : Y}
    (h0 : Price (2*r-p) (R 0 y)) (h1 : Price (2*r-p) (R t y)) :
    Price (r-7*p) (hatSlope p R y) := by
  let c := KC.I * KC.ofK t
  have hc : Low r c := (ExactPrice.I.mul ht.ofK).low.mono (by simp)
  have hl : Lifts (fun j => KC.phase (j*t) - 1 - c * KC.ofK j) :=
    ((LiftsOn.id.mul (.const t)).phase.sub (.const 1)).sub
      ((LiftsOn.const c).mul LiftsOn.id.ofK)
  have e := h.price_mix (q := 2*(-(2*p)+r)) y hl fun j _ hp => by
    have d := taylor_phase (by linarith only [hr] : 0 < -(2*p)+r) (hp.mul ht.price)
    rw [KC.ofK_mul, mul_comm (KC.ofK j), ← mul_assoc] at d
    exact d
  simp only [sub_mul, one_mul, mul_assoc, integralZ_sub, h.sum_phase, h.sum_hats] at e
  rw [integral_cmul] at e
  have ed := (((h1.sub h0).mono (?_)).sub e).div hc
  · rw [sub_sub_cancel, mul_div_cancel_left₀ _ hc.ne_zero] at ed
    exact ed.mono (by linarith only)
  · linarith only [h.pos]

variable [Jensen]

theorem sound_high (hk : IntK k) (kh : ExactPrice (-ζ) k) (hz : 4*p < ζ)
    (hv : Price (ζ-p) v)
    (hr : 0 < ε) (he : Price (3*ζ) ε) {y : Y} (hy : Price (-p) y) :
    ∃ A B : KC, Price (ζ-2*p) A ∧ Price (2*(ζ-2*p)) B ∧
      Price (2*(ζ-2*p)) (A - fare k • crest v k y) ∧
      Price (3*ζ-13*p) (sound v ε k R y - A * R 0 y - B * hatSlope p R y) := by
  have p0 := h.pos
  obtain ⟨A,B,ha,hb,d,e⟩ := ring_high (p := ζ-2*p) (q := -(2*p)) (by linarith only [hz,p0])
    ((seed_price hy hv).mono (by linarith only)) hk kh (by linarith only [p0])
    (by linarith only [hz]) (by linarith only [hz]) (he.mono (by linarith only [p0]))
  refine ⟨A,B,ha,hb,d,?_⟩
  have l : Lifts (fun j => voice v ε y (k-j) - A - B * KC.ofK j) :=
    ((((LiftsOn.const y).pair ((LiftsOn.const k).sub .id)).post (lifts_voice hr)).sub
      (.const A)).sub ((LiftsOn.const B).mul LiftsOn.id.ofK)
  have pr := h.price_mix (q := 3*(ζ-2*p)+2*(-(2*p))) y l fun j hj jp => by
    rw [voice_coef hr (hk.sub hj), mul_comm B, ← KC.smul_def]
    exact e j hj jp
  simp only [sub_mul, mul_assoc, integralZ_sub] at pr
  rw [← h.sound_voice hr hk, integral_cmul, h.sum_hats, integral_cmul] at pr
  exact pr.mono (by linarith only)

theorem tape_high (hk : IntK k) (kh : ExactPrice (-ζ) k) (hz : 4*p < ζ)
    (hv : Price (ζ-p) v) (hr : 0 < ε) (he : Price (3*ζ) ε) :
    Price (2*ζ-15*p)
      (modeZ (tape v ε R) k - fare k • (∫ᶻ y, crest v k y * R 0 y)) := by
  have ht := (h.tight_sound (v := v) (k := k) hr).sub
    (((h.tight 0).mul (crest_lifts v k)).smul (.const (fare k)))
  rw [h.tape_sound hr, ← integralZ_smul, ← integralZ_sub]
  refine (ht.priceY (q := 2*ζ-13*p) (fun y hy => ?_)).mono (by linarith only)
  rw [Pi.sub_apply, ← smul_mul_assoc]
  obtain ⟨A,B,_,hb,d,e⟩ := h.sound_high hk kh hz hv hr he hy
  refine Price.sub_trans (b := A * R 0 y) ?_ ?_
  · have hp := (hb.mul (h.slope_price y)).mono
      (show 2*ζ-13*p ≤ _ from by linarith only [h.pos])
    have t := (e.mono (show 2*ζ-13*p ≤ _ from by linarith only [hz,h.pos])).add hp
    rwa [sub_add_cancel] at t
  · rw [← sub_mul]
    exact (d.mul (h.price 0 y)).mono (by linarith only [h.pos])

theorem tape_save (hk : IntK k) (kh : ExactPrice (-ζ) k) (hz : 4*p < ζ)
    (hv : Price (ζ-p) v) (hr : 0 < ε) (he : Price (3*ζ) ε)
    (hzr : ζ ≤ r) {t : K} (ht : ExactPrice r t)
    (h0 : Price (2*r-p) (R 0)) (h1 : Price (2*r-p) (R t)) :
    Price (3*ζ-15*p) (modeZ (tape v ε R) k) := by
  rw [h.tape_sound hr]
  refine ((h.tight_sound hr).priceY (q := 3*ζ-13*p) (fun y hy => ?_)).mono
    (by linarith only)
  obtain ⟨A,B,ha,hb,_,e⟩ := h.sound_high hk kh hz hv hr he hy
  have hs := h.slope_small (by linarith only [hz,hzr,h.pos]) ht (h0 y) (h1 y)
  have ep := (e.add ((hb.mul hs).mono (by linarith only [hzr,h.pos]))).add
    ((ha.mul (h0 y)).mono (by linarith only [hzr,h.pos]))
  rwa [sub_add_cancel, sub_add_cancel] at ep

end Current
end

/-! ## Low harmonics -/

/-- The affine part tested against quiet densities. -/
theorem Quiet.coord {ν : Y → KC} (h : Quiet q r ν) (i : Fin 2) :
    Price r (∫ᶻ y, y i • ν y) := by
  have hz : Price 0 (yAxis i) := by
    intro j
    simp [yAxis, Pi.single_apply]
    split <;> [exact .one; exact .zero]
  simpa only [pairZ_yAxis_right] using h.first hz

theorem Quiet.affine {ν : Y → KC} (h : Quiet (2*r-p) (r/2-p) ν) (hp : 0 ≤ p)
    (hr : 0 ≤ r) (hv : Price (r-p) v)
    {A B C : KC} (ha : Price q A) (hb : Price q B) (hc : Price q C) :
    Price (3*r/2-2*p+q)
      (∫ᶻ y, (A + (seed v y).re • B + (seed v y).im • C) * ν y) := by
  have e (z : K) (b x : KC) : (z • b) * x = b * (z • x) := by
    rw [smul_mul_assoc, mul_smul_comm]
  simp only [add_mul, integralZ_add, e, integral_cmul]
  simp only [seed_re, seed_im, ← neg_mul, mul_smul, integralZ_smul]
  exact ((ha.mul h.mass).mono (by linarith only [hp,hr])).add
    ((hb.mul (hv.smul (h.coord _))).mono (by linarith only)) |>.add
      ((hc.mul (hv.neg.smul (h.coord _))).mono (by linarith only))

section

variable [IntegrationTheory] [FourierTheory] [ArcTheory] [ElemTheory] [Jensen]

theorem low_voice (hp : 0 < p) (hr : 4*p < r) (hv : Price (r-p) v)
    (he : 0 < ε) (he' : Price (2*r) ε) (hk : IntK k) (kp : Price (-(2*p)) k)
    {ν : Y → KC} (ht : Tight p ν) (hq : Quiet (2*r-p) (r/2-p) ν) (hn : Price (-p) ν) :
    Price (3*r/2-11*p)
      (∫ᶻ y, (voice v ε y k - foldLine v y) * ν y) := by
  obtain ⟨A,B,C,ha,hb,hc,e⟩ := ring_low (p := r-2*p) (by linarith only [hp])
    (by linarith only [hr]) hk kp (he'.mono (by linarith only [hp]))
  let f y := voice v ε y k - foldLine v y
  let g y := A + (seed v y).re • B + (seed v y).im • C
  have lf : Lifts f := ((LiftsOn.id.pair (.const k)).post (Current.lifts_voice he)).sub
    (fold_lifts _)
  have lg : Lifts g := ((LiftsOn.const A).add ((seed_lifts v).re.smul (.const B))).add
    ((seed_lifts v).im.smul (.const C))
  have d (y) (hy : Price (-p) y) : Price (2*(r-4*p)) (f y - g y) := by
    unfold f
    rw [sub_sub, voice_coef he hk]
    unfold g
    rw [← add_assoc, ← add_assoc]
    exact (e _ ((seed_price hy hv).mono (by linarith only))).mono (by linarith only)
  have err := (ht.mul (lf.sub lg)).priceY (fun y hy => (d y hy).mul (hn y))
  simp only [sub_mul, integralZ_sub] at err
  have aff : Price (3*r/2-11*p) (∫ᶻ y, g y * ν y) :=
    (hq.affine hp.le (by linarith only [hp,hr]) hv ha hb hc).mono (by linarith only [hp])
  have err := (err.mono (show 3*r/2-11*p ≤ _ from by linarith only [hr,hp])).add aff
  rwa [sub_add_cancel] at err

variable [GenericTheory]

theorem Current.tape_low (h : Current p R)
    (hq : ∀ t, Quiet (2*r-p) (r/2-p) (R t))
    (hr : 4*p < r) (hv : Price (r-p) v)
    (he : 0 < ε) (he' : Price (2*r) ε) (hk : IntK k) (kp : Price (-(2*p)) k) :
    Price (3*r/2-13*p)
      (modeZ (tape v ε R) k - ∫ᶻ y, foldLine v y * R 0 y) := by
  let f j y := (voice v ε y (k-j) - foldLine v y) * hats R j y
  have hl : LiftsOn (Function.uncurry f) ((keys p).set ×ˢ univ) :=
    (((LiftsOn.id.snd.pair ((LiftsOn.const k).sub LiftsOn.id.fst)).post
      (lifts_voice he)).sub (LiftsOn.id.snd.post (fold_lifts _))).mul (h.lifts_hats.restrict _)
  have hs j (_ : j ∈ (keys p).set) y (hy : f j y ≠ 0) : Price (-p) y :=
    (h.tight_hats j).support y (right_ne_zero_of_mul hy)
  have pr := price_integralZ_finite (key_mass h.pos) (lifts_vol hl hs)
    (fun j hj => low_voice h.pos hr hv he he' (hk.sub (key hj).1) (kp.sub (key hj).2)
      (h.tight_hats j) (h.quiet_hats hq j) (h.price_hats j))
  rw [swap_vol hl hs] at pr
  have e y : (∫ᶻ j, f j y ∂keys p) = sound v ε k R y - foldLine v y * R 0 y := by
    simp only [f, sub_mul, integralZ_sub]
    rw [← h.sound_voice he hk, integral_cmul, h.sum_hats]
  simp only [e, integralZ_sub] at pr
  rw [h.tape_sound he]
  exact pr.mono (by linarith only)

end

/-! ## The pulses -/

open Filter

variable [IntegrationTheory] [FourierTheory] [GenericTheory] [ArcTheory] [ElemTheory]
  [CLogTheory] [PolarTheory] [LinChangeTheory]

namespace Sheet

omit [IntegrationTheory] [FourierTheory] [GenericTheory] [CLogTheory] [PolarTheory]
  [LinChangeTheory] in
theorem current (h : Sheet p R) (hp : 0 < p) : Current (2*p) (win R) :=
  ⟨h.window hp.le, by positivity, periodic_win⟩

omit [GenericTheory] [ArcTheory] [ElemTheory] [CLogTheory] [PolarTheory] [LinChangeTheory] in
theorem limit_mode {fs : ℝ → K → KC} {f : K → KC}
    (hl : ∀ j, Lifts (fs j)) (hf : Lifts f) (he : LimZ atTop fs f) (k : K) :
    LimZ atTop (fun j => modeZ (fs j) k) (modeZ f k) := by
  intro q
  filter_upwards [he q] with j hj
  rw [← modeZ_sub]
  exact price_modeZ (((hl j).sub hf).restrict _) (fun _ _ => hj _) _

variable (h : Sheet p R) (hp : 0 < p) (hv : v ≠ 0) (per : PeriodicAngle (pulse v R))
include h hp hv per

theorem limit (k : K) :
    LimZ atTop (fun j => modeZ (tape v (mon j) (win R)) k) (modeZ (pulse v R) k) := by
  exact limit_mode (fun j => (h.current hp).lifts_tape (mon_pos j)) (h.lifts_pulse v)
    (h.tape_uniform hv per) k

variable [Jensen]

theorem high (hk : IntK k) (kh : ExactPrice (-ζ) k) (hz : 8*p < ζ)
    (vp : Price (ζ-2*p) v) :
    Price (2*ζ-30*p)
      (modeZ (pulse v R) k - fare k • (∫ᶻ y, crest v k y * R 0 y)) := by
  refine ((h.limit hp hv per k).sub (.const _)).price ?_
  filter_upwards [eventually_ge_atTop (3*ζ)] with j hj
  have e := (h.current hp).tape_high hk kh (by linarith only [hz]) vp
    (mon_pos j) ((Price.mon j).mono hj)
  rw [win_zero] at e
  exact e.mono (by linarith only)

theorem save (hk : IntK k) (kh : ExactPrice (-ζ) k) (hz : 8*p < ζ)
    (vp : Price (ζ-2*p) v) (hzr : ζ ≤ r) {t : K} (ht : ExactPrice r t)
    (h0 : Price (2*r-2*p) (R 0)) (h1 : Price (2*r-2*p) (R t)) :
    Price (3*ζ-30*p) (modeZ (pulse v R) k) := by
  apply (h.limit hp hv per k).price
  filter_upwards [eventually_ge_atTop (3*ζ)] with j hj
  refine ((h.current hp).tape_save hk kh (by linarith only [hz]) vp
    (mon_pos j) ((Price.mon j).mono hj) hzr ht ?_ ?_).mono (by linarith only)
  · rwa [win_zero]
  · rw [win_origin (ht.price.high (by linarith only [hzr,hz,hp]))]
    exact fun y => h1 (unroll t y)

theorem low (hq : ∀ t, Quiet (2*r-2*p) (r/2-2*p) (R t))
    (hr : 8*p < r) (vp : Price (r-2*p) v)
    (hk : IntK k) (kp : Price (-(2*(2*p))) k) :
    Price (3*r/2-26*p)
      (modeZ (pulse v R) k - ∫ᶻ y, foldLine v y * R 0 y) := by
  refine ((h.limit hp hv per k).sub (.const _)).price ?_
  filter_upwards [eventually_ge_atTop (2*r)] with j hj
  have e := (h.current hp).tape_low (h.quiet_win hq) (by linarith only [hr]) vp
    (mon_pos j) ((Price.mon j).mono hj) hk kp
  rw [win_zero] at e
  exact e.mono (by linarith only)

end Sheet

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Edge
