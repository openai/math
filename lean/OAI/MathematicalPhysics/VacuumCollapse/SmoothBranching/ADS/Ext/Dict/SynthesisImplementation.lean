module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Gen.Functor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict.SynthesisLow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseOscAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierSpace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierTheory

/-!
# Synthesis contract, all parts

* Stationary phase and recipe calculus (scalar waveform)
* Polarization-column estimates
* Slot averaging
* Implementation of `SynthTheory`

# Stationary phase in slope

Sharp support of a phase integral in slope mismatch; the integral is
literally equal in the zoom to the one restricted to a small
neighborhood of matching slope (use smooth cutoff). On this small part,
put the phase above quadratic into the amplitude. We do not need a
parametric Morse diffeomorphism this way. Taylor-expand this amplitude
and control the error by holomorphy after demodulation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict

set_option autoImplicit false

noncomputable section
section
namespace Synth
open ZoomCalc
variable [Zoom]
variable {b : ℝ} {B : K} {δ : ℝ} {L g s : K → K}

/-! ## Global estimates

We use genuine (lift-based) mean-value, so we can detect a slope mismatch
even arbitrarily far on the zoom line. -/

private theorem mean [IntegrationTheory] {F F' : K → K}
    (l : Lifts F) (d : ∀ x, HasDifZ F x 1 (F' x)) (a b : K) :
    ∃ c ∈ Set.uIcc a b, F b - F a = F' c * (b - a) := by
  rcases lt_trichotomy a b with h | rfl | h
  · obtain ⟨c, hc, e⟩ := mean_valueZ h (l.restrict _) (fun x _ => d x)
    exact ⟨c, Set.mem_uIcc.mpr (.inl ⟨hc.1.le, hc.2.le⟩), e⟩
  · exact ⟨a, Set.left_mem_uIcc, by simp⟩
  · obtain ⟨c, hc, e⟩ := mean_valueZ h (l.restrict _) (fun x _ => d x)
    refine ⟨c, Set.mem_uIcc.mpr (.inr ⟨hc.1.le, hc.2.le⟩), ?_⟩
    rw [← neg_sub, e, ← mul_neg, neg_sub]

private theorem price_segment {x y z : K} {p} (hz : z ∈ Set.uIcc x y) (hy : Price p (y - x)) :
    Price p (z - x) := by
  apply hy.of_abs_le
  rcases Set.mem_uIcc.mp hz with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h.1)]
    exact (sub_le_sub_right h.2 _).trans (le_abs_self _)
  · rw [abs_sub_comm, abs_sub_comm y x, abs_of_nonneg (sub_nonneg.mpr h.2)]
    exact (sub_le_sub_left h.1 _).trans (le_abs_self _)

@[simp] public theorem phase_center (L g : K → K) (x : K) : phase L g x x = 0 := by simp [phase]

/-- Error after removing quadratic phase. -/
def remainder (L g s : K → K) (x y : K) :=
  phase L g x y - s x * (2 : K)⁻¹ * (y - x) ^ 2

def curve (g s : K → K) (x y : K) :=
  g y - g x - s x * (y - x)

namespace Air
variable (h : Air δ L g s)
include h

public theorem lift_phase (x) : Lifts (phase L g x) :=
  (h.lift_L.sub (.const _)).add ((LiftsOn.sub (.const _) .id).mul (.const _))

theorem lift_curve (x) : Lifts (curve g s x) :=
  (h.lift_g.sub (.const _)).sub ((LiftsOn.const _).mul (LiftsOn.id.sub (.const _)))

theorem lift_remainder (x) : Lifts (remainder L g s x) :=
  (h.lift_phase x).sub ((LiftsOn.const _).mul ((LiftsOn.id.sub (.const _)).pow 2))

public theorem hol_phase (x y) : Hol (phase L g x) (disc δ y) :=
  ((h.hol_L y).sub (.const _)).add ((Hol.sub (.const _) .id).mul (.const _))

theorem hol_remainder (x y) : Hol (remainder L g s x) (disc δ y) :=
  (h.hol_phase x y).sub ((Hol.const _).mul ((Hol.id.sub (.const _)).pow 2))

variable [ArcTheory]

theorem d_L (x) : HasDifZ L x 1 (g x) := by
  rw [← h.dif_L]
  exact ArcTheory.hasDifZ ⟨_, h.hol_L x⟩ _

theorem d_g (x) : HasDifZ g x 1 (s x) := by
  rw [← h.dif_g]
  exact ArcTheory.hasDifZ ⟨_, h.hol_g x⟩ _

theorem d_phase (x y) : HasDifZ (phase L g x) y 1 (g y - g x) := by
  simpa only [sub_zero, mul_zero, add_zero, zero_sub, neg_one_mul, ← sub_eq_add_neg] using!
    ((h.d_L y).sub (.const (L x))).add
      (((HasDifZ.const x).sub .id).mul (.const (g x)))

theorem d_curve (x y) : HasDifZ (curve g s x) y 1 (s y - s x) := by
  simpa only [sub_zero, zero_mul, zero_add, mul_one] using!
    ((h.d_g y).sub (.const (g x))).sub
      ((HasDifZ.const (s x)).mul (HasDifZ.id.sub (.const x)))

theorem d_remainder (x y) : HasDifZ (remainder L g s x) y 1 (curve g s x y) := by
  have d := (h.d_phase x y).sub
    ((HasDifZ.const (s x * (2 : K)⁻¹)).mul ((HasDifZ.id.sub (.const x)).pow 2))
  have it : (s x * (2 : K)⁻¹) * (2 * (y - x)) = s x * (y - x) := by
    rw [mul_assoc, inv_mul_cancel_left₀ two_ne_zero]
  simpa only [zero_mul, zero_add, sub_zero, mul_one, Nat.cast_ofNat, Nat.reduceSub,
    pow_one, it] using! d

variable [IntegrationTheory]

public theorem low_g {x y p} (hl : Low p (y - x)) :
    Low (δ + p) (g y - g x) := by
  obtain ⟨z, _, e⟩ := mean h.lift_g h.d_g x y
  have hm := (h.price_s_inv z).inv (inv_ne_zero (h.pos_s z).ne')
  rw [inv_inv, neg_neg] at hm
  exact e.symm ▸ hm.mul hl

public theorem price_g {x y p} (hp : Price p (y - x)) :
    Price (-δ + p) (g y - g x) :=
  let ⟨z, _, e⟩ := mean h.lift_g h.d_g x y
  e.symm ▸ (h.price_s z).mul hp

public theorem price_phase {x y p} (hp : Price p (y - x)) :
    Price (-δ + p + p) (phase L g x y) := by
  obtain ⟨z, hz, e⟩ := mean (h.lift_phase x) (h.d_phase x) x y
  rw [phase_center, sub_zero] at e
  exact e.symm ▸ (h.price_g (price_segment hz hp)).mul hp

theorem price_curve {x y p} (hp : Price p (y - x)) (hlt : δ < p) :
    Price (-δ + p - δ + p) (curve g s x y) := by
  obtain ⟨z, hz, e⟩ := mean (h.lift_curve x) (h.d_curve x) x y
  have hz' := price_segment hz hp
  have h1 := (h.hol_s x).price_sub_disc (fun _ _ => h.price_s _)
    (mem_disc.mpr (hz'.high hlt)) mem_disc_self hz'
  rw [show curve g s x x = 0 by simp [curve], sub_zero] at e
  exact e.symm ▸ h1.mul hp

theorem price_remainder {x y p} (hp : Price p (y - x)) (hlt : δ < p) :
    Price (-δ + p - δ + p + p) (remainder L g s x y) := by
  obtain ⟨z, hz, e⟩ := mean (h.lift_remainder x) (h.d_remainder x) x y
  rw [show remainder L g s x x = 0 by simp [remainder], sub_zero] at e
  exact e.symm ▸ (h.price_curve (price_segment hz hp) hlt).mul hp

end Air

/-- The linearized-away phase is just a recentered phase, up to constant. -/
theorem demod (L g : K → K) (B x y z : K) :
    KC.phase (-(B * (g y - g x)) * z) * KC.phase (B * phase L g x z) =
      KC.phase (-(B * (g y - g x)) * y + B * phase L g x y) *
        KC.phase (B * phase L g y z) := by
  rw [← KC.phase_add, ← KC.phase_add]
  congr 1
  unfold phase
  ring

public theorem Air.hol_wave [ArcTheory] [IntegrationTheory] [ElemTheory]
    (h : Air δ L g s) (hB : Price (-b) B) {w}
    (hd : δ ≤ w) (hw : 0 ≤ -b + (-δ + w + w)) (x) :
    Hol (fun y => KC.phase (B * phase L g x y)) (disc w x) := by
  have hm : Hol (fun y => B * phase L g x y) (disc w x) :=
    (Hol.const B).mul ((h.hol_phase x x).mono (disc_anti hd))
  exact (ZoomCalc.hol_phase _).comp hm (hm.mapsTo_disc fun y hy =>
    (hB.mul (h.price_phase (mem_disc.mp hy).price)).mono hw)

/-! ## Normalization

In the integration variable, use unit of length `tau`, writing
`v = x + tau * t`. We use a cutoff in `t` on price scale `-.04 b`,
so just a bit larger than the stationary scale.

Demodulating the entire quadratic leaves an embedded waveform `core`
wide even on `.39 b` discs at stationary center.
-/

def tau (B : K) (s : K → K) (x : K) := (B.sqrt * (s x).sqrt)⁻¹

def dephase (B : K) (L g s : K → K) (x y : K) :=
  KC.phase (B * remainder L g s x y)

def core (B : K) (L g s : K → K) (f : K → KC) (x y : K) :=
  dephase B L g s x y * f y

public structure Window (b : ℝ) (B : K) (δ w : ℝ) (L g s : K → K) : Prop
    extends Air δ L g s where
  amount : 0 < b
  pos : 0 < B
  exact_fee : ExactPrice (-b) B
  nonneg : 0 ≤ δ
  small : δ ≤ b / 64
  shape : 3 * δ ≤ w
  wide : w ≤ b / 3

variable {S w p : ℝ} {f : K → KC}

namespace Window

variable (h : Window b B δ w L g s)
include h

theorem tau_pos (x) : 0 < tau B s x :=
  inv_pos.mpr (mul_pos (K.sqrt_pos.mpr h.pos) (K.sqrt_pos.mpr (h.pos_s x)))

theorem tau_normal (x) : B * s x * tau B s x ^ 2 = 1 := by
  rw [tau, inv_pow, mul_pow, K.sq_sqrt h.pos.le, K.sq_sqrt (h.pos_s x).le,
      mul_inv_cancel₀ (mul_ne_zero h.pos.ne' (h.pos_s x).ne')]

theorem s_low (x) : Low δ (s x) := by
  simpa only [inv_inv, neg_neg] using (h.price_s_inv x).inv (inv_ne_zero (h.pos_s x).ne')

theorem tau_price (x) : Price (b / 2 - δ / 2) (tau B s x) := by
  simpa only [neg_div, neg_add, neg_neg, sub_eq_add_neg, tau] using
    ((h.exact_fee.sqrt h.pos.le).low.mul ((h.s_low x).sqrt (h.pos_s x).le)).inv

theorem tau_inv_price (x) : Price (-b / 2 + -δ / 2) (tau B s x)⁻¹ := by
  rw [tau, inv_inv]
  exact h.exact_fee.price.sqrt.mul (h.price_s x).sqrt

theorem front (f : K → KC) (x t) :
    KC.phase (B * phase L g x (x + tau B s x * t)) * f (x + tau B s x * t) =
      KC.phase (t ^ 2 / 2) * core B L g s f x (x + tau B s x * t) := by
  rw [core, dephase, ← mul_assoc, ← KC.phase_add]
  have e (r H : K) (hr : B * s x * r ^ 2 = 1) :
      t ^ 2 / 2 + B * (H - s x * 2⁻¹ * (r * t) ^ 2) = B * H := by
    rw [mul_sub]
    have e : B * (s x * 2⁻¹ * (r * t) ^ 2) = (B * s x * r ^ 2) * (t ^ 2 / 2) := by ring
    rw [e, hr, one_mul, add_sub_cancel]
  rw [remainder, add_sub_cancel_left, e _ _ (h.tau_normal x)]

variable [ArcTheory] [IntegrationTheory] [ElemTheory]

theorem dephase_hol (x) :
    Hol (dephase B L g s x) (disc (39 * b / 100) x) := by
  have hd : δ < 39 * b / 100 := by linarith only [h.amount, h.small]
  have hc := (Hol.const B).mul ((h.hol_remainder x x).mono (disc_anti hd.le))
  refine (hol_phase _).comp hc (hc.mapsTo_disc fun y hy => ?_)
  exact (h.exact_fee.price.mul (h.price_remainder (mem_disc.mp hy).price hd)).mono
    (by linarith only [h.small, h.amount])

theorem core_hol (hf : PhaseBand S w f) (x) :
    Hol (core B L g s f x) (disc (39 * b / 100) x) :=
  (h.dephase_hol x).mul
    ((hf.hol x).mono (disc_anti (by linarith only [h.wide, h.amount])))

end Window

theorem core_lift (ha : Air δ L g s) (hf : Lifts f) (x) :
    Lifts (core B L g s f x) :=
  ((LiftsOn.const B).mul (ha.lift_remainder x)).phase.mul hf

theorem core_price (hp : ∀ y, Price p (f y)) (x y) :
    Price p (core B L g s f x y) :=
  ((Price.phase _).mul (hp y)).mono (by rw [zero_add])

theorem core_center (x) : core B L g s f x x = f x := by
  simp [core, dephase, remainder]

def clip (b : ℝ) (B : K) (s : K → K) (x y : K) :=
  radialCutZ (-4 * b / 100) ((tau B s x)⁻¹ * (y - x))

theorem lift_clip (x) : Lifts (clip b B s x) :=
  (lifts_radialCutZ _).comp ((LiftsOn.const _).mul (LiftsOn.id.sub (.const _))) (Set.mapsTo_univ _ _)

/-- Original integrand. -/
def beam (B : K) (L g : K → K) (f : K → KC) (x y : K) :=
  KC.phase (B * phase L g x y) * f y

theorem lift_beam (ha : Air δ L g s) (hf : Lifts f) (x) :
    Lifts (beam B L g f x) :=
  ((LiftsOn.const B).mul (ha.lift_phase x)).phase.mul hf

theorem support_beam (hf : PhaseBand S w f) (x y)
    (hn : beam B L g f x y ≠ 0) : Price (-S) y :=
  hf.support y (right_ne_zero_of_mul hn)

namespace Window
variable (h : Window b B δ w L g s)
include h

theorem clip_norm (x t) :
    clip b B s x (x + tau B s x * t) = radialCutZ (-4 * b / 100) t := by
  rw [clip, add_sub_cancel_left, inv_mul_cancel_left₀ (h.tau_pos x).ne']

/-- Wide cutoff: plateau out to .47. -/
theorem clip_tail {x y} (hc : clip b B s x y ≠ 1) :
    Low (47 * b / 100) (y - x) :=
  fun hn => hc (radialCutZ_one (((h.tau_inv_price x).mul_high hn).mono
    (by linarith only [h.small, h.amount])))

variable [ArcTheory] [ElemTheory]

theorem clip_hol (x y) :
    Hol (clip b B s x) (disc (51 * b / 100) y) := by
  refine (hol_radialCutZ _ ((tau B s x)⁻¹ * (y - x))).comp
    ((Hol.const _).mul (Hol.id.sub (.const _))) (fun z hz => mem_disc.mpr ?_)
  rw [← mul_sub, sub_sub_sub_cancel_right]
  exact ((h.tau_inv_price x).mul_high (mem_disc.mp hz)).mono
    (by linarith only [h.small, h.amount])

variable [IntegrationTheory]

/-- The original oscillation is too fast off-core. -/
theorem tail (hf : PhaseBand S w f) {x y} (hc : clip b B s x y ≠ 1) :
    NonstationaryZ (51 * b / 100) (beam B L g f x) y := by
  have hl := h.exact_fee.low.mul (h.low_g (h.clip_tail hc))
  refine NonstationaryZ.of_demod_k (ξ := B * (g y - g x)) ?_ ?_
  · exact fun hp => hl (hp.high (by linarith only [h.small, h.amount]))
  · simp only [beam, smul_eq_mul, ← mul_assoc, demod]
    have h1 : δ ≤ 51 * b / 100 := by linarith only [h.small, h.amount]
    exact ((Hol.const _).mul (h.hol_wave h.exact_fee.price h1
      (by linarith only [h.small, h.amount]) y)).mul
        ((hf.hol y).mono (disc_anti (by linarith only [h.wide, h.amount])))

/-- Thus we can insert the cutoff exactly. -/
theorem clip_exact [OscTheory] (hf : PhaseBand S w f) (x) :
    transform B L g f x = ∫ᶻ y, clip b B s x y • beam B L g f x y := by
  have zero : (∫ᶻ y, (1 - clip b B s x y) • beam B L g f x y) = 0 := by
    apply volumeZ_eq_zero_of_nonstationary
    · exact ((LiftsOn.const 1).sub (lift_clip _)).smul (lift_beam h.toAir hf.lifts x)
    · refine ⟨-S, fun y hn => support_beam (B := B) (L := L) (g := g) hf x y fun e => hn ?_⟩
      simp only [e, smul_zero]
    · intro y hn
      exact ⟨_, (h.tail hf (fun e => hn (by rw [e, sub_self, zero_smul]))).smul
        ((Hol.const 1).sub (h.clip_hol x y))⟩
  simp only [sub_smul, one_smul, integralZ_sub, sub_eq_zero] at zero
  exact zero

end Window

public theorem card_one : Nat.card (Cart.Index K) = 1 := by
  change Nat.card Unit = _
  simp

public theorem affine [IntegrationTheory] (x : K) {c : K} (hc : 0 < c) (hf : Lifts f)
    (hs : BoundSupportZ f) :
    (∫ᶻ y, f y) = c • ∫ᶻ t, f (x + c * t) := by
  have hi : IntegrableZ (fun y => f (x + y)) volumeZ := by
    apply LiftsOn.integrable_volumeZ
    · exact hf.comp ((LiftsOn.const x).add .id) (Set.mapsTo_univ _ _)
    · obtain ⟨p, hp⟩ := hs
      obtain ⟨q, hq⟩ := exists_price x
      refine ⟨min p q, fun y hn => ?_⟩
      simpa only [add_sub_cancel_left] using
        ((hp (x + y) hn).mono (min_le_left _ q)).sub (hq.mono (min_le_right _ _))
  have e := volumeZ_scale hi hc.ne'
  rw [card_one, pow_one, abs_of_pos hc] at e
  symm
  refine e.trans ?_
  simpa only [add_comm _ x] using volumeZ_translate x (hf.integrable_volumeZ hs)

def kernel (b : ℝ) (t : K) : KC :=
  radialCutZ (-4 * b / 100) t • KC.phase (t ^ 2 / 2)

/-- Normalized integral with fixed kernel. -/
def response (b : ℝ) (B : K) (L g s : K → K) (f : K → KC) (x : K) :=
  ∫ᶻ t, kernel b t * core B L g s f x (x + tau B s x * t)

public theorem ofK_mul (x : K) (z : KC) : (x : KC) * z = x • z :=
  (Algebra.smul_def x z).symm

theorem Window.transform_response [ArcTheory] [ElemTheory] [IntegrationTheory] [OscTheory]
    (h : Window b B δ w L g s) (hf : PhaseBand S w f) (x) :
    transform B L g f x = (tau B s x : KC) * response b B L g s f x := by
  rw [h.clip_exact hf, affine x (h.tau_pos x), response, ofK_mul]
  · refine congrArg _ (integralZ_congr' fun t _ => ?_)
    rw [h.clip_norm, kernel, beam, h.front, smul_mul_assoc]
  · exact (lift_clip _).smul (lift_beam h.toAir hf.lifts _)
  · refine ⟨-S, fun y hn => support_beam (B := B) (L := L) (g := g) hf x y fun e => hn ?_⟩
    simp only [e, smul_zero]

/-! ## Taylor expansion -/

theorem kernel_lift (b : ℝ) : Lifts (kernel b) := by
  have l : Lifts (fun t : K => t ^ 2 / 2) := by
    simp only [div_eq_mul_inv]
    exact (LiftsOn.id.pow _).mul (.const _)
  exact (lifts_radialCutZ _).smul l.phase

theorem kernel_price (b : ℝ) (t : K) : Price 0 (kernel b t) :=
  ((price_radialCutZ _ _).smul (Price.phase _)).mono (by rw [add_zero])

theorem kernel_support {t : K} (h : kernel b t ≠ 0) : Price (-4 * b / 100) t :=
  radialCutZ_support (fun e => h (by rw [kernel, e, zero_smul]))

def weight (i : ℕ) (t : K) : KC :=
  KC.ofK ((i.factorial : K)⁻¹ * t ^ i)

def moment (b : ℝ) (i : ℕ) : KC :=
  ∫ᶻ t, kernel b t * weight i t

theorem moment_exact [ArcTheory] [ElemTheory] [OscTheory] (hb : 0 < b) :
    ExactPrice 0 (moment b 0) := by
  have hm : MorseZ (LinearMap.id : K →ₗ[K] K) := ⟨fun _ _ => rfl, fun _ => .rfl⟩
  have hcut := phaseBand_radialCutZ (A := K) (-4 * b / 100)
  have hneg : -4 * b / 100 < 0 := by linarith only [hb]
  have e : fresnelZ (LinearMap.id : K →ₗ[K] K) = fourierScale K • moment b 0 := by
    rw [fresnelZ_eq_volume hm hcut.lifts ⟨_, hcut.support⟩
      (fun t => (hcut.hol t).mono (disc_anti hneg.le))
      (fun _ ht => radialCutZ_one (ht.high hneg))]
    simp [kernel, quadZ, pairZ_k, pow_two, moment, weight]
  have ex := (ExactPrice.fourierScale K).inv.smul hm.exactPrice_fresnelZ
  rwa [e, inv_smul_smul₀ (fourierScale_pos K).ne', neg_zero, zero_add] at ex

/-- Jets in stationary length units. -/
def segment (x c : K) (f : K → KC) (i : ℕ) : KC :=
  KC.ofK (c ^ i) * iterZ i f x (fun _ => 1)

def packet (J : ℕ → KC) (n : ℕ) (t : K) : KC :=
  ∑ i ∈ Finset.range n, weight i t * J i

theorem Taylor [ArcTheory] {r q} {x c t : K} (hf : Hol f (disc r x))
    (hp : ∀ y, Price p (f y)) (hd : Price q (c * t)) (hq : r < q) (n : ℕ) :
    Price (p + n * (q - r)) (f (x + c * t) - packet (segment x c f) n t) := by
  have ha : HolAt f x := ⟨_, hf⟩
  have hd' : Price q (x + c * t - x) := by rwa [add_sub_cancel_left]
  have e : packet (segment x c f) n t =
      ∑ i ∈ Finset.range n, (i.factorial : K)⁻¹ • iterZ i f x (fun _ => x + c * t - x) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have he := ha.iterZ_dir_const_smul (n := i) (t * c) (fun _ => 1)
    simp only [smul_eq_mul, mul_one] at he
    rw [add_sub_cancel_left, mul_comm c t, he, weight, segment, ofK_mul, ofK_mul,
        ← smul_assoc, smul_eq_mul, mul_assoc, ← mul_pow, mul_smul]
  rw [e]
  exact hf.price_taylor_disc (fun y _ => hp y) (mem_disc.mpr (hd'.high hq)) hd' n

theorem packet_lift (J : ℕ → KC) (n : ℕ) : Lifts (packet J n) := by
  have hw (i) : Lifts (weight i) :=
    ((LiftsOn.const _).mul (LiftsOn.id.pow i)).ofK
  exact LiftsOn.sum fun i _ => (hw i).mul (.const _)

theorem packet_integral (J : ℕ → KC) (n : ℕ) :
    (∫ᶻ t, kernel b t * packet J n t) = ∑ i ∈ Finset.range n, moment b i * J i := by
  simp only [packet, Finset.mul_sum, ← mul_assoc]
  refine (integralZ_sum _ _ (fun i t => kernel b t * weight i t * J i)).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (map_integralZ volumeZ (fun t => kernel b t * weight i t)
    ((LinearMap.mul K KC).flip (J i))).symm

theorem kernel_eval [OscTheory] (hf : Lifts f) (hp : ∀ t, Price (-4 * b / 100) t → Price p (f t)) :
    Price (p + (-4 * b / 100)) (∫ᶻ t, kernel b t * f t) := by
  have hs (t) (hn : kernel b t * f t ≠ 0) : Price (-4 * b / 100) (t - 0) := by
    rw [sub_zero]
    exact kernel_support (left_ne_zero_of_mul hn)
  have ha (t) : Price p (kernel b t * f t) := by
    by_cases ht : kernel b t = 0
    · rw [ht, zero_mul]; exact Price.zero
    · exact ((kernel_price _ _).mul (hp t (kernel_support ht))).mono (by rw [zero_add])
  simpa only [card_one, Nat.cast_one, one_mul] using
    price_volumeZ_of_nonstationary (a := p) ((kernel_lift b).mul hf)
      hs (fun t ht => (ht (ha t)).elim)

/-- Explicit local expansion through order `n-1`. -/
def localPay (b : ℝ) (B : K) (L g s : K → K) (f : K → KC) (n : ℕ) (x : K) :=
  ∑ i ∈ Finset.range n, moment b i * segment x (tau B s x) (core B L g s f x) i

theorem localPay_one (x : K) : localPay b B L g s f 1 x = moment b 0 * f x := by
  simp [localPay, segment, iterZ_zero, core_center]

theorem Window.error [ArcTheory] [ElemTheory] [IntegrationTheory] [OscTheory]
    (h : Window b B δ w L g s) (hf : PhaseBand S w f) (hp : ∀ y, Price p (f y))
    {n : ℕ} (hn : 1 ≤ n) (x) :
    Price (p + n * (b / 50))
      (response b B L g s f x - localPay b B L g s f n x) := by
  let c := tau B s x
  let F := core B L g s f x
  let M := packet (segment x c F) n
  have l : Lifts (fun t => F (x + c * t) - M t) :=
    ((core_lift h.toAir hf.lifts x).comp
      ((LiftsOn.const x).add ((LiftsOn.const c).mul .id)) (Set.mapsTo_univ _ _)).sub (packet_lift _ _)
  have bp := h.amount
  have ha (t) (ht : Price (-4 * b / 100) t) :
      Price (p + n * (45 * b / 100 - 39 * b / 100)) (F (x + c * t) - M t) :=
    Taylor (h.core_hol hf x) (core_price hp x)
      (((h.tau_price x).mul ht).mono (by linarith only [bp, h.small]))
      (by linarith only [bp]) _
  have hprice := kernel_eval l ha
  simp only [M, mul_sub, integralZ_sub, packet_integral] at hprice
  exact hprice.mono (by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith only [mul_le_mul_of_nonneg_right hn' bp.le])

/-!
## Recipe calculus

We show each local correction is permitted syntax, not merely a function
with good estimates. In particular this gives a uniform prescription
among slope waveforms subject to possibly intricate coherence conditions.
-/

namespace Window

variable (h : Window b B δ w L g s)
include h

theorem sw : δ ≤ w := by linarith only [h.nonneg, h.shape]

theorem holo_s (x) : Hol s (disc w x) := (h.hol_s x).mono (disc_anti h.sw)

theorem root_lift : Lifts (fun x => (s x).sqrt⁻¹) :=
  h.lift_s.sqrt.inv (fun _ _ => (K.sqrt_pos.mpr (h.pos_s _)).ne')

variable [ArcTheory] [ElemTheory]

theorem root_hol (x) : Hol (fun y => (s y).sqrt⁻¹) (disc w x) := by
  have hs := h.s_low x
  have hm : Set.MapsTo s (disc w x) (disc δ (s x)) :=
    fun _ hy => mem_disc.mpr
      (((h.hol_s x).high_sub_disc (fun _ _ => h.price_s _)
        (disc_anti h.sw hy) mem_disc_self (mem_disc.mp hy)).mono (by linarith only [h.shape]))
  obtain ⟨q, hx⟩ := exists_exact hs.ne_zero
  refine ((hol_sqrt hs).comp (h.holo_s x) hm).inv (p := q / 2) fun y hy => ?_
  have he := hx.add ((mem_disc.mp (hm hy)).mono (hx.price.le hs))
  rw [add_sub_cancel] at he
  exact he.sqrt (h.pos_s y).le

/-- A recipe preserves the band (not necessarily the price!). -/
public theorem band [IntegrationTheory] [GenericTheory] (hf : PhaseBand S w f) (a : Recipe) :
    PhaseBand S w (a.run s f) := by
  induction a with
  | input => exact hf
  | add _ _ ha hc => exact ha.add hc
  | scale _ _ ha => exact ha.const_mul _
  | slope _ ha =>
    simp only [Recipe.run, ofK_mul]
    exact ha.smul_of_right h.lift_s h.holo_s
  | root _ ha =>
    simp only [Recipe.run, ofK_mul]
    exact ha.smul_of_right h.root_lift h.root_hol
  | dif _ ha => exact ha.difZ _

end Window

/-- Auxiliary syntax in the second variable `v`, keeping the station
`x` fixed. This makes differentiation very cheap. -/
inductive Layer
  | leaf (a : Recipe)
  | plus (u v : Layer)
  | times (c : KC) (u : Layer)
  | delta (u : Layer)    -- v-x
  | gap (u : Layer)      -- g(v)-g(x)
  | center (u : Layer) -- s(x), fixed

namespace Layer

@[simp] def eval (g s : K → K) (f : K → KC) (x : K) : Layer → K → KC
  | .leaf a => a.run s f
  | .plus u v => fun y => u.eval g s f x y + v.eval g s f x y
  | .times c u => fun y => c * u.eval g s f x y
  | .delta u => fun y => KC.ofK (y - x) * u.eval g s f x y
  | .gap u => fun y => KC.ofK (g y - g x) * u.eval g s f x y
  | .center u => fun y => KC.ofK (s x) * u.eval g s f x y

/-- Collapse to the diagonal, giving a recipe. -/
def recipe : Layer → Recipe
  | .leaf a => a
  | .plus u v => .add u.recipe v.recipe
  | .times c u => .scale c u.recipe
  | .delta _ | .gap _ => .scale 0 .input
  | .center u => .slope u.recipe

theorem diagonal (x : K) (u : Layer) :
    u.eval g s f x x = u.recipe.run s f x := by
  induction u <;> simp [recipe, *]

/-- Auxiliary: multiply by moving slope derivative (pushed down
through a layer). -/
def move : Layer → Layer
  | .leaf a => .leaf (.slope a)
  | .plus u v => .plus u.move v.move
  | .times c u => .times c u.move
  | .delta u => .delta u.move
  | .gap u => .gap u.move
  | .center u => .center u.move

theorem moving (x y : K) (u : Layer) :
    u.move.eval g s f x y = KC.ofK (s y) * u.eval g s f x y := by
  induction u with
  | leaf => rfl
  | plus _ _ ih ig => simp only [move, eval, ih, ig, mul_add]
  | times _ _ ih | delta _ ih | gap _ ih | center _ ih =>
    simp only [move, eval, ih]
    exact mul_left_comm ..

def D : Layer → Layer
  | .leaf a => .leaf (.dif a)
  | .plus u v => .plus u.D v.D
  | .times c u => .times c u.D
  | .delta u => .plus u (.delta u.D)
  | .gap u => .plus u.move (.gap u.D)
  | .center u => .center u.D

/-- Step differentiation including the dephasing factor, by
`D + iB(g-g(x)-s(x)(·-x))`. -/
def step (B : K) (u : Layer) : Layer :=
  .plus
    (.times (KC.I * B) (.plus (.gap u) (.times (-1) (.center (.delta u)))))
    u.D

def jet (B : K) : ℕ → Layer
  | 0 => .leaf .input
  | n + 1 => step B (jet B n)

variable [ArcTheory] [ElemTheory] [IntegrationTheory] [GenericTheory]
variable (h : Window b B δ w L g s) (hf : PhaseBand S w f)
include h hf

theorem derivative (x y) (u : Layer) :
    HasDifZ (u.eval g s f x) y 1 (u.D.eval g s f x y) := by
  induction u with
  | leaf a => exact (h.band hf a).hasDifZ y 1
  | plus _ _ h1 h2 => exact h1.add h2
  | times c _ ih =>
    simpa only [zero_mul, zero_add] using! (HasDifZ.const c).mul ih
  | delta _ ih =>
    simp only [D, eval, ofK_mul]
    simpa only [sub_zero, one_smul] using (HasDifZ.id.sub (.const x)).smul ih
  | gap _ ih =>
    simp only [D, eval, moving, ofK_mul]
    simpa only [sub_zero] using ((h.d_g y).sub (.const (g x))).smul ih
  | center _ ih =>
    simpa only [zero_mul, zero_add] using! (HasDifZ.const (s x : KC)).mul ih

theorem step_eq (x y) (u : Layer) :
    difZ (fun z => dephase B L g s x z * u.eval g s f x z) y 1 =
      dephase B L g s x y * (u.step B).eval g s f x y := by
  have hd := ((HasDifZ.const B).mul (h.d_remainder x y)).phase
  simp only [zero_mul, zero_add, KC.ofK_mul] at hd
  refine ((hd.mul (derivative h hf x y u)).difZ).trans ?_
  simp only [step, eval, curve, KC.ofK_sub, KC.ofK_mul, dephase]
  rw [mul_add]
  congr 1
  simp only [one_mul, neg_mul, ← sub_eq_add_neg, ← mul_assoc,
    ← sub_mul]

/-- The layer computed after repeated differentiation. -/
theorem jet_eq (x) (i) (y) :
    iterZ i (core B L g s f x) y (fun _ => 1) =
      dephase B L g s x y * (jet B i).eval g s f x y := by
  induction i generalizing y with
  | zero => rw [iterZ_zero]; rfl
  | succ i ih =>
    simp only [iterZ_succ, ih, jet]
    exact step_eq h hf x y (jet B i)

theorem jet_center (x) (i) :
    iterZ i (core B L g s f x) x (fun _ => 1) =
      (jet B i).recipe.run s f x := by
  rw [jet_eq h hf, diagonal]
  simp [dephase, remainder]

end Layer

namespace Recipe

def zero : Recipe := .scale 0 .input

theorem run_zero (x) : zero.run s f x = 0 := zero_mul _

/-- Recipe composition. No differentiability needed. -/
def comp (u v : Recipe) : Recipe :=
  match u with
  | .input => v
  | .add a c => .add (a.comp v) (c.comp v)
  | .scale c a => .scale c (a.comp v)
  | .slope a => .slope (a.comp v)
  | .root a => .root (a.comp v)
  | .dif a => .dif (a.comp v)

theorem run_comp (u v : Recipe) :
    (u.comp v).run s f = u.run s (v.run s f) := by
  induction u <;> simp only [comp, run, *]

def resize (B : K) (u : Recipe) : ℕ → Recipe
  | 0 => u
  | i + 1 => .scale (KC.ofK B.sqrt⁻¹) (.root (resize B u i))

theorem run_resize (u : Recipe) (i : ℕ) (x) :
    (resize B u i).run s f x = KC.ofK (tau B s x ^ i) * u.run s f x := by
  induction i with
  | zero => simp [resize]
  | succ i ih =>
    simp only [resize, run, ih, pow_succ', tau, mul_inv, KC.ofK_mul, mul_assoc]

/-- The expansion, all the way from dephasing through summing moments. -/
def expand (b : ℝ) (B : K) : ℕ → Recipe
  | 0 => zero
  | i + 1 =>
    .add (expand b B i)
      (.scale (moment b i) (resize B (Layer.jet B i).recipe i))

theorem run_expand [ArcTheory] [ElemTheory] [IntegrationTheory] [GenericTheory]
    (h : Window b B δ w L g s) (hf : PhaseBand S w f) (n) (x) :
    (expand b B n).run s f x = localPay b B L g s f n x := by
  unfold localPay
  induction n with
  | zero => simp [expand, run_zero]
  | succ n ih =>
    simp only [expand, run, ih, Finset.sum_range_succ, run_resize, segment, Layer.jet_center h hf]

end Recipe

/-!
## Inverting

We correct the expansion by a finite Neumann-type construction.

A normalized target `f` asks for a waveform whose response (transform
divided by `tau`) hits `moment 0 * f`. The waveform `f` itself is a
first attempt. At desired precision determining `n`, take its expansion.
The new residual target is thus `f - (moment 0)⁻¹ * expansion n`.
It is smaller by one step in precision: indeed, using only the first term
in the expansion would leave nothing.

So we need one less step of relative accuracy to settle this residual.
-/

def Recipe.residual (b : ℝ) (B : K) (n : ℕ) : Recipe :=
  .add .input (.scale (-(moment b 0)⁻¹) (.expand b B n))

def Recipe.sweep (b : ℝ) (B : K) : ℕ → Recipe
  | 0 => .zero
  | n + 1 =>
    .add .input ((sweep b B n).comp (.residual b B (n + 1)))

structure Success (b : ℝ) (B : K) (L g s : K → K) (f : K → KC)
    (p : ℝ) (n : ℕ) (v : K → KC) : Prop where
  small (x) : Price p (v x)
  accuracy (x) : Price (p + n * (b / 50)) (response b B L g s v x - moment b 0 * f x)

theorem response_zero (x) : response b B L g s 0 x = 0 := by
  simp [response, core]

theorem response_add (v v' : K → KC) (x) :
    response b B L g s (fun z => v z + v' z) x =
      response b B L g s v x + response b B L g s v' x := by
  simp only [response, core, mul_add, integralZ_add]

variable [ArcTheory] [ElemTheory] [IntegrationTheory] [GenericTheory] [OscTheory]

namespace Window
variable (h : Window b B δ w L g s) (hf : PhaseBand S w f)
include h hf

theorem residual_eq (n : ℕ) (x) :
    moment b 0 * (Recipe.residual b B n).run s f x =
      moment b 0 * f x - localPay b B L g s f n x := by
  simp only [Recipe.residual, Recipe.run, Recipe.run_expand h hf,
    neg_mul, ← sub_eq_add_neg, mul_sub, mul_inv_cancel_left₀ (moment_exact h.amount).ne_zero]

variable (hp : ∀ x, Price p (f x))
include hp

theorem residual_price {n : ℕ} (hn : 1 ≤ n) (x) :
    Price (p + b / 50) ((Recipe.residual b B n).run s f x) := by
  have h₁ := (h.error hf hp (n := 1) le_rfl x).sub_symm
  rw [localPay_one, Nat.cast_one, one_mul] at h₁
  have h₂ := h.error hf hp hn x
  have hs := h₁.sub_trans (h₂.mono (by
    apply add_le_add le_rfl
    exact le_mul_of_one_le_left (by linarith only [h.amount]) (by exact_mod_cast hn)))
  have he := moment_exact h.amount
  rw [← h.residual_eq hf] at hs
  simpa only [inv_mul_cancel_left₀ he.ne_zero, neg_zero, zero_add] using he.inv.price.mul hs

theorem success (n : ℕ) :
    Success b B L g s f p n ((Recipe.sweep b B n).run s f) := by
  induction n generalizing p f with
  | zero =>
    rw [Recipe.sweep, show Recipe.zero.run s f = 0 from funext Recipe.run_zero]
    refine ⟨fun _ => Price.zero, fun x => ?_⟩
    rw [response_zero, zero_sub, Nat.cast_zero, zero_mul, add_zero]
    exact (((moment_exact h.amount).price.mul (hp x)).mono (by rw [zero_add])).neg
  | succ n ih =>
    have hz := ih (h.band hf _) (h.residual_price hf hp (n := n + 1) (Nat.succ_pos n))
    simp only [Recipe.sweep, Recipe.run, Recipe.run_comp]
    refine ⟨fun x => (hp x).add ((hz.small x).mono (by linarith only [h.amount])), fun x => ?_⟩
    have he := hz.accuracy x
    rw [h.residual_eq hf,
      show p + b / 50 + n * (b / 50) = p + (n + 1 : ℕ) * (b / 50) by push_cast; ring] at he
    have hs := (h.error hf hp (Nat.succ_pos n) x).add he
    rw [response_add]
    rwa [sub_add_sub_comm, add_sub_cancel] at hs

end Window

/-- Normalizing a desired target as input to the sweep. -/
def Recipe.prelude (b : ℝ) (B : K) : Recipe :=
  .scale (moment b 0)⁻¹ (.scale (B.sqrt : KC) (.slope (.root .input)))

omit [ArcTheory] [ElemTheory] [IntegrationTheory] [GenericTheory] [OscTheory] in
theorem Window.prelude (h : Window b B δ w L g s) (x) :
    (Recipe.prelude b B).run s f x =
      (moment b 0)⁻¹ * (KC.ofK (tau B s x)⁻¹ * f x) := by
  have he : s x * (s x).sqrt⁻¹ = (s x).sqrt := by
    conv_lhs =>
      lhs
      rw [← K.sq_sqrt (h.pos_s x).le, pow_two]
    rw [mul_assoc, mul_inv_cancel₀ (K.sqrt_pos.mpr (h.pos_s x)).ne', mul_one]
  simp only [Recipe.prelude, Recipe.run, tau, inv_inv]
  rw [KC.ofK_mul, ← mul_assoc (s x : KC), ← KC.ofK_mul, he, mul_assoc]

/-- Uniform waveform recipe for prescribed price improvement. -/
theorem invert (hb : 0 < b) (hB : 0 < B) (he : ExactPrice (-b) B)
    (q : ℝ) : ∃ a, Inverts b B q a := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((q + b / 64) / (b / 50))
  have ht := ((div_lt_iff₀ (by positivity : 0 < b / 50)).mp hn).le
  refine ⟨(Recipe.sweep b B n).comp (Recipe.prelude b B), ?_⟩
  intro δ S w p L g s f hδ hsmall hshape hwide ha hf hp
  have h : Window b B δ w L g s := ⟨ha, hb, hB, he, hδ, hsmall, hshape, hwide⟩
  have pp (x) : Price (p - b / 2 - δ / 2) ((Recipe.prelude b B).run s f x) := by
    rw [h.prelude]
    exact ((moment_exact hb).inv.price.mul ((h.tau_inv_price x).ofK.mul (hp x))).mono
      (le_of_eq (by ring))
  have hz := h.success (h.band hf _) pp n
  rw [Recipe.run_comp]
  have hband := h.band (h.band hf (.prelude b B)) (.sweep b B n)
  refine ⟨hband, hz.small, fun x => ?_⟩
  rw [h.transform_response hband]
  have ec := hz.accuracy x
  rw [h.prelude, mul_inv_cancel_left₀ (moment_exact hb).ne_zero] at ec
  have e := ((h.tau_price x).ofK.mul ec).mono (q := p + q) (by linarith only [ht, hsmall])
  rwa [mul_sub, ← mul_assoc, ← KC.ofK_mul, mul_inv_cancel₀ (h.tau_pos x).ne',
    KC.ofK_one, one_mul] at e

end Synth
end

/-!
# Polarization-column estimates

For the dual column in either dictionary we use a test polarization.
We know its response exactly on planar data. The following argument
lets us use slightly different data in the row, and even gives us
Lipschitz control over further changes. (Used in particular in comparing
the offset to the centered payment.)

* Flat response: invoke the regularity of the tree operation.
* Frame change: row formula. In the optical case we want the joint
  row (two complementary labels); we expand the polarization explicitly.
* Pay: bounds. The small loss came from changing to a near-flat
  situation; the flat row regularity itself costs nothing.
-/

section
namespace Synth

open ZoomCalc Ext.Tree Gen
open scoped Matrix

variable [Zoom]

namespace Alignment

/-! ## Flat response

Ternary relation. Real data `a`, and two versions `x y` of perturbed data,
at coarse (`q`) precision from the real data and fine (`p`) precision
from each other. -/

structure Resolution where
  q : ℝ
  p : ℝ
  pos : 0 < q
  le : q ≤ p

structure T (r : Resolution) (a : ℝ) (x y : K) : Prop where
  coarse : Price r.q (x - K.real a)
  fine : Price r.p (x - y)

variable {r : Resolution}

namespace T
variable {a b : ℝ} {x y u v : K}

theorem price (h : T r a x y) : Price 0 x := by
  simpa only [sub_add_cancel] using
    (h.coarse.mono r.pos.le).add (Price.real a)

theorem swap (h : T r a x y) : T r a y x :=
  ⟨(h.fine.sub_symm.mono r.le).sub_trans h.coarse, h.fine.sub_symm⟩

theorem real (a : ℝ) : T r a (K.real a) (K.real a) :=
  ⟨by simp, by simp⟩

theorem cast (h : K.real a = x) : T r a x x := h ▸ real _

theorem zero : T r 0 0 0 := cast (map_zero _)
theorem one : T r 1 1 1 := cast (map_one _)
theorem half : T r EE.half EE.half EE.half := cast (EE.map_half K.real)

theorem add (h : T r a x y) (g : T r b u v) : T r (a + b) (x + u) (y + v) where
  coarse := by
    rw [map_add, add_sub_add_comm]
    exact h.coarse.add g.coarse
  fine := by
    rw [add_sub_add_comm]
    exact h.fine.add g.fine

theorem neg (h : T r a x y) : T r (-a) (-x) (-y) where
  coarse := by
    rw [map_neg, neg_sub_neg]
    exact h.coarse.sub_symm
  fine := by
    rw [neg_sub_neg]
    exact h.fine.sub_symm

theorem sub (h : T r a x y) (g : T r b u v) : T r (a - b) (x - u) (y - v) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem mul_aux {p : ℝ} (h : Price p (x - y)) (g : Price p (u - v))
    (hx : Price 0 x) (hv : Price 0 v) : Price p (x * u - y * v) := by
  refine Price.sub_trans (b := x * v) ?_ ?_
  · rw [← mul_sub]
    exact (hx.mul g).mono (by rw [zero_add])
  · rw [← sub_mul]
    exact (h.mul hv).mono (by rw [add_zero])

theorem mul (h : T r a x y) (g : T r b u v) : T r (a * b) (x * u) (y * v) where
  coarse := by
    rw [map_mul]
    exact mul_aux h.coarse g.coarse h.price (Price.real b)
  fine := mul_aux h.fine g.fine h.price g.swap.price

theorem div_two (h : T r a x y) : T r (a / 2) (x / 2) (y / 2) := by
  simp only [div_eq_mul_inv]
  exact h.mul (cast (by rw [map_inv₀, map_ofNat]))

theorem low (h : T r a x y) (ha : a ≠ 0) : Low 0 x := by
  simpa only [add_sub_cancel] using
    (ExactPrice.real ha).low.add (h.coarse.high r.pos)

theorem inv_aux {p : ℝ} (h : Price p (x - y)) (hx : Low 0 x) (hy : Low 0 y) :
    Price p (x⁻¹ - y⁻¹) := by
  rw [inv_sub_inv hx.ne_zero hy.ne_zero]
  exact (h.sub_symm.div (hx.mul hy)).mono (by simp)

theorem inv (h : T r a x y) (ha : a ≠ 0) : T r a⁻¹ x⁻¹ y⁻¹ where
  coarse := by
    rw [map_inv₀]
    exact inv_aux h.coarse (h.low ha) (ExactPrice.real ha).low
  fine := inv_aux h.fine (h.low ha) (h.swap.low ha)

/-- Wiring to tree regularity. -/
def rel (r : Resolution) : EE.Rel (Unit → ℝ) (Bool → K) where
  r _ f g := T r (f ()) (g true) (g false)
  mono h _ := h
  add := add
  mul := mul
  neg := neg
  zero := zero
  one := one
  half := half

theorem via {n} {f : Unit → ℝ} {g : Bool → K} (h : (rel r).r n f g) :
    T r (f ()) (g true) (g false) := h

end T

namespace T

variable {ι : Type} {a b : ι → ℝ} {x y u v : ι → K}

theorem sum {s : Finset ι} (h : ∀ i, T r (a i) (x i) (y i)) :
    T r (∑ i ∈ s, a i) (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, Finset.sum_empty]
    exact zero
  | insert i _ hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i).add ih

theorem dot [Fintype ι]
    (h : ∀ i, T r (a i) (x i) (y i)) (g : ∀ i, T r (b i) (u i) (v i)) :
    T r (a ⬝ᵥ b) (x ⬝ᵥ u) (y ⬝ᵥ v) :=
  sum fun i => (h i).mul (g i)

end T

/-! ### Flat Rosen data -/

open SW.Rosen

theorem map_oneV (i : Fin 2) :
    K.real ∘ (1 : M2 ℝ) i = (1 : M2 K) i := by
  funext j
  simp [Matrix.one_apply]

theorem map_metric : (metric 1).map K.real = metric 1 := by
  rw [Gen.Functor.map_metric]
  exact congrArg metric (Matrix.ext fun i => congrFun (map_oneV i))

theorem map_inv : (metric 1)⁻¹.map K.real = (metric 1)⁻¹ := by
  rw [← map_metric]
  change K.real.mapMatrix (metric 1)⁻¹ = (K.real.mapMatrix (metric 1))⁻¹
  rw [Matrix.inv_def, Matrix.inv_def, ← K.real.map_adjugate, ← K.real.map_det,
    Series.mapMatrix_smul]
  simp

theorem map_det : K.real (metric 1).det = (metric 1).det := by
  rw [K.real.map_det, ← map_metric]
  rfl

namespace T
variable {a : V2 ℝ} {x y : V2 K}

theorem vec_imp {b c : ℝ} {u v z w : K} (hb : T r b u v)
    (h : ∀ i, T r (a i) (x i) (y i)) (hc : T r c z w) (i) :
    T r (vec b a c i) (vec u x z i) (vec v y w i) := by
  fin_cases i
  exact hb
  exact h 0
  exact h 1
  exact hc

theorem gauge_imp (i) : T r (gauge 1 i) (gauge 1 i) (gauge 1 i) :=
  vec_imp one (fun _ => zero) zero i

theorem co_imp (h : ∀ i, T r (a i) (x i) (y i)) (i j) :
    T r (co 1 1 a i j) (co 1 1 x i j) (co 1 1 y i j) := by
  have h1 (j) : T r ((1 : M2 ℝ) i j) ((1 : M2 K) i j) ((1 : M2 K) i j) :=
    cast (congrFun (map_oneV i) j)
  simp only [co, Matrix.transpose_one, Matrix.one_mulVec]
  exact vec_imp zero h1 (dot h1 h) j

theorem pol_imp (h : ∀ i, T r (a i) (x i) (y i)) (j k l) :
    T r (pol 1 1 a j k l) (pol 1 1 x j k l) (pol 1 1 y j k l) := by
  unfold pol SW.pols
  split
  · exact ((co_imp h 0 k).mul (co_imp h 0 l)).sub ((co_imp h 1 k).mul (co_imp h 1 l))
  · exact ((co_imp h 0 k).mul (co_imp h 1 l)).add ((co_imp h 1 k).mul (co_imp h 0 l))

end T

variable {σ : Type}

structure Flat (r : Resolution) (u w : σ → ℝ)
    (t : Bool → σ → V2 K) (v : Bool → σ → K) : Prop where
  vel (i j) : T r (line u i j) (t true i j) (t false i j)
  weight (i) : T r (w i) (v true i) (v false i)

variable {u w : σ → ℝ} {t : Bool → σ → V2 K} {v : Bool → σ → K}

namespace Flat

variable (hf : Flat r u w t v)
local notation "p" => momenta 1 (line u) w
local notation "p'" => fun z => momenta 1 (t z) (v z)
include hf

theorem momentum (i j) : T r (p i j) (p' true i j) (p' false i j) := by
  simp only [momenta, SW.Rosen.mom, SW.Rosen.omega, Matrix.one_mulVec,
    Pi.smul_apply, smul_eq_mul]
  exact (hf.weight i).mul (T.vec_imp T.one (hf.vel i)
    (T.half.mul (T.dot (hf.vel i) (hf.vel i))) j)

theorem total (I : Finset σ) (j) :
    T r (Tree.mom p I j) (Tree.mom (p' true) I j) (Tree.mom (p' false) I j) := by
  simp only [Tree.mom, Finset.sum_apply]
  exact T.sum fun i => hf.momentum i j

variable (L : Finset σ)

theorem inputs (k : Word σ) :
    AcrossInputs (T.rel r) L (fun _ => basis 1 1 (line u) k) (fun z => basis 1 1 (t z) k) :=
  fun i _ => T.pol_imp (hf.vel i) (k i)

theorem across :
    Across (T.rel r) L (fun _ => metric 1) (fun _ => metric 1) (fun _ => p) p' where
  metric i j := T.cast (Matrix.ext_iff.mpr map_metric i j)
  di := T.cast (by rw [map_inv₀, map_det])
  unit := T.cast (by rw [map_mul, map_inv₀, map_det])
  momenta i _ := hf.momentum i

theorem hard {D} (h : Hard (metric 1) p L D) :
    AcrossHard (T.rel r) L (fun _ => metric 1) (fun _ => metric 1) (fun _ => p) p' D :=
  fun I hI hD hc =>
    (T.dot (hf.total I) (fun i => T.dot
      (fun j => T.cast (Matrix.ext_iff.mpr map_inv i j)) (hf.total I))).inv (h I hI hD hc)

omit hf [Zoom] in
theorem longitudinal (I : Finset σ) : Tree.mom p I ⬝ᵥ gauge 1 = ∑ i ∈ I, w i := by
  have h (x : V ℝ) : x ⬝ᵥ gauge 1 = x 0 := by
    simp [dotProduct, Fin.sum_univ_succ, gauge, SW.Rosen.vec]
  rw [h, Tree.mom, Finset.sum_apply]
  exact Finset.sum_congr rfl (fun i _ => mul_one (w i))

variable [Fintype σ]

theorem gauge (h : Gen.Bright L u w) :
    AcrossGauge (T.rel r) L (fun _ => ray p (gauge 1))
      (fun z => ray (p' z) (gauge 1)) {I | I ⊂ L} :=
  fun I _ hI hc i =>
    ((T.dot (hf.total I) T.gauge_imp).inv (by
      rw [longitudinal]; exact h.sep I hI (Finset.card_pos.mp (by omega))
    )).mul (T.gauge_imp i)

variable [Theory]

theorem bright (hc : 2 ≤ L.card) (h : Bright L u w) (k) :
    T r (opticRow 1 1 1 (line u) w L k)
      (opticRow 1 1 1 (t true) (v true) L k)
      (opticRow 1 1 1 (t false) (v false) L k) :=
  T.via (f := _) (g := _) <| (hf.across L).acrossOptic (hf.inputs L k) (hf.hard L h.hard)
    (u := fun _ => SW.Rosen.gauge 1) (u' := fun _ => SW.Rosen.gauge 1)
    T.gauge_imp (hf.gauge L h) hc

variable {S : Set (σ → ℤ)}

theorem action (h : Physical u w S) (k) :
    T r (row 1 1 1 (line u) w Finset.univ k)
      (row 1 1 1 (t true) (v true) Finset.univ k)
      (row 1 1 1 (t false) (v false) Finset.univ k) :=
  T.via (f := _) (g := _) <| (hf.across Finset.univ).amp (hf.inputs _ k) (hf.hard _ h.hard)

theorem optic [DecidableEq σ] (hc : 2 ≤ L.card) (hc' : 2 ≤ Lᶜ.card)
    (h : Optical L u w S) {c : ℝ} {b : Bool → V2 K}
    (hb : ∀ i, T r (![c, 0] i) (b true i) (b false i)) (k) :
    T r (c ^ 2 / 2 * opticRow 1 1 1 (line u) w L k * opticRow 1 1 1 (line u) w Lᶜ k)
      (opticPay L 1 1 1 (t true) (v true) (b true) k)
      (opticPay L 1 1 1 (t false) (v false) (b false) k) := by
  have he : T r (c ^ 2) (stretch 1 (b true)) (stretch 1 (b false)) := by
    simp only [stretch, Matrix.one_mulVec]
    rw [show c ^ 2 = ![c, 0] ⬝ᵥ ![c, 0] by simp [pow_two, dotProduct, Fin.sum_univ_succ]]
    exact T.dot hb hb
  exact (he.div_two.mul (hf.bright L hc h.left k)).mul (hf.bright Lᶜ hc' h.right k)

end Flat

/-! ## Frame change -/

variable [Fintype σ]

section Multi

variable {A : Type} [AddCommMonoid A] [Module K A]
variable {f g : (σ → A) → K}

/-- `Multi` property on all legs gives an honest multilinear map. -/
def multiMap (h : Multi K Finset.univ f) :
    MultilinearMap K (fun _ : σ => A) K where
  toFun := f
  map_update_add' m i x y := by
    conv_rhs =>
      lhs; rw [← one_smul K (f _)]
    conv_rhs =>
      rhs; rw [← one_smul K (f _)]
    exact h.lin (Finset.mem_univ i) (by simp) (fun j _ hj => by simp [hj])
  map_update_smul' m i c x := by
    rw [← add_zero (c • f _), ← zero_smul K (f m)]
    exact h.lin (Finset.mem_univ i) (by simp) (fun j _ hj => by simp [hj])

variable [DecidableEq σ]

/-- Joint multilinearity of the product of complementary responses. -/
theorem joint {I : Finset σ} (hf : Multi K I f) (hg : Multi K Iᶜ g) :
    Multi K Finset.univ (fun x => f x * g x) where
  congr h := by
    have e := funext (fun i => h i (Finset.mem_univ i))
    rw [e]
  lin {a b c i} _ {s t} h hrest := by
    have hn j := hrest j (Finset.mem_univ j)
    simp only [smul_eq_mul]
    by_cases hi : i ∈ I
    · have hne j (hj : j ∈ Iᶜ) : j ≠ i := by
        rintro rfl
        exact Finset.mem_compl.mp hj hi
      rw [hf.lin hi h (fun j _ => hn j),
          hg.congr (fun j hj => (hn j (hne j hj)).1),
          hg.congr (fun j hj => (hn j (hne j hj)).2),
          add_mul, smul_eq_mul, smul_eq_mul, mul_assoc, mul_assoc]
    · have hne j (hj : j ∈ I) : j ≠ i := by
        rintro rfl
        exact hi hj
      rw [hg.lin (Finset.mem_compl.mpr hi) h (fun j _ => hn j),
          hf.congr (fun j hj => (hn j (hne j hj)).1),
          hf.congr (fun j hj => (hn j (hne j hj)).2),
          mul_add, smul_eq_mul, smul_eq_mul,
          mul_left_comm _ s, mul_left_comm (f c) t]

/-- Testing on a product polarization. -/
theorem test (h : Multi K Finset.univ f) (Q : M2 K) (k : Word σ) (m : σ → Fin 2 → A) :
    f (fun i => ∑ j, Q j (k i) • m i j) =
      ∑ l : Word σ, spinMat Finset.univ Q l k * f (fun i => m i (l i)) := by
  refine ((multiMap h).map_sum (fun i j => Q j (k i) • m i j)).trans ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [spinMat, Matrix.of_apply, Finset.mem_univ, ite_true]
  exact (multiMap h).map_smul_univ (fun i => Q (l i) (k i)) (fun i => m i (l i))

end Multi

variable {Γ G E : M2 K}

section Laws
variable [Theory] [DecidableEq σ]
variable {t t' : σ → V2 K} {w : σ → K}
variable {s : K} {Q : M2 K} {J : M K}

theorem action_frame (h : RowFacts Γ G E Finset.univ t t' w s Q J) :
    (spinMat Finset.univ Q)ᵀ *ᵥ row Γ G E t' w Finset.univ =
      s • row 1 1 1 t w Finset.univ := by
  funext k
  exact (test (treeFacts (metric Γ) (momenta G t' w) _).multi_amp Q k
    (fun i => pol Γ E (t' i))).symm.trans (h.test k)

variable {I : Finset σ}

theorem joint_frame
    (h : RowFacts Γ G E I t t' w s Q J) (hc : 2 ≤ I.card)
    (h' : RowFacts Γ G E Iᶜ t t' w s Q J) (hc' : 2 ≤ Iᶜ.card) (k) :
    ∑ l, spinMat Finset.univ Q l k *
      (opticRow Γ G E t' w I l * opticRow Γ G E t' w Iᶜ l) =
      (s⁻¹ * opticRow 1 1 1 t w I k) * (s⁻¹ * opticRow 1 1 1 t w Iᶜ k) := by
  have facts := treeFacts (metric Γ) (momenta G t' w)
  rw [← h.optic_test hc k, ← h'.optic_test hc' k]
  exact (test (joint
    ((facts I).multi_optic (gauge 1) hc)
    ((facts Iᶜ).multi_optic (gauge 1) hc')) Q k
    (fun i => pol Γ E (t' i))).symm

theorem optic_frame
    (h : RowFacts Γ G E I t t' w s Q J) (hc : 2 ≤ I.card)
    (h' : RowFacts Γ G E Iᶜ t t' w s Q J) (hc' : 2 ≤ Iᶜ.card)
    {b b' : V2 K} (hb : stretch G b' = s * stretch 1 b) (hs : s ≠ 0) :
    (spinMat Finset.univ Q)ᵀ *ᵥ opticPay I Γ G E t' w b' =
      s⁻¹ • opticPay I 1 1 1 t w b := by
  funext k
  have alg (x y z : K) :
      s⁻¹ * (z / 2 * x * y) = s * z / 2 * ((s⁻¹ * x) * (s⁻¹ * y)) := by
    field_simp
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.smul_apply,
    opticPay, smul_eq_mul, hb]
  rw [alg, ← joint_frame h hc h' hc' k, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_assoc (_ / _) _ _, mul_left_comm]

end Laws

/-! ## Paying -/

theorem orth_price {ι : Type} [Fintype ι] [DecidableEq ι] {Q : Matrix ι ι K}
    (h : Qᵀ * Q = 1) : Price 0 Q := by
  intro i j
  have e : ∑ i, Q i j ^ 2 = 1 := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, pow_two] using
      Matrix.ext_iff.mpr h j j
  have b : Q i j ^ 2 ≤ 1 ^ 2 := by
    rw [one_pow, ← e]
    exact Finset.single_le_sum (f := fun i => Q i j ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ i)
  exact Price.one.of_abs_le (sq_le_sq.mp b)

variable {a d : V2 K} {g yaw p : ℝ}

def zoom (hl : Lens g yaw Γ G E a d) (hp : yaw ≤ p) : Resolution where
  q := yaw - 6 * g
  p := p - 6 * g
  pos := by linarith only [hl.gap, hl.nonneg]
  le := sub_le_sub_right hp _

structure Invoice [DecidableEq σ] (g yaw p : ℝ)
    (col x y : Word σ → K) : Prop where
  dual : Dual (10 ^ 9 * g) yaw col x
  diff : Price (p - 10 ^ 9 * g) (x - y)

section Payment

variable [DecidableEq σ]

theorem spin_eq (k : Word σ) :
    spin G E d k = spinMat Finset.univ (turn G E d) k 0 := by
  simp [spin, spinMat]

theorem calibrate {x f : Word σ → K} {μ ν : K}
    (he : (spinMat Finset.univ (turn G E d))ᵀ *ᵥ x = μ • f)
    (hs : ν * μ = 1) {b : ℝ} (hb : b ≠ 0) :
    (∑ k, x k * (K.real b⁻¹ * ν * spin G E d k)) - 1 =
      K.real b⁻¹ * (f 0 - K.real b) := by
  have m : ∑ k, spin G E d k * x k = μ * f 0 := by
    simp only [spin_eq]
    exact congrFun he 0
  rw [mul_sub, ← map_mul, inv_mul_cancel₀ hb, map_one]
  congr 1
  calc
    _ = K.real b⁻¹ * ν * (∑ k, spin G E d k * x k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [mul_comm (x k), mul_assoc]
    _ = _ := by rw [m, mul_assoc, ← mul_assoc ν, hs, one_mul]

/-- Paired-response bound interpolating between row regularity on the flat
side and an exact orthogonal transformation. -/
theorem payment [Gen.Frame] (hl : Lens g yaw Γ G E a d) (hp : yaw ≤ p)
    (base : Word σ → ℝ) (f X : Bool → Word σ → K)
    {μ ν : K} (hμ : Price (-(3 * g)) μ) (hν : Price (-(3 * g)) ν) (hs : ν * μ = 1)
    (hb : base 0 ≠ 0)
    (he : ∀ z, (spinMat Finset.univ (turn G E d))ᵀ *ᵥ X z = μ • f z)
    (hf : ∀ k, T (zoom hl hp) (base k) (f true k) (f false k)) :
    Invoice g yaw p (fun k => K.real (base 0)⁻¹ * ν * spin G E d k) (X true) (X false) := by
  let Q := spinMat (Finset.univ : Finset σ) (turn G E d)
  have hQ : Qᵀ * Q = 1 := (hl.frameFacts a).spin_orthogonal _
  have hX (z) : X z = Q *ᵥ μ • f z := by
    rw [← he, Matrix.mulVec_mulVec, show Q * Qᵀ = 1 from mul_eq_one_comm.mp hQ,
      Matrix.one_mulVec]
  have hQp := orth_price hQ
  have hg := hl.nonneg
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro k
    rw [spin_eq]
    exact (((Price.real _).mul hν).mul (hQp k 0)).mono (by linarith only [hg])
  · rw [hX]
    have h0 : Price 0 (f true) := fun k => (hf k).price
    exact (hQp.mulVec (hμ.smul h0)).mono (by linarith only [hg])
  · rw [calibrate (he true) hs hb]
    exact ((Price.real _).mul (hf 0).coarse).mono (by
      simp only [zoom]; linarith only [hg])
  · rw [hX, hX false, ← Matrix.mulVec_sub, ← smul_sub]
    have h0 : Price (p - 6 * g) (f true - f false) := fun k => (hf k).fine
    exact (hQp.mulVec (hμ.smul h0)).mono (by linarith only [hg])

end Payment

section Cost

variable (hl : Lens g yaw Γ G E a d)
include hl

theorem stretch_price : Price (-(3 * g)) (stretch G d) := by
  rw [show -(3 * g) = -g + (-g + -g) by ring]
  exact Price.sum (s := Finset.univ) fun i _ => (hl.dir i).mul ((hl.upper.mulVec hl.dir) i)

theorem reciprocal_price : Price (-(3 * g)) (stretch G d)⁻¹ :=
  hl.inv_stretch.mono (by linarith only [hl.nonneg])

theorem rot_price : Price (-g + -g) (rot E d) := by
  have hb : Price (-g) Eᵀ := fun i j => hl.basis j i
  have h := hb.mulVec hl.dir
  intro i j
  fin_cases i <;> fin_cases j
  exact h 0
  exact (h 1).neg
  exact h 1
  exact h 0

theorem inverse_price [Gen.Frame] : Price (-(6 * g)) (boost Γ E d)⁻¹ := by
  rw [(hl.frameFacts a).boost_inverse]
  have hb : Price (-g + -g + (-g + -g)) (boost Γ E d)ᵀ :=
    fun i j => ((hl.gamma.mul hl.basis).mul (rot_price hl)) j i
  exact (hl.inv_stretch.smul (hb.mul hl.upper)).mono (by apply le_of_eq; ring)

end Cost

variable [Gen.Frame]
variable (hl : Lens g yaw Γ G E a d) (hp : yaw ≤ p)
local notation "L" => boost Γ E d

include hl

theorem iso (x : V2 K) : L *ᵥ L⁻¹ *ᵥ x = x := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ?_, Matrix.one_mulVec]
  exact isUnit_iff_ne_zero.mpr (hl.frameFacts a).det_ne

theorem line_inverse (c : ℝ) :
    L⁻¹ *ᵥ K.real c • d = K.real ∘ ![c, 0] := by
  have h := hl.frameFacts a
  rw [← h.axis, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.det_ne), Matrix.one_mulVec]
  funext i
  fin_cases i
  rfl
  exact (map_zero _).symm

theorem axial {c : ℝ} {x y : V2 K} (hc : Price yaw (x - K.real c • d)) (hp' : Price p (x - y))
    (i) : T (zoom hl hp) (![c, 0] i) ((L⁻¹ *ᵥ x) i) ((L⁻¹ *ᵥ y) i) := by
  have hinv := inverse_price hl
  have h0 : Price (yaw - 6 * g) ((L⁻¹ *ᵥ x) - K.real ∘ ![c, 0]) := by
    rw [← line_inverse hl, ← Matrix.mulVec_sub, sub_eq_add_neg, add_comm]
    exact hinv.mulVec hc
  have h1 : Price (p - 6 * g) ((L⁻¹ *ᵥ x) - L⁻¹ *ᵥ y) := by
    rw [← Matrix.mulVec_sub, sub_eq_add_neg, add_comm]
    exact hinv.mulVec hp'
  exact ⟨h0 i, h1 i⟩

theorem stretch_iso (x : V2 K) : stretch G x = stretch G d * stretch 1 (L⁻¹ *ᵥ x) := by
  generalize hw : (L⁻¹ *ᵥ x) = w
  have he : x = L *ᵥ w := hw ▸ (iso hl x).symm
  rw [he]
  simp only [stretch, Matrix.one_mulVec]
  nth_rw 1 [← Matrix.vecMul_transpose]
  rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      (hl.frameFacts a).similar, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul]
  rfl

variable (hn : Near yaw u w a d (t true) (v true))
  (ht : ∀ i, Price p (t true i - t false i))
  (hv : ∀ i, Price p (v true i - v false i))

local notation "T₀" => fun z i => L⁻¹ *ᵥ (t z i - a)

omit [Fintype σ] in
include hn ht hv in
theorem flat : Flat (zoom hl hp) u w T₀ v where
  vel i j := axial hl hp
    (by rw [sub_sub]; exact hn.velocity i)
    (by rw [sub_sub_sub_cancel_right]; exact ht i) j
  weight i := by
    have hg : 0 ≤ 6 * g := mul_nonneg (by norm_num) hl.nonneg
    exact ⟨(hn.weight i).mono (sub_le_self _ hg), (hv i).mono (sub_le_self _ hg)⟩

theorem facts (I : Finset σ) (z) :
    RowFacts Γ G E I (T₀ z) (t z) (v z) (stretch G d) (turn G E d) (jac Γ G E d a) :=
  (hl.frameFacts a).rows _ _ _ (fun i _ => by rw [iso hl, add_sub_cancel]) _

variable [Theory] [DecidableEq σ] {S : Set (σ → ℤ)}
include hn ht hv hp

theorem act (h : Physical u w S) :
    Invoice g yaw p (physical u w G E d)
      (row Γ G E (t true) (v true) Finset.univ)
      (row Γ G E (t false) (v false) Finset.univ) :=
  payment hl hp (row 1 1 1 (line u) w Finset.univ)
    (fun z => row 1 1 1 (T₀ z) (v z) Finset.univ)
    (fun z => row Γ G E (t z) (v z) Finset.univ)
    (stretch_price hl) (reciprocal_price hl) (inv_mul_cancel₀ hl.ne)
    (h.test 0) (fun z => action_frame (facts hl _ z)) ((flat hl hp hn ht hv).action h)

theorem opt {I : Finset σ} (hc : 2 ≤ I.card) (hc' : 2 ≤ Iᶜ.card)
    (h : Optical I u w S) {c : ℝ} (hne : c ≠ 0) (b : Bool → V2 K)
    (hb : Price yaw (b true - K.real c • d)) (hb' : Price p (b true - b false)) :
    Invoice g yaw p (optical I u w c G E d)
      (opticPay I Γ G E (t true) (v true) (b true))
      (opticPay I Γ G E (t false) (v false) (b false)) :=
  payment hl hp
    (fun k => c ^ 2 / 2 * opticRow 1 1 1 (line u) w I k * opticRow 1 1 1 (line u) w Iᶜ k)
    (fun z => opticPay I 1 1 1 (T₀ z) (v z) (L⁻¹ *ᵥ b z))
    (fun z => opticPay I Γ G E (t z) (v z) (b z))
    (reciprocal_price hl) (stretch_price hl) (mul_inv_cancel₀ hl.ne)
    (mul_ne_zero (mul_ne_zero (div_ne_zero (pow_ne_zero _ hne) two_ne_zero)
      h.left.test) h.right.test)
    (fun z => optic_frame (facts hl I z) hc (facts hl Iᶜ z) hc' (stretch_iso hl _) hl.ne)
    ((flat hl hp hn ht hv).optic _ hc hc' h (b := fun z => L⁻¹ *ᵥ b z)
      (axial hl hp hb hb'))

end Alignment

open Alignment

variable [Theory] [Gen.Frame] {σ : Type} [Fintype σ] [DecidableEq σ]
  {u w : σ → ℝ} {S : Set (σ → ℤ)}
  {g yaw : ℝ} {Γ G E : M2 K} {a d : V2 K}

theorem action (h : Physical u w S) (hl : Lens g yaw Γ G E a d) :
    Action (10 ^ 9 * g) yaw u w Γ G E a d where
  dual {t v} hn :=
    (act (t := fun _ => t) (v := fun _ => v)
      hl le_rfl hn (by simp) (by simp) h).dual
  price_diff {t v t' v'} hn {_} hp ht hv k :=
    (act (t := (cond · t t')) (v := (cond · v v'))
      hl hp hn ht hv h).diff k

theorem optic {I : Finset σ} (hc : 2 ≤ I.card) (hc' : 2 ≤ Iᶜ.card)
    (h : Optical I u w S) {c : ℝ} (hne : c ≠ 0) (hl : Lens g yaw Γ G E a d) :
    Optic (10 ^ 9 * g) yaw I u w c Γ G E a d where
  dual {t v b} hn hb :=
    (opt (t := fun _ => t) (v := fun _ => v)
      hl le_rfl hn (by simp) (by simp) hc hc' h hne (fun _ => b) hb (by simp)).dual
  price_diff {t v b t' v' b'} hn hb {_} hp ht hv hb' k :=
    (opt (t := (cond · t t')) (v := (cond · v v'))
      hl hp hn ht hv hc hc' h hne (cond · b b') hb hb').diff k

end Synth
end

/-!
# Slot averaging

Reduce to a single period and sum translates of the waveform. If the
waveform band has enough room compared with the slot frequency, this
sum (periodization) is constant.
-/

section
namespace Synth
open ZoomCalc

variable [Zoom]

namespace Tile

/-- Nonzero grid points have price ≤ 0, in angular frequency too. -/
theorem lattice {k : K} (hk : CartInt k) (hne : k ≠ 0) :
    Low 0 ((2 * K.pi) • k) := by
  have hi := cartInt_k.mp hk
  have h1 : Low 0 k := by
    apply ExactPrice.one.low.of_abs_le
    rw [abs_one]
    rcases lt_or_gt_of_ne hne with h | h
    · rw [abs_of_neg h]
      simpa only [zero_add] using IntK.zero.add_one_le hi.neg (neg_pos.mpr h)
    · rw [abs_of_pos h]
      simpa only [zero_add] using IntK.zero.add_one_le hi h
  have hπ : Low 0 (2 * K.pi) := by
    simpa only [map_mul, map_ofNat] using!
      (ExactPrice.real (mul_ne_zero two_ne_zero Real.pi_ne_zero)).low
  simpa only [zero_add] using hπ.smul h1

variable {s w : ℝ} {h : K → KC}

theorem period_mass [IntegrationTheory] (hh : PhaseBand s w h) :
    fourierCoeffZ (periodizeZ h) 0 = ∫ᶻ x, h x := by
  rw [fourierCoeffZ_zero_index, volumeZ_tile (hh.lifts.integrable_volumeZ hh.boundSupportZ)]
  simp only [periodizeZ_apply]

theorem period_const [IntegrationTheory] [FourierTheory] (hh : PhaseBand s w h) (hw : w < 0)
    (x : K) :
    (∫ᶻ k, h (x + k) ∂gridZ) = ∫ᶻ t, h t := by
  rw [← periodizeZ_apply]
  suffices periodizeZ h = fun _ => ∫ᶻ t, h t from congrFun this x
  refine fourierCoeffZ_inj (lifts_periodizeZ hh.lifts hh.boundSupportZ)
    (periodicZ_periodizeZ hh.lifts hh.boundSupportZ) (LiftsOn.const _)
    (fun _ _ _ => rfl) fun k hk => ?_
  rw [fourierCoeffZ_const _ hk]
  split
  · subst k; exact period_mass hh
  next hn =>
    rw [fourierCoeffZ_periodizeZ hh.lifts hh.boundSupportZ hk]
    have hz : fourierZ h ((2 * K.pi) • k) = 0 := by
      by_contra he
      exact (not_le.mpr (neg_pos.mpr hw))
        ((hh.fourierZ.support _ he).le (lattice hk hn))
    rw [hz, smul_zero]

variable {b : K → KC} {φ : K → K}

/-- Technical: period shift bounded. -/
theorem uniform [IntegrationTheory] [GenericTheory] (lφ : Lifts φ) (pφ : PeriodicZ φ) :
    ∃ p, ∀ x, Price p (φ x) := by
  obtain ⟨p, hp⟩ := unitZ.compact_set.exists_price_image (lφ.restrict _)
  refine ⟨p, fun x => ?_⟩
  obtain ⟨k, hk, hle, hlt⟩ := IntK.exists_floor x
  rw [← sub_add_cancel x k, pφ _ _ (cartInt_k.mpr hk)]
  apply hp
  rw [unitZ_set_k]
  exact ⟨sub_nonneg.mpr hle, sub_le_iff_le_add'.mpr hlt.le⟩

theorem integrable [IntegrationTheory] [GenericTheory]
    (hh : PhaseBand s w h) (lb : Lifts b) (lφ : Lifts φ) (pφ : PeriodicZ φ) :
    IntegrableZ (fun x => b x * h (x + φ x)) volumeZ := by
  apply LiftsOn.integrable_volumeZ
  · exact lb.mul (hh.lifts.comp (LiftsOn.id.add lφ) (Set.mapsTo_univ _ _))
  · obtain ⟨p, hp⟩ := uniform lφ pφ
    refine ⟨min (-s) p, fun x hn => ?_⟩
    simpa only [add_sub_cancel_right] using
      ((hh.support _ (right_ne_zero_of_mul hn)).mono (min_le_left _ p)).sub
        ((hp x).mono (min_le_right _ _))

theorem left (μ : MeasureZ K) (c : KC) (f : K → KC) :
    c * integralZ μ f = ∫ᶻ x, c * f x ∂μ :=
  map_integralZ μ f (LinearMap.mul K KC c)

theorem right (μ : MeasureZ K) (f : K → KC) (c : KC) :
    integralZ μ f * c = ∫ᶻ x, f x * c ∂μ :=
  map_integralZ μ f ((LinearMap.mul K KC).flip c)

variable [IntegrationTheory] [GenericTheory] [FourierTheory]

theorem unit
    (hh : PhaseBand s w h) (hw : w < 0)
    (lb : Lifts b) (pb : PeriodicZ b) (lφ : Lifts φ) (pφ : PeriodicZ φ) :
    (∫ᶻ x, b x * h (x + φ x)) = (∫ᶻ t, b t ∂unitZ) * ∫ᶻ x, h x := by
  rw [volumeZ_tile (integrable hh lb lφ pφ), right]
  refine integralZ_congr' fun x _ => ?_
  rw [← period_const hh hw (x + φ x), left]
  exact integralZ_congr' fun z hz => by rw [pb x z hz, pφ x z hz, add_right_comm]

theorem scale
    (hh : PhaseBand s w h) (hw : w < 0)
    (lb : Lifts b) (pb : PeriodicZ b) (lφ : Lifts φ) (pφ : PeriodicZ φ)
    {N : K} (hn : N ≠ 0) :
    (∫ᶻ x, b (N * x) * h (N * x + φ (N * x))) =
      (∫ᶻ t, b t ∂unitZ) * ∫ᶻ x, h (N * x) := by
  have e1 := volumeZ_scale (integrable hh lb lφ pφ) hn
  have e2 := volumeZ_scale (hh.lifts.integrable_volumeZ hh.boundSupportZ) hn
  simp only [smul_eq_mul] at e1 e2
  apply smul_right_injective KC
    (pow_ne_zero (Nat.card (Cart.Index K)) (abs_ne_zero.mpr hn))
  dsimp only
  rw [e1, unit hh hw lb pb lφ pφ, ← e2, mul_smul_comm]

end Tile

theorem tile [IntegrationTheory] [GenericTheory] [FourierTheory]
    {s w : ℝ} {N : K} (hn : ¬ Price (-w) N)
    {b : K → KC} {φ : K → K} (lb : Lifts b) (pb : PeriodicZ b)
    (lφ : Lifts φ) (pφ : PeriodicZ φ) {h : K → KC} (hh : PhaseBand s w h) :
    (∫ᶻ x, b (N * x) * h (x + φ (N * x))) = (∫ᶻ t, b t ∂unitZ) * (∫ᶻ x, h x) := by
  have hne := (Low.of_not hn).ne_zero
  obtain ⟨p, hp⟩ := exists_exact hne
  have hw : w - -p < 0 := by
    have hlt : p < -w := lt_of_not_ge (fun e => hn (hp.price.mono e))
    linarith only [hlt]
  simpa only [smul_eq_mul, mul_add, inv_mul_cancel_left₀ hne] using
    Tile.scale (hh.dilate hp.inv) hw lb pb ((LiftsOn.const N).mul lφ)
      (fun x z hz => congrArg (N * ·) (pφ x z hz)) hne

end Synth
end

section
open ZoomCalc

/-- Synthesis implementation. -/
public theorem synthesis
    [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
    [FourierTheory] [OscTheory] [Tree.Theory] [Gen.Frame] :
    SynthTheory where
  invert := Synth.invert
  tile := Synth.tile
  action := by
    intro _ _ _ _ _ _ _ _ h _ _ _ _ _ _ _ hl
    exact Synth.action h hl
  optic := by
    intro _ _ _ _ _ _ hc hj _ _ _ h _ he _ _ _ _ _ _ _ hl
    exact Synth.optic hc hj h he hl

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Dict.synthesis

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict
