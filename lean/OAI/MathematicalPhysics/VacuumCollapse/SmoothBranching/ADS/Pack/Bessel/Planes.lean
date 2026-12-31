module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Bessel.Bessel

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Tactic.ScopedNS

/-!
# The scalar plane-wave formula

Proofs of the statements in `Pack/Bessel`. Elementary ODE energy gives decay
(better asymptotics not needed here). The mean-value property handles angular
averaging of the `r² log r` term.

This is behind our plane-symbol treatment in ADS `qpack`, here at the scalar
level.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Bessel

set_option autoImplicit false

noncomputable section

open Real MeasureTheory Set Function Filter
open scoped Topology

/-- Bookkeeping for continuous averages. -/
def avg (p : ℝ → ℝ) := (∫ θ in 0..2*π, p θ) / (2*π)

def Av (p : ℝ → ℝ) (u : ℝ) := Continuous p ∧ avg p = u

lemma period_ne : 2 * π ≠ 0 := by positivity

section
variable {p q : ℝ → ℝ} {u v : ℝ}
open intervalIntegral

lemma Av.int (a : Av p u) : IntervalIntegrable p volume 0 (2*π) :=
  a.1.intervalIntegrable ..

lemma av (p : ℝ → ℝ) (hp : Continuous p) : Av p (avg p) := ⟨hp, rfl⟩

lemma av_const (u : ℝ) : Av (fun _ => u) u := by
  refine ⟨continuous_const, ?_⟩
  rw [avg, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_div_cancel_left₀ _ period_ne]

lemma Av.uniq (a : Av p u) (b : Av p v) : u = v := a.2.symm.trans b.2

lemma Av.add (a : Av p u) (b : Av q v) : Av (fun t => p t + q t) (u + v) := by
  refine ⟨a.1.add b.1, ?_⟩
  rw [← a.2, ← b.2, avg, integral_add a.int b.int, add_div]
  rfl

lemma Av.sub (a : Av p u) (b : Av q v) : Av (fun t => p t - q t) (u - v) := by
  refine ⟨a.1.sub b.1, ?_⟩
  rw [← a.2, ← b.2, avg, integral_sub a.int b.int, sub_div]
  rfl

lemma Av.scale (c : ℝ) (a : Av p u) : Av (fun t => c * p t) (c * u) := by
  refine ⟨continuous_const.mul a.1, ?_⟩
  rw [← a.2, avg, intervalIntegral.integral_const_mul, mul_div_assoc]
  rfl

lemma Av.congr (a : Av p u) (h : ∀ t, q t = p t) (e : v = u) : Av q v :=
  funext h ▸ e ▸ a

lemma Av.bound {C : ℝ} (a : Av p u) (h : ∀ t, |p t| ≤ C) : |u| ≤ C := by
  rw [← a.2, avg, abs_div, div_le_iff₀ (abs_pos.mpr period_ne), ← norm_eq_abs]
  simpa only [sub_zero] using
    norm_integral_le_of_norm_le_const (a := 0) (b := 2*π) (f := p) (fun t _ => h t)

lemma Av.shift (a : Av p u) (hp : Periodic p (2*π)) (s : ℝ) :
    Av (fun t => p (t + s)) u := by
  refine ⟨a.1.comp (continuous_id.add continuous_const), ?_⟩
  rw [← a.2, avg, integral_comp_add_right, zero_add, add_comm _ s,
    hp.intervalIntegral_add_eq _ 0, zero_add]
  rfl

lemma Av.zero (a : Av p u) (q : ℝ → ℝ) (h : ∀ t, HasDerivAt q (p t) t)
    (e : q (2*π) = q 0) : u = 0 := by
  rw [← a.2, avg, integral_eq_sub_of_hasDerivAt (fun t _ => h t) a.int, e, sub_self, zero_div]
end

lemma diff_avg {p q : ℝ → ℝ → ℝ}
    (hp : ∀ x, Continuous (p x)) (hq : ∀ x, Continuous (q x))
    (bd : ∀ x θ, |q x θ| ≤ 1) (h : ∀ x θ, HasDerivAt (fun y => p y θ) (q x θ) x)
    (x : ℝ) : HasDerivAt (fun y => avg (p y)) (avg (q x)) x := by
  refine HasDerivAt.div_const ?_ _
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := p) (F' := q) (bound := fun _ => 1)
    univ_mem (Eventually.of_forall fun y => (hp y).aestronglyMeasurable)
    ((hp x).intervalIntegrable ..) (hq x).aestronglyMeasurable
    (Eventually.of_forall fun θ _ y _ => bd y θ) intervalIntegrable_const
    (Eventually.of_forall fun θ _ y _ => h y θ)).2

/-! ## Bessel estimates -/

lemma av_J (x : ℝ) : Av (fun θ => cos (x * cos θ)) (J x) :=
  ⟨continuous_cos.comp (continuous_const.mul continuous_cos), rfl⟩

lemma J_zero : J 0 = 1 := by
  apply (av_J _).uniq
  simp only [zero_mul, cos_zero]
  exact av_const _

lemma J_neg (x : ℝ) : J (-x) = J x := by
  simp only [J, neg_mul, cos_neg]

lemma abs_J (x : ℝ) : |J x| ≤ 1 := (av_J _).bound fun _ => abs_cos_le_one _

lemma bd1 (x θ : ℝ) : |(-sin (x * cos θ)) * cos θ| ≤ 1 := by
  rw [abs_mul, abs_neg]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)).trans (abs_cos_le_one _)

def d1 (x θ : ℝ) := -sin (x * cos θ) * cos θ
def d2 (x θ : ℝ) := -cos (x * cos θ) * cos θ ^ 2

lemma c1 (x : ℝ) : Continuous (d1 x) :=
  (continuous_sin.comp (continuous_const.mul continuous_cos)).neg.mul continuous_cos

lemma c2 (x : ℝ) : Continuous (d2 x) :=
  (continuous_cos.comp (continuous_const.mul continuous_cos)).neg.mul (continuous_cos.pow _)

lemma J_d (x : ℝ) : HasDerivAt J (avg (d1 x)) x := by
  refine diff_avg (fun y => (av_J y).1) c1 bd1 (fun y θ => ?_) x
  exact ((hasDerivAt_id' y).mul_const (cos θ)).cos.congr_deriv (by rw [one_mul]; rfl)

lemma deriv_J : deriv J = fun x => avg (d1 x) :=
  funext fun x => (J_d x).deriv

lemma av1 (x : ℝ) : Av (d1 x) (deriv J x) := ⟨c1 x, (J_d x).deriv.symm⟩

lemma J_dd (x : ℝ) : HasDerivAt (deriv J) (avg (d2 x)) x := by
  rw [deriv_J]
  refine diff_avg c1 c2 (fun y θ => ?_) (fun y θ => ?_) x
  · rw [d2, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg (cos θ))]
    exact (mul_le_of_le_one_left (sq_nonneg _) (abs_cos_le_one _)).trans (cos_sq_le_one _)
  · refine ((((hasDerivAt_id' y).mul_const (cos θ)).sin.neg).mul_const (cos θ)).congr_deriv ?_
    rw [one_mul, d2, ← neg_mul, mul_assoc, sq]

lemma av2 (x : ℝ) : Av (d2 x) (deriv (deriv J) x) := ⟨c2 x, (J_dd x).deriv.symm⟩

lemma abs_deriv_J (x : ℝ) : |deriv J x| ≤ 1 := (av1 x).bound (bd1 x)

lemma differentiable_J : Differentiable ℝ J := fun x => (J_d x).differentiableAt

lemma differentiable_deriv_J : Differentiable ℝ (deriv J) := fun x => (J_dd x).differentiableAt

lemma ode_J (x : ℝ) : x * deriv (deriv J) x + deriv J x + x * J x = 0 := by
  refine ((((av2 x).scale x).add (av1 x)).add ((av_J x).scale x)).zero
    (fun t => -sin (x * cos t) * sin t) (fun t => ?_) (by simp)
  refine (((hasDerivAt_cos t).const_mul x).sin.neg.mul (hasDerivAt_sin t)).congr_deriv ?_
  rw [d1, d2, Pi.neg_apply]
  linear_combination x * cos (x * cos t) * sin_sq_add_cos_sq t

lemma deriv_J_zero : deriv J 0 = 0 := by
  simpa only [zero_mul, zero_add, add_zero] using ode_J 0

lemma av_cos_sq : Av (fun θ => cos θ ^ 2) (1 / 2) := by
  have a := av (fun θ => cos θ ^ 2) (continuous_cos.pow 2)
  have e := ((a.scale 2).sub (av_const 1)).zero (fun θ => sin θ * cos θ)
    (fun θ => ((hasDerivAt_sin θ).mul (hasDerivAt_cos θ)).congr_deriv
      (by linear_combination - sin_sq_add_cos_sq θ))
    (by simp)
  exact ⟨a.1, by linarith only [e]⟩

lemma dd_zero : deriv (deriv J) 0 = -(1/2) := by
  apply (av2 0).uniq
  exact (av_cos_sq.scale (-1)).congr
    (fun θ => by rw [d2, zero_mul, cos_zero]) (neg_one_mul _).symm

lemma cos_taylor (x : ℝ) : |cos x - (1 - x ^ 2 / 2)| ≤ |x| ^ 4 := by
  obtain h|h := le_total |x| 1
  · exact (cos_bound h).trans (mul_le_of_le_one_right (by positivity) (by norm_num))
  · rw [abs_of_nonneg (sub_nonneg.mpr one_sub_sq_div_two_le_cos)]
    have e := pow_le_pow_right₀ h (show 2 ≤ 4 from by decide)
    rw [sq_abs] at e
    exact le_trans (by linarith only [cos_le_one x, sq_nonneg x]) e

lemma taylor_J (x : ℝ) : |J x - 1 + x ^ 2/4| ≤ x ^ 4 := by
  have a : Av (fun θ => cos (x * cos θ) - (1 - (x * cos θ)^2/2))
      (J x - 1 + x^2/4) :=
    ((av_J x).sub ((av_const 1).sub (av_cos_sq.scale (x^2/2)))).congr
      (fun _ => by ring) (by ring)
  refine a.bound fun θ => (cos_taylor _).trans ?_
  rw [abs_mul, ← (by decide : Even 4).pow_abs x]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)) _

lemma decreasing {p : ℝ → ℝ}
    (h : ∀ x, 0 < x → ∃ d, HasDerivAt p d x ∧ d ≤ 0) :
    AntitoneOn p (Ioi 0) :=
  antitoneOn_of_deriv_nonpos (convex_Ioi _)
    (fun x hx => by obtain ⟨_,hd,_⟩ := h x hx; exact hd.continuousAt.continuousWithinAt)
    (fun x hx => by
      obtain ⟨_,hd,_⟩ := h x (interior_subset hx)
      exact hd.differentiableAt.differentiableWithinAt)
    (fun x hx => by
      obtain ⟨_,hd,le⟩ := h x (interior_subset hx)
      exact hd.deriv.trans_le le)

/-- Corrected energy for decay of `J` and its derivative. -/
def energy (x : ℝ) := x * (J x ^ 2 + deriv J x ^ 2) + J x * deriv J x + (J x ^ 2 / 2) / x

lemma energy_dec : AntitoneOn energy (Ioi 0) := by
  refine decreasing fun x hx => ⟨-((J x ^ 2 / 2) / x^2), ?_,
    neg_nonpos.mpr (by positivity)⟩
  have t := hasDerivAt_id' x
  have a := (differentiable_J x).hasDerivAt
  have b := (differentiable_deriv_J x).hasDerivAt
  refine (((t.mul ((a.pow 2).add (b.pow 2))).add (a.mul b)).add
    (((a.pow 2).div_const 2).div t hx.ne')).congr_deriv ?_
  simp only [Nat.cast_ofNat, Pi.add_apply, Pi.pow_apply, Nat.reduceSub, pow_one]
  rw [← neg_div, add_div_eq_mul_add_div _ _ (pow_ne_zero _ hx.ne')]
  congr 1
  linear_combination x * (2*x*deriv J x + J x) * ode_J x

lemma sq_le_one {x : ℝ} (h : |x| ≤ 1) : x ^ 2 ≤ 1 := by
  simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) h 2

lemma decay_pair {x : ℝ} (hx : 0 < x) :
    x * (J x ^ 2 + deriv J x ^ 2) ≤ 10 ^ 2 := by
  have cross (t : ℝ) : |J t * deriv J t| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_J t)).trans (abs_deriv_J t)
  obtain xs|xl := le_total x 1
  · exact (mul_le_mul xs (add_le_add (sq_le_one (abs_J x)) (sq_le_one (abs_deriv_J x)))
      (by positivity) zero_le_one).trans (by norm_num)
  have e : energy 1 ≤ 4 := by
    unfold energy
    linarith only [sq_le_one (abs_J 1), sq_le_one (abs_deriv_J 1), (abs_le.mp (cross 1)).2]
  have g := (energy_dec (mem_Ioi.mpr zero_lt_one) hx xl).trans e
  unfold energy at g
  have g' := (add_le_add
    (add_le_add_right (abs_le.mp (cross x)).1 (x * (J x ^ 2 + deriv J x ^ 2)))
    (show 0 ≤ (J x ^ 2 / 2) / x by positivity)).trans g
  rw [add_zero, ← sub_eq_add_neg] at g'
  exact (sub_le_iff_le_add.mp g').trans (by norm_num)

lemma decay_aux {x u : ℝ} (hx : 0 < x) (hu : u ^ 2 ≤ J x ^ 2 + deriv J x ^ 2) :
    |u| ≤ 10 / √x := by
  rw [le_div_iff₀' (sqrt_pos.mpr hx)]
  refine le_of_sq_le_sq ?_ (by norm_num)
  rw [mul_pow, sq_sqrt hx.le, sq_abs]
  exact (mul_le_mul_of_nonneg_left hu hx.le).trans (decay_pair hx)

lemma decay_J {x : ℝ} (hx : 0 < x) : |J x| ≤ 10 / √x :=
  decay_aux hx (le_add_of_nonneg_right (sq_nonneg _))

lemma decay_deriv_J {x : ℝ} (hx : 0 < x) : |deriv J x| ≤ 10 / √x :=
  decay_aux hx (le_add_of_nonneg_left (sq_nonneg _))

/-! ## Bessel products -/

lemma av_sin (x : ℝ) : Av (fun θ => sin (x * cos θ)) 0 := by
  let p (θ : ℝ) := sin (x * cos θ)
  have a := av p (continuous_sin.comp (continuous_const.mul continuous_cos))
  have e : avg p + avg p = 0 := by
    refine (a.add (a.shift (fun θ => by simp only [p, cos_add_two_pi]) π)).uniq ?_
    exact (av_const 0).congr
      (fun θ => by simp only [p, cos_add_pi, mul_neg, sin_neg, add_neg_cancel]) rfl
  exact ⟨a.1, show avg p = 0 by linarith only [e]⟩

lemma av_vector {p : ℝ → ℝ} {t a b d v : ℝ} (hd : √(a^2 + b^2) = d)
    (h : Av (fun θ => p (t * d * cos θ)) v) :
    Av (fun θ => p (t * (a * cos θ + b * sin θ))) v := by
  let z : ℂ := ⟨a, b⟩
  have hn : ‖z‖ = d := by rw [Complex.norm_def, Complex.normSq_mk, ← hd, sq, sq]
  refine (h.shift (fun θ => by rw [cos_add_two_pi]) (-z.arg)).congr (fun θ => ?_) rfl
  rw [← sub_eq_add_neg, cos_sub, mul_assoc t d, mul_add d, mul_left_comm d, ← hn,
    Complex.norm_mul_cos_arg, mul_left_comm ‖z‖, Complex.norm_mul_sin_arg,
    mul_comm a, mul_comm b]

lemma avg_component (L : ℂ →L[ℝ] ℝ) {p : ℝ → ℂ} (hp : Continuous p) {v : ℝ}
    (h : Av (fun θ => L (p θ)) v) :
    L ((∫ θ in 0..2*π, p θ) / (2*π)) = v := by
  rw [← Complex.ofReal_ofNat 2, ← Complex.ofReal_mul,
    div_eq_inv_mul, ← Complex.ofReal_inv, ← Complex.real_smul, map_smul, smul_eq_mul,
    ← div_eq_inv_mul, ← L.intervalIntegral_comp_comm (hp.intervalIntegrable ..)]
  exact h.2

lemma J_eq_exp (a b : ℝ) :
    (J (√(a^2+b^2)) : ℂ) =
      (∫ θ in 0..2*π, Complex.exp (Complex.ofReal (a*cos θ + b*sin θ) * Complex.I)) / (2*π) := by
  have hp : Continuous (fun θ => Complex.exp (Complex.ofReal (a*cos θ + b*sin θ) * Complex.I)) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      ((continuous_const.mul continuous_cos).add
        (continuous_const.mul continuous_sin))).mul continuous_const)
  symm
  apply Complex.ext
  · refine avg_component Complex.reCLM hp ?_
    simp only [Complex.reCLM_apply, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re]
    simpa only [one_mul] using av_vector (p := cos) (a := a) (b := b) (t := 1) rfl (av_J _)
  · refine avg_component Complex.imCLM hp ?_
    simp only [Complex.imCLM_apply, Complex.exp_ofReal_mul_I_im, Complex.ofReal_im]
    simpa only [one_mul] using av_vector (p := sin) (a := a) (b := b) (t := 1) rfl (av_sin _)

lemma avg_int {p : ℝ → ℝ → ℝ} {a b : ℝ} (hp : Continuous (uncurry p)) :
    avg (fun θ => ∫ t in a..b, p θ t) = ∫ t in a..b, avg (fun θ => p θ t) := by
  unfold avg
  rw [intervalIntegral.integral_div, intervalIntegral_intervalIntegral_swap]
  exact (hp.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

lemma avg_comm {p : ℝ → ℝ → ℝ} {q v : ℝ → ℝ} (hp : Continuous (uncurry p))
    (hq : ∀ θ, Av (p θ) (q θ)) (hv : ∀ φ, Av (fun θ => p θ φ) (v φ)) :
    avg q = avg v := by
  rw [← funext (fun θ => (hq θ).2), ← funext (fun φ => (hv φ).2)]
  change (∫ θ in 0..2*π, (∫ φ in 0..2*π, p θ φ) / (2*π)) / (2*π) = _
  rw [intervalIntegral.integral_div]
  exact congrArg (· / (2*π)) (avg_int hp)

lemma diag (r s θ : ℝ) :
    (r + s*cos θ)^2 + (s*sin θ)^2 = r^2 + s^2 + 2*r*s*cos θ := by
  linear_combination s^2 * sin_sq_add_cos_sq θ

lemma av_shift_cos (x y φ : ℝ) :
    Av (fun θ => cos (y + x*cos (θ - φ))) (J x * cos y) :=
  ((((av_J x).scale (cos y)).sub ((av_sin x).scale (sin y))).shift
      (fun θ => by rw [cos_add_two_pi]) (-φ)).congr
    (fun θ => by rw [sub_eq_add_neg, cos_add]) (by rw [mul_zero, sub_zero, mul_comm])

lemma J_mul (r s t : ℝ) :
    J (t*r) * J (t*s) =
      (∫ θ in 0..2*π, J (t * rayLen r s θ)) / (2*π) := by
  let p (φ θ : ℝ) := cos (t*r*cos φ + t*s*cos (θ - φ))
  rw [mul_comm (J (t*r)), ← ((av_J (t*r)).scale (J (t*s))).2]
  change _ = avg _
  refine avg_comm (p := p) ?_ (fun φ => av_shift_cos _ _ _) (fun θ => ?_)
  · exact continuous_cos.comp ((continuous_const.mul (continuous_cos.comp continuous_fst)).add
      (continuous_const.mul (continuous_cos.comp (continuous_snd.sub continuous_fst))))
  have hd : √((r + s*cos θ)^2 + (s*sin θ)^2) = rayLen r s θ := congrArg sqrt (diag ..)
  refine (av_vector (t := t) (p := cos) hd (av_J _)).congr (fun φ => ?_) rfl
  unfold p; rw [cos_sub]; congr 1; ring

/-! ## Continuity and scaling of cutoffs -/

lemma hw_zero (r : ℝ) : hWave r 0 = 0 := by simp [hWave]

lemma hw_bound (r t : ℝ) : |hWave r t| ≤ |t| * r ^ 4 := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [hw_zero]
  rw [hWave, abs_div, abs_pow, div_le_iff₀ (pow_pos (abs_pos.mpr ht) _)]
  apply (taylor_J _).trans
  rw [mul_pow, ← (by decide : Even 4).pow_abs t]
  exact le_of_eq (by ring)

lemma continuous_hWave : Continuous (uncurry hWave) := by
  refine continuous_iff_continuousAt.mpr ?_
  rintro ⟨r,t⟩
  rcases eq_or_ne t 0 with rfl | ht
  · rw [ContinuousAt, uncurry_apply_pair, hw_zero]
    refine squeeze_zero_norm (fun p => hw_bound p.1 p.2) ?_
    have c : Continuous (fun p : ℝ × ℝ => |p.2| * p.1 ^ 4) :=
      continuous_snd.abs.mul (continuous_fst.pow _)
    simpa only [abs_zero, zero_mul] using c.tendsto (r, 0)
  · have c : Continuous (fun p : ℝ × ℝ => p.2 * p.1) := continuous_snd.mul continuous_fst
    exact (((differentiable_J.continuous.comp c).sub continuous_const).add
        ((c.pow 2).div_const 4)).continuousAt.div
      (continuous_snd.pow 3).continuousAt (pow_ne_zero _ ht)

lemma slice {p : ℝ → ℝ → ℝ} (hp : Continuous (uncurry p)) (x : ℝ) :
    Continuous (p x) :=
  hp.comp ((continuous_const (y := x)).prodMk continuous_id)

lemma chw (r : ℝ) : Continuous (hWave r) := slice continuous_hWave r

lemma lw_as (r t : ℝ) : lWave r t = t^2 * hWave r t - t * (r^2/4) := by
  rw [lWave, hWave]
  rcases eq_or_ne t 0 with rfl|ht
  · simp
  field_simp; ring

lemma continuous_lWave : Continuous (uncurry lWave) := by
  have c := ((continuous_snd.pow 2).mul continuous_hWave).sub
    (continuous_snd.mul ((continuous_fst.pow 2).div_const 4))
  exact c.congr (fun p => (lw_as p.1 p.2).symm)

lemma clw (r : ℝ) : Continuous (lWave r) := slice continuous_lWave r

lemma hw_as (r t : ℝ) :
    (r^2 - 4 * (1 - J (t*r)) / t^2) / t = 4 * hWave r t := by
  rcases eq_or_ne t 0 with rfl|ht
  · rw [div_zero, hw_zero, mul_zero]
  rw [hWave]
  field_simp; ring

lemma continuous_fWave (r s : ℝ) : Continuous (fWave r s) := by
  have c (x y : ℝ) : Continuous (fun t => J (t*x) * (4 * hWave y t)) :=
    (differentiable_J.continuous.comp (continuous_id.mul continuous_const)).mul
      (continuous_const.mul (chw y))
  apply ((c r s).add (c s r)).congr
  intro t
  rw [fWave, add_div, mul_div_assoc, hw_as,
    mul_div_assoc (J (t*s)), hw_as]
  rfl

lemma continuous_h : Continuous h := by
  have c := continuous_mul_log.sub (continuous_id.mul (continuous_const (y := eulerJ + 1)))
  refine ((continuous_id.div_const 4).mul c).congr ?_
  intro r
  change r / 4 * (r * log r - r * (eulerJ + 1)) = _
  rw [h]; ring

lemma continuous_hCut (T : ℝ) : Continuous (hCut T) :=
  (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    continuous_hWave 0 T).sub (((continuous_id.pow 2).div_const 4).mul continuous_const)

lemma scaled {p q : ℝ → ℝ} {r c : ℝ} (hr : r ≠ 0)
    (hp : ∀ t, p t = c * (r * q (t*r))) (T : ℝ) :
    ∫ t in 0..T, p t = c * ∫ t in 0..T*r, q t := by
  rw [funext hp, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_right q hr, zero_mul, smul_eq_mul,
    mul_inv_cancel_left₀ hr]

lemma lw_scale {r : ℝ} (hr : r ≠ 0) (T : ℝ) :
    ∫ t in 0..T, lWave r t = ∫ t in 0..T*r, lWave 1 t := by
  refine (scaled (q := lWave 1) (c := 1) hr (fun t => ?_) T).trans (one_mul _)
  rw [lWave, lWave, mul_one, one_mul, div_mul_eq_div_div, mul_div_cancel₀ _ hr]

lemma hw_scale {r : ℝ} (hr : r ≠ 0) (T : ℝ) :
    ∫ t in 0..T, hWave r t = r^2 * ∫ t in 0..T*r, hWave 1 t := by
  apply scaled hr
  intro t
  rw [hWave, hWave, mul_one, mul_pow t r 3, div_mul_eq_div_div,
    ← mul_assoc (r^2), ← pow_succ, mul_div_cancel₀ _ (pow_ne_zero _ hr)]

lemma int_diff {p : ℝ → ℝ} (hp : Continuous p) (x : ℝ) :
    HasDerivAt (fun y => ∫ t in 0..y, p t) (p x) x :=
  intervalIntegral.integral_hasDerivAt_right (hp.intervalIntegrable ..)
    (hp.stronglyMeasurableAtFilter ..) hp.continuousAt

lemma hasDerivAt_lCut {T r : ℝ} (hT : 0 < T) (hr : 0 < r) :
    HasDerivAt (lCut T) ((J (T*r) - 1) / r) r := by
  have d := ((int_diff (clw 1) (T*r)).comp r ((hasDerivAt_id' r).const_mul T)).add_const (log T)
  rw [mul_one, lWave, mul_one, mul_comm T r, div_mul_eq_div_div,
    div_mul_cancel₀ _ hT.ne', mul_comm r T] at d
  apply d.congr_of_eventuallyEq
  exact (eventually_gt_nhds hr).mono fun x hx =>
    congrArg (· + log T) (lw_scale hx.ne' T)

lemma l_diff {T : ℝ} (hT : 0 < T) :
    HasDerivAt (fun t => lCut t 1) (J T / T) T := by
  refine ((int_diff (clw 1) T).add (hasDerivAt_log hT.ne')).congr_deriv ?_
  rw [lWave, mul_one, ← one_div, ← add_div, sub_add_cancel]

lemma h_diff {T : ℝ} (hT : 0 < T) (r : ℝ) :
    HasDerivAt (fun t => hCut t r) ((J (T*r) - 1) / T^3) T := by
  refine ((int_diff (chw r) T).sub
    ((hasDerivAt_log hT.ne').const_mul (r^2/4))).congr_deriv ?_
  rw [hWave]; field_simp; ring

/-! ## Cutoff limits with errors -/

lemma barrier {p q : ℝ → ℝ} {x u : ℝ} (hx : 0 < x) (hp : Tendsto p atTop (𝓝 u))
    (hq : Tendsto q atTop (𝓝 0))
    (hd : ∀ t, 0 < t → ∃ a b, HasDerivAt p a t ∧ HasDerivAt q (-b) t ∧ |a| ≤ b) :
    |p x - u| ≤ q x := by
  have h₁ : AntitoneOn (fun t => q t + p t) (Ioi 0) := by
    refine decreasing fun t ht => ?_
    obtain ⟨a,b,da,db,le⟩ := hd t ht
    exact ⟨_, db.add da, by rw [add_comm, ← sub_eq_add_neg]; exact sub_nonpos.mpr (abs_le.mp le).2⟩
  have h₂ : AntitoneOn (fun t => q t - p t) (Ioi 0) := by
    refine decreasing fun t ht => ?_
    obtain ⟨a,b,da,db,le⟩ := hd t ht
    exact ⟨_, db.sub da, sub_nonpos.mpr (abs_le.mp le).1⟩
  have r {v : ℝ} {f : ℝ → ℝ} (m : AntitoneOn f (Ioi 0)) (l : Tendsto f atTop (𝓝 v)) :
      v ≤ f x :=
    le_of_tendsto l ((eventually_ge_atTop x).mono fun _ h => m hx (hx.trans_le h) h)
  rw [abs_le]
  constructor
  · linarith only [r h₁ (hq.add hp)]
  · linarith only [r h₂ (hq.sub hp)]

lemma bd_diff {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => 20 / √t) (-(10 / √t / t)) t := by
  refine ((hasDerivAt_const t (20:ℝ)).div (hasDerivAt_sqrt ht.ne') (by positivity)).congr_deriv ?_
  rw [zero_mul, sq_sqrt ht.le]
  ring

lemma bd_lim : Tendsto (fun t => 20 / √t) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_sqrt_atTop

lemma bd_decay {t : ℝ} (ht : 0 < t) : |J t / t| ≤ 10 / √t / t := by
  rw [abs_div, abs_of_pos ht]
  exact div_le_div_of_nonneg_right (decay_J ht) ht.le

lemma int_J {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t => J t / t) (Ioi a) := by
  have i : IntegrableOn (fun t => 10 / √t / t) (Ioi a) :=
    integrableOn_Ioi_deriv_of_nonneg'
      (fun t ht => (bd_diff (ha.trans_le ht)).neg.congr_deriv (neg_neg _))
      (fun t ht => div_nonneg (by positivity) (ha.trans ht).le)
      bd_lim.neg
  exact Integrable.mono' i
    (differentiable_J.continuous.measurable.div measurable_id).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => bd_decay (ha.trans ht))

lemma unit_lim : Tendsto (fun t => lCut t 1) atTop (𝓝 eulerJ) := by
  have i := int_J zero_lt_one
  have l := tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi
    (fun _ ht => l_diff (zero_lt_one.trans ht)) i
  rw [eulerJ, integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun _ ht => l_diff (zero_lt_one.trans_le ht)) i l, add_sub_cancel]
  exact l

lemma l_scale {T r : ℝ} (hT : 0 < T) (hr : 0 < r) :
    lCut T r = lCut (T*r) 1 - log r := by
  rw [lCut, lw_scale hr.ne', lCut, log_mul hT.ne' hr.ne', ← add_assoc, add_sub_cancel_right]

lemma at_scale {r : ℝ} (hr : 0 < r) : Tendsto (fun t => t*r) atTop atTop :=
  tendsto_id.atTop_mul_const hr

lemma l_lim {r : ℝ} (hr : 0 < r) : Tendsto (fun t => lCut t r) atTop (𝓝 (l r)) :=
  ((unit_lim.comp (at_scale hr)).sub_const (log r)).congr'
    ((eventually_gt_atTop 0).mono fun _ ht => (l_scale ht hr).symm)

lemma lCut_error {T r : ℝ} (hT : 0 < T) (hr : 0 < r) :
    |lCut T r - l r| ≤ 20 / √(T*r) := by
  rw [l_scale hT hr, l, sub_sub_sub_cancel_right]
  exact barrier (mul_pos hT hr) unit_lim bd_lim fun t ht =>
    ⟨_, _, l_diff ht, bd_diff ht, bd_decay ht⟩

/-- ODE first integral for identifying the limiting constant in the second primitive. -/
def combo (t : ℝ) := lCut t 1 + 4 * hCut t 1 + deriv J t / t + 2 * ((J t - 1) / t^2)

lemma combo_diff {t : ℝ} (ht : 0 < t) : HasDerivAt combo 0 t := by
  have x := hasDerivAt_id' t
  have a := ((differentiable_deriv_J t).hasDerivAt).div x ht.ne'
  have b := ((differentiable_J t).hasDerivAt.sub_const 1).div (x.pow 2) (pow_ne_zero _ ht.ne')
  refine ((((l_diff ht).add ((h_diff ht 1).const_mul 4)).add a).add (b.const_mul 2)).congr_deriv ?_
  simp only [mul_one, Nat.cast_ofNat, Pi.pow_apply, Nat.reduceSub, pow_one]
  field_simp
  linear_combination t * ode_J t

lemma combo_eq {t : ℝ} (ht : 0 < t) : combo t = -1 := by
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have cst : Tendsto combo (𝓝[>] 0) (𝓝 (combo t)) :=
    tendsto_const_nhds.congr' (pos.mono fun _ hs =>
      isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0:ℝ)).isPreconnected
        (fun _ h => (combo_diff h).differentiableAt.differentiableWithinAt)
        (fun _ h => (combo_diff h).deriv) ht hs)
  have a : Tendsto (fun t => deriv J t / t) (𝓝[>] 0) (𝓝 (-(1/2))) := by
    simpa only [zero_add, deriv_J_zero, sub_zero, smul_eq_mul, ← div_eq_inv_mul, dd_zero] using
      (differentiable_deriv_J 0).hasDerivAt.tendsto_slope_zero_right
  have b : Tendsto (fun t => (J t - 1) / t^2) (𝓝[>] 0) (𝓝 (-(1/4))) := by
    have d := (continuous_id.mul (chw 1)).tendsto 0
    simp only [Pi.mul_apply, id_eq, zero_mul] at d
    rw [← zero_sub]
    refine ((d.sub_const (1/4)).mono_left nhdsWithin_le_nhds).congr' (pos.mono fun s hs => ?_)
    change s * hWave _ s - _ = _
    rw [hWave, mul_one]
    field_simp; ring
  have e : Tendsto (fun t => lCut t 1 + 4 * hCut t 1) (𝓝[>] 0) (𝓝 0) := by
    have d := (int_diff (clw 1) 0).continuousAt.tendsto.add
      ((int_diff (chw 1) 0).continuousAt.tendsto.const_mul 4)
    rw [intervalIntegral.integral_same, intervalIntegral.integral_same, mul_zero, add_zero] at d
    refine (d.mono_left nhdsWithin_le_nhds).congr fun t => ?_
    rw [lCut, hCut]
    ring
  refine tendsto_nhds_unique cst ?_
  rw [show (-1:ℝ) = 0 + -(1/2) + 2 * (-(1/4)) by norm_num]
  exact (e.add a).add (b.const_mul 2)

lemma div_lim {p q : ℝ → ℝ} {c : ℝ} (hp : ∀ t, |p t| ≤ c)
    (hq : Tendsto q atTop atTop) : Tendsto (fun t => p t / q t) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := c)).div_atTop hq)
  refine (hq.eventually (eventually_gt_atTop 0)).mono fun t ht => ?_
  rw [norm_eq_abs, abs_div, abs_of_pos ht]
  exact div_le_div_of_nonneg_right (hp t) ht.le

lemma abs_J_sub (t : ℝ) : |J t - 1| ≤ 2 := by
  rw [show (2:ℝ) = 1 + |(1:ℝ)| by norm_num]
  exact (abs_sub _ _).trans (add_le_add (abs_J _) le_rfl)

lemma sq_lim : Tendsto (fun t : ℝ => t^2) atTop atTop :=
  tendsto_pow_atTop (by decide)

lemma h_unit_lim : Tendsto (fun t => hCut t 1) atTop (𝓝 ((-1 - eulerJ) / 4)) := by
  have d := (((unit_lim.const_sub (-1)).sub (div_lim abs_deriv_J tendsto_id)).sub
    ((div_lim (p := fun t => J t - 1) abs_J_sub sq_lim).const_mul 2)).div_const 4
  rw [mul_zero, sub_zero, sub_zero] at d
  refine d.congr' ((eventually_gt_atTop 0).mono fun t ht => ?_)
  rw [← combo_eq ht, combo, id_eq]
  ring

lemma h_lim {r : ℝ} (hr : 0 ≤ r) : Tendsto (fun t => hCut t r) atTop (𝓝 (h r)) := by
  obtain rfl|hr := hr.eq_or_lt
  · simp [hCut, hWave, J_zero, h]
  rw [h, show r^2 / 4 * (log r - eulerJ - 1) =
    r^2 * ((-1 - eulerJ)/4 + log r / 4) by ring]
  refine (((h_unit_lim.comp (at_scale hr)).add_const (log r / 4)).const_mul (r^2)).congr'
    ((eventually_gt_atTop 0).mono fun t ht => ?_)
  change r^2 * (hCut (t*r) 1 + _) = hCut t r
  rw [hCut, hCut, hw_scale hr.ne', log_mul ht.ne' hr.ne']
  ring

lemma hCut_error {T r : ℝ} (hT : 0 < T) (hr : 0 ≤ r) :
    |hCut T r - h r| ≤ 1 / T^2 := by
  refine barrier hT (h_lim hr) ((tendsto_const_nhds (x := 1)).div_atTop sq_lim)
    fun t ht => ⟨_, 2 / t^3, h_diff ht r, ?_, ?_⟩
  · refine ((hasDerivAt_const t (1:ℝ)).div ((hasDerivAt_id' t).pow 2)
      (pow_ne_zero _ ht.ne')).congr_deriv ?_
    simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, zero_mul, zero_sub]
    field_simp
  · rw [abs_div, abs_of_pos (pow_pos ht _)]
    exact div_le_div_of_nonneg_right (abs_J_sub _) (pow_pos ht _).le

lemma hCut_error_sub {T r s : ℝ} (hT : 0 < T) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    |(hCut T r - h r) - (hCut T s - h s)| ≤ |r - s| / T := by
  rw [sub_sub_sub_comm]
  refine barrier hT ((h_lim hr).sub (h_lim hs))
    ((tendsto_const_nhds (x := |r-s|)).div_atTop tendsto_id)
    fun t ht => ⟨_, |r-s| / t^2, (h_diff ht r).sub (h_diff ht s), ?_, ?_⟩
  · refine ((hasDerivAt_const t |r-s|).div (hasDerivAt_id' t) ht.ne').congr_deriv ?_
    rw [zero_mul, mul_one, zero_sub, neg_div]
  · rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos (pow_pos ht _),
      pow_succ' t 2, div_mul_eq_div_div]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    have lip : LipschitzWith 1 J :=
      lipschitzWith_of_nnnorm_deriv_le differentiable_J abs_deriv_J
    rw [div_le_iff₀' ht]
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul, ← mul_sub, abs_mul, abs_of_pos ht] using
      lip.dist_le_mul (t*r) (t*s)

/-! ## The finite split -/

lemma cont_ray {X : Type} [TopologicalSpace X] {a b c : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    Continuous (fun x => rayLen (a x) (b x) (c x)) :=
  (((ha.pow _).add (hb.pow _)).add
    (((continuous_const.mul ha).mul hb).mul (continuous_cos.comp hc))).sqrt

lemma cr (r s : ℝ) : Continuous (rayLen r s) :=
  cont_ray continuous_const continuous_const continuous_id

lemma av_cos : Av cos 0 :=
  ⟨continuous_cos, (av _ continuous_cos).zero sin hasDerivAt_sin (by simp)⟩

lemma ray_sq (r s θ : ℝ) :
    rayLen r s θ ^ 2 = r^2 + s^2 + 2*r*s*cos θ := by
  apply sq_sqrt
  rw [← diag]
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

lemma av_ray_sq (r s : ℝ) : Av (fun θ => rayLen r s θ ^ 2) (r^2 + s^2) :=
  ((av_const _).add (av_cos.scale _)).congr (ray_sq r s) (by rw [mul_zero, add_zero])

def mixed (r s t : ℝ) := avg (fun θ => hWave (rayLen r s θ) t)

lemma mixed_eq (r s t : ℝ) :
    mixed r s t = (J (t*r)*J (t*s) - 1 + (t^2/4)*(r^2+s^2)) / t^3 := by
  have jp : Av (fun θ => J (t * rayLen r s θ)) (J (t*r) * J (t*s)) :=
    ⟨differentiable_J.continuous.comp (continuous_const.mul (cr r s)), (J_mul r s t).symm⟩
  have p := ((jp.sub (av_const 1)).add ((av_ray_sq r s).scale (t^2/4))).scale (t^3)⁻¹
  unfold mixed
  rw [div_eq_inv_mul, ← p.2]
  exact congrArg avg (funext fun θ => by rw [hWave, div_eq_inv_mul, mul_pow, div_mul_eq_mul_div])

lemma split_wave (r s t : ℝ) :
    fWave r s t = s^2 * lWave r t + r^2 * lWave s t -
      4 * (hWave r t + hWave s t - 2 * mixed r s t) := by
  rw [mixed_eq, fWave, lWave, lWave, hWave, hWave]
  rcases eq_or_ne t 0 with rfl|ht
  · simp
  generalize J (t*r) = x, J (t*s) = y
  field_simp
  ring

lemma avg_cont {p : ℝ → ℝ → ℝ} (hp : Continuous (uncurry p)) :
    Continuous (fun t => avg (p t)) :=
  (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hp 0 (2*π)).div_const _

lemma uncurry_comp {p : ℝ → ℝ → ℝ} (hp : Continuous (uncurry p))
    {q : ℝ → ℝ} (hq : Continuous q) :
    Continuous (uncurry (fun θ t => p (q θ) t)) :=
  hp.comp ((hq.comp continuous_fst).prodMk continuous_snd)

lemma uncurry_flip {p : ℝ → ℝ → ℝ} (hp : Continuous (uncurry p)) :
    Continuous (uncurry (fun u v => p v u)) :=
  hp.comp (continuous_snd.prodMk continuous_fst)

lemma mixed_c (r s : ℝ) : Continuous (mixed r s) :=
  avg_cont (uncurry_flip (uncurry_comp continuous_hWave (cr r s)))

lemma mixed_int (T r s : ℝ) :
    avg (fun θ => hCut T (rayLen r s θ)) =
      (∫ t in 0..T, mixed r s t) - (log T / 4) * (r^2 + s^2) := by
  have c := uncurry_comp continuous_hWave (cr r s)
  have a : Av (fun θ => ∫ t in 0..T, hWave (rayLen r s θ) t) (∫ t in 0..T, mixed r s t) :=
    ⟨intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' c _ _, avg_int c⟩
  rw [← (a.sub ((av_ray_sq r s).scale _)).2]
  exact congrArg avg (funext fun θ => by rw [hCut]; ring)

open intervalIntegral in
lemma int_split {la lb ha hb m f : ℝ → ℝ} {a b : ℝ}
    (h : ∀ t, f t = a * la t + b * lb t - 4 * (ha t + hb t - 2 * m t))
    (cla : Continuous la) (clb : Continuous lb) (cha : Continuous ha)
    (chb : Continuous hb) (cm : Continuous m) (T : ℝ) :
    (∫ t in 0..T, f t) =
      a * (∫ t in 0..T, la t) + b * (∫ t in 0..T, lb t) -
      4 * ((∫ t in 0..T, ha t) + (∫ t in 0..T, hb t) - 2 * (∫ t in 0..T, m t)) := by
  have ila := (cla.intervalIntegrable (μ := volume) 0 T).const_mul a
  have ilb := (clb.intervalIntegrable (μ := volume) 0 T).const_mul b
  have iha := cha.intervalIntegrable (μ := volume) 0 T
  have ihb := chb.intervalIntegrable (μ := volume) 0 T
  have im := (cm.intervalIntegrable (μ := volume) 0 T).const_mul 2
  rw [← intervalIntegral.integral_const_mul a, ← intervalIntegral.integral_const_mul b,
    ← intervalIntegral.integral_const_mul 2,
    ← integral_add ila ilb, ← integral_add iha ihb,
    ← integral_sub (iha.add ihb) im,
    ← intervalIntegral.integral_const_mul 4,
    ← integral_sub (ila.add ilb) (((iha.add ihb).sub im).const_mul 4),
    funext h]

lemma fCut_split (T r s : ℝ) :
    fCut T r s = s^2 * lCut T r + r^2 * lCut T s -
      4 * (hCut T r + hCut T s - 2 * avg (fun θ => hCut T (rayLen r s θ))) := by
  rw [mixed_int, fCut,
    int_split (split_wave r s) (clw _) (clw _) (chw _) (chw _) (mixed_c _ _)]
  unfold lCut hCut
  ring

/-! ## Mean value for the log term -/

open Metric
open scoped ComplexConjugate

lemma av_differentiable {s : ℝ} (hs : 0 < s) {p : ℂ → ℂ}
    (hp : DifferentiableOn ℂ p (closedBall 0 s)) :
    Av (fun θ => (p (circleMap 0 s θ)).re) (p 0).re := by
  have c := hp.continuousOn.mono sphere_subset_closedBall
  refine ⟨Complex.continuous_re.comp
    (c.comp_continuous (continuous_circleMap ..) (circleMap_mem_sphere _ hs.le)), ?_⟩
  rw [avg, div_eq_inv_mul]
  have d : DiffContOnCl ℂ p (ball 0 |s|) := by
    rw [abs_of_pos hs]
    exact hp.diffContOnCl_ball Subset.rfl
  change circleAverage (Complex.reCLM ∘ p) 0 s = Complex.reCLM (p 0)
  rw [Complex.reCLM.circleAverage_comp_comm (c.circleIntegrable hs.le), d.circleAverage]

def lg (r : ℝ) (z : ℂ) := Complex.log (r + z)

def g (r s : ℝ) (z : ℂ) :=
  (r + z) * (r * z + s^2) * dslope (lg r) 0 z

lemma lg_diff {r : ℝ} {z : ℂ} (hz : ‖z‖ < r) :
    HasDerivAt (lg r) (r + z)⁻¹ z := by
  have h : (r:ℂ) + z ∈ Complex.slitPlane := by
    left
    rw [Complex.add_re, Complex.ofReal_re]
    linarith only [hz, (abs_le.mp (Complex.abs_re_le_norm z)).1]
  exact ((Complex.hasDerivAt_log h).comp z ((hasDerivAt_id' z).const_add (r:ℂ))).congr_deriv
    (mul_one _)

lemma g_diff {r s : ℝ} (hs : 0 < s) (hlt : s < r) :
    DifferentiableOn ℂ (g r s) (closedBall 0 s) := by
  have d : DifferentiableOn ℂ (lg r) (closedBall 0 s) := by
    intro z hz
    rw [mem_closedBall, dist_zero_right] at hz
    exact (lg_diff (hz.trans_lt hlt)).differentiableAt.differentiableWithinAt
  have d' := (Complex.differentiableOn_dslope (closedBall_mem_nhds (0:ℂ) hs)).mpr d
  exact ((differentiableOn_id.const_add _).mul
    ((differentiableOn_id.const_mul _).add_const _)).mul d'

lemma g_zero {r s : ℝ} (hr : 0 < r) : (g r s 0).re = s^2 := by
  rw [g, dslope_same, (lg_diff (by rw [norm_zero]; exact hr)).deriv, add_zero,
    mul_zero, zero_add, mul_comm (r:ℂ), mul_inv_cancel_right₀ (Complex.ofReal_ne_zero.mpr hr.ne'),
    ← Complex.ofReal_pow, Complex.ofReal_re]

lemma ray_norm (r s θ : ℝ) : ‖(r:ℂ) + circleMap 0 s θ‖ = rayLen r s θ := by
  rw [Complex.norm_def, circleMap, zero_add, Complex.normSq_apply, rayLen, ← diag]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, zero_add, sq]

lemma g_re {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (θ : ℝ) :
    (g r s (circleMap 0 s θ)).re = rayLen r s θ ^ 2 * (log (rayLen r s θ) - log r) := by
  rw [← ray_norm]
  have n := circleMap_mem_sphere 0 hs.le θ
  rw [mem_sphere, dist_zero_right] at n
  generalize circleMap 0 s θ = z at n ⊢
  have hz : z ≠ 0 := norm_pos_iff.mp (n.symm ▸ hs)
  have id : (r:ℂ) * z + s^2 = conj (r + z) * z := by
    rw [map_add, Complex.conj_ofReal, add_mul, mul_comm (conj z), Complex.mul_conj', n]
  rw [g, dslope_of_ne _ hz, slope_def_field, sub_zero, id, ← mul_assoc,
    mul_assoc _ z, mul_div_cancel₀ _ hz, Complex.mul_conj', ← Complex.ofReal_pow,
    Complex.re_ofReal_mul, Complex.sub_re, lg, lg, Complex.log_re, Complex.log_re,
    add_zero, Complex.norm_real, norm_of_nonneg hr.le]

def edge (s r : ℝ) := avg (fun θ => h (rayLen r s θ))

lemma edge_cont (s : ℝ) : Continuous (edge s) :=
  avg_cont (p := fun r θ => h (rayLen r s θ))
    (continuous_h.comp (cont_ray continuous_fst continuous_const continuous_snd))

lemma edge_lt {r s : ℝ} (hs : 0 < s) (hlt : s < r) :
    edge s r = (1/4) * (s^2 + (log r - eulerJ - 1)*(r^2+s^2)) := by
  have hr := hs.trans hlt
  have a := av_differentiable hs (g_diff hs hlt)
  rw [g_zero hr] at a
  rw [← ((a.add ((av_ray_sq r s).scale _)).scale _).2, edge]
  exact congrArg avg (funext fun θ => by rw [g_re hr hs θ, h]; ring)

lemma right_eq {p q : ℝ → ℝ} {r : ℝ} (cp : ContinuousAt p r) (cq : ContinuousAt q r)
    (he : ∀ x, r < x → p x = q x) : p r = q r :=
  tendsto_nhds_unique
    ((cp.continuousWithinAt (s := Ioi r)).tendsto.congr'
      (show p =ᶠ[𝓝[>] r] q from eventually_mem_nhdsWithin.mono he))
    cq.continuousWithinAt

lemma edge_eq {r s : ℝ} (hs : 0 < s) (hle : s ≤ r) :
    edge s r = (1/4) * (s^2 + (log r - eulerJ - 1)*(r^2+s^2)) := by
  refine right_eq (q := fun x => (1/4) * (s^2 + (log x - eulerJ - 1)*(x^2+s^2)))
    (edge_cont s).continuousAt ?_ (fun x hx => edge_lt hs (hle.trans_lt hx))
  have c := continuousAt_log (hs.trans_le hle).ne'
  exact continuousAt_const.mul (continuousAt_const.add
    (((c.sub continuousAt_const).sub continuousAt_const).mul
      ((continuousAt_id.pow 2).add continuousAt_const)))

lemma edge_symm (r s : ℝ) : edge r s = edge s r :=
  congrArg avg (funext fun θ => by
    rw [rayLen, rayLen, add_comm (s^2), mul_right_comm 2 s r])

lemma f_split_le {r s : ℝ} (hs : 0 < s) (hle : s ≤ r) :
    f r s = s^2 * l r + r^2 * l s - 4 * (h r + h s - 2 * edge s r) := by
  rw [edge_eq hs hle, f, abs_of_nonneg (sub_nonneg.mpr (log_le_log hs hle)),
    abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hs.le hle 2)), l, l, h, h]
  ring

lemma f_split {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    f r s = s^2 * l r + r^2 * l s - 4 * (h r + h s - 2 * edge s r) := by
  obtain le|le := le_total s r
  · exact f_split_le hs le
  · have e : f r s = f s r := by
      rw [f, f, abs_sub_comm, abs_sub_comm (r^2), add_comm]
    rw [e, f_split_le hr le, add_comm (h s), edge_symm, add_comm]

/-! ## Conclusion -/

lemma int_piece {r : ℝ} (hr : 0 < r) (s : ℝ) :
    IntegrableOn (fun t => J (t*r) / t * (s^2 - 4 * (1 - J (t*s)) / t^2)) (Ioi 1) := by
  have i : IntegrableOn (fun t => J (t*r) / t) (Ioi 1) := by
    have i := (integrableOn_Ioi_comp_mul_right_iff _ _ hr).mpr
      (int_J (mul_pos zero_lt_one hr))
    have e (t : ℝ) : J (t*r) / t = r * (J (t*r) / (t*r)) := by
      rw [div_mul_eq_div_div, mul_div_cancel₀ _ hr.ne']
    rw [funext e]
    exact Integrable.const_mul i _
  refine Integrable.mul_bdd (c := |s^2| + |(4:ℝ)| * 2) i ?_ ?_
  · have j := differentiable_J.continuous.comp
      (continuous_id.mul (continuous_const (y := s)))
    exact (measurable_const.sub
      ((measurable_const.mul (measurable_const.sub j.measurable)).div
        (measurable_id.pow_const _))).aestronglyMeasurable
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
    rw [norm_eq_abs]
    refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
    rw [abs_div, abs_of_nonneg (sq_nonneg t)]
    refine (div_le_self (abs_nonneg _) (one_le_pow₀ (mem_Ioi.mp ht).le)).trans ?_
    rw [abs_mul, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (abs_J_sub _) (abs_nonneg _)

lemma integrable_fWave {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    IntegrableOn (fWave r s) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ((continuous_fWave ..).intervalIntegrable ..).1 ?_
  refine ((Integrable.add (int_piece hr s) (int_piece hs r)).congr
    (Eventually.of_forall fun t => ?_))
  rw [Pi.add_apply, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
  rfl

lemma edge_lim (r s : ℝ) :
    Tendsto (fun T => avg (fun θ => hCut T (rayLen r s θ))) atTop (𝓝 (edge s r)) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      ((tendsto_const_nhds (x := 1)).div_atTop sq_lim))
  refine (eventually_gt_atTop 0).mono fun T ht => ?_
  have a := av (fun θ => hCut T (rayLen r s θ)) ((continuous_hCut T).comp (cr r s))
  have b := av (fun θ => h (rayLen r s θ)) (continuous_h.comp (cr r s))
  exact (a.sub b).bound fun _ => hCut_error ht (sqrt_nonneg _)

lemma f_eq {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    f r s = ∫ t in Ioi 0, fWave r s t := by
  have lim : Tendsto (fun T => fCut T r s) atTop (𝓝 (f r s)) := by
    rw [f_split hr hs, funext (fun T => fCut_split T r s)]
    exact (((l_lim hr).const_mul _).add ((l_lim hs).const_mul _)).sub
      ((((h_lim hr.le).add (h_lim hs.le)).sub ((edge_lim r s).const_mul _)).const_mul _)
  exact tendsto_nhds_unique lim
    (intervalIntegral_tendsto_integral_Ioi 0 (integrable_fWave hr hs) tendsto_id)

public theorem provider : Theory where
  f_eq := f_eq
  integrable_fWave := integrable_fWave
  continuous_fWave := continuous_fWave
  f_split := f_split
  fCut_split := fCut_split
  lCut_error := lCut_error
  hasDerivAt_lCut := hasDerivAt_lCut
  hCut_error := hCut_error
  hCut_error_sub := hCut_error_sub
  continuous_h := continuous_h
  continuous_lWave := continuous_lWave
  continuous_hWave := continuous_hWave
  continuous_hCut := continuous_hCut
  differentiable_J := differentiable_J
  differentiable_deriv_J := differentiable_deriv_J
  ode_J := ode_J
  J_zero := J_zero
  deriv_J_zero := deriv_J_zero
  J_neg := J_neg
  abs_J := abs_J
  abs_deriv_J := abs_deriv_J
  taylor_J := taylor_J
  decay_J := decay_J
  decay_deriv_J := decay_deriv_J
  J_eq_exp := J_eq_exp
  J_mul := J_mul

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Pack.Bessel.provider

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Bessel
