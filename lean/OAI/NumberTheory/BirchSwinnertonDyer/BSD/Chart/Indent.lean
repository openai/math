module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Chart.Subst
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
Stretched exponential decay, via indented contour.
The radii are parametrized by their logs.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Chart

open Filter
open scoped Topology

open Set Metric Complex
open scoped Real

/-- Cauchy integrand in log coordinates. -/
private def integrand (n : ℕ) (f : ℂ → ℂ) (z : ℂ) :=
  f (exp z) / (exp z)^n

open intervalIntegral

private lemma cauchy {f : ℂ → ℂ} {a : ℝ}
    (hf : DifferentiableOn ℂ f (closedBall 0 (Real.exp a))) (n : ℕ) (σ : ℝ) :
    I * (∫ y in -σ..2*π-σ, integrand n f (a + y*I)) =
    2*π*I * (iteratedDeriv n f 0 / n.factorial) := by
  have h : Function.Periodic (fun y : ℝ => integrand n f (a + y*I)) (2*π) := by
    intro x
    simp [integrand,add_mul,exp_add]
  rw [sub_eq_neg_add, h.intervalIntegral_add_eq (-σ) 0, zero_add, ← integral_const_mul,
    mul_div_assoc', mul_div_right_comm, ← smul_eq_mul _ (iteratedDeriv ..),
    ← hf.circleIntegral_one_div_sub_center_pow_smul (Real.exp_pos _) n]
  apply integral_congr
  intro y _
  dsimp only
  rw [deriv_circleMap,show circleMap 0 (Real.exp a) y = exp (a + y*I) by simp [circleMap, exp_add],
    sub_zero,pow_succ,integrand,smul_eq_mul,smul_eq_mul]
  field_simp

private lemma contour {f : ℂ → ℂ} {n : ℕ} {a b σ K : ℝ} (hab : a ≤ b) (hab' : b-a ≤ 2)
    (hs : σ ∈ Icc 0 1)
    (hf : DifferentiableOn ℂ f (closedBall 0 (Real.exp a)))
    (hd : ∀ z : ℂ, z.re ∈ Icc a b → z.im ∈ Icc σ (2*π-σ) →
      DifferentiableAt ℂ f (exp z))
    (h₁ : ∀ y ∈ Icc (-σ) σ, ‖integrand n f (a+y*I)‖ ≤ K)
    (h₂ : ∀ y ∈ Icc σ (2*π-σ), ‖integrand n f (b+y*I)‖ ≤ K)
    (h₃ : ∀ x ∈ Icc a b, ∀ y : ℝ, y = σ ∨ y = 2*π-σ →
      ‖integrand n f (x+y*I)‖ ≤ K) :
    ‖iteratedDeriv n f 0 / n.factorial‖ ≤ 2*K := by
  have hj : -σ ≤ σ := neg_le_self hs.1
  have hk : σ ≤ 2*π-σ := by linarith [hs.2, Real.two_le_pi]
  let G := integrand n f
  have hr : DifferentiableOn ℂ G (uIcc a b ×ℂ uIcc σ (2*π-σ)) := by
    rw [uIcc_of_le hab, uIcc_of_le hk]
    intro z hz
    exact (((hd z hz.1 hz.2).comp z differentiableAt_exp).div
      (differentiableAt_exp.pow _) (pow_ne_zero _ (exp_ne_zero _))).differentiableWithinAt
  have eq := integral_boundary_rect_eq_zero_of_differentiableOn G ⟨a,σ⟩ ⟨b,2*π-σ⟩ hr
  simp only [smul_eq_mul, sub_eq_zero] at eq
  have hc : Continuous (fun y : ℝ => G (a+y*I)) :=
    (hf.continuousOn.comp_continuous (by fun_prop) (by simp [norm_exp])).div
      (by fun_prop) (by simp)
  have est {x y : ℝ} {F : ℝ → ℂ} (h : x ≤ y) (he : ∀ z ∈ Icc x y, ‖F z‖ ≤ K) :
      ‖∫ t in x..y, F t‖ ≤ K*(y-x) := by
    rw [← abs_of_nonneg (sub_nonneg.mpr h)]
    exact norm_integral_le_of_norm_le_const (by rw [uIoc_of_le h]; exact fun z hz => he z ⟨hz.1.le,hz.2⟩)
  apply le_of_mul_le_mul_left _ (show 0 < ‖(2:ℂ)*π*I‖ by simp [Real.pi_pos])
  rw [← norm_mul, ← cauchy hf n σ,
    ← integral_add_adjacent_intervals (hc.intervalIntegrable _ σ) (hc.intervalIntegrable σ _),
    mul_add, ← eq]
  refine (norm_add_le ..).trans ((add_le_add le_rfl
    ((norm_add_le ..).trans (add_le_add (norm_sub_le ..) le_rfl))).trans ?_)
  rw [norm_mul, norm_mul, norm_mul, norm_I, one_mul, one_mul, mul_one]
  refine (add_le_add (est hj h₁) (add_le_add (add_le_add
    (est hab (fun x hx => h₃ x hx σ (Or.inl rfl)))
    (est hab (fun x hx => h₃ x hx _ (Or.inr rfl)))) (est hk h₂))).trans ?_
  have hK := (norm_nonneg _).trans (h₁ _ ⟨hj,le_rfl⟩)
  simp [abs_of_pos Real.pi_pos]
  nlinarith [mul_nonneg hK (sub_nonneg.mpr (hab'.trans Real.two_le_pi))]

private def Park (w : ℂ) :=
  0 < ‖1-w‖ ∧ ‖w‖^2 - 1 ≤ √‖1-w‖ ^ 3 / 4

private lemma open_slit (z : ℂ) (h : 0 < ‖z‖ + z.re) : z ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_contra! he
  have ez : (z.re : ℂ) = z := by apply Complex.ext <;> simp [he.2]
  nth_rw 1 [← ez] at h
  simp [abs_of_nonpos he.1] at h

private lemma Park.chart {w : ℂ} (h : Park w) :
    DifferentiableAt ℂ (g 1) w ∧ (√‖1-w‖)⁻¹ / 4 ≤ (g 1 w).re + 3 := by
  let v := (√‖1-w‖)⁻¹
  let u := (1+w)/(1-w)
  have hp := h.1
  have ne : 1-w ≠ 0 := norm_pos_iff.mp hp
  have hu : -(v/4) ≤ u.re := by
    rw [show u.re = _ from cayley_re w, le_div_iff₀ (by positivity)]
    suffices v * ‖1-w‖^2 = √‖1-w‖ ^ 3 by linarith [h.2]
    dsimp [v]
    field_simp
    rw [show (4:ℕ) = 2*2 from rfl,pow_mul, Real.sq_sqrt hp.le]
  have he : ‖1+u‖ = 2*v^2 := by
    rw [show 1+u = 2/(1-w) by dsimp [u]; field_simp; ring, norm_div]
    simp [v, Real.sq_sqrt hp.le, div_eq_mul_inv]
  have hs : (1+u) ∈ slitPlane :=
    open_slit _ (by rw [he, add_re, one_re]; nlinarith [sq_nonneg (v-1/4)])
  constructor
  · unfold g phi; fun_prop
  · rw [g, ofReal_one, one_mul, phi, sub_re, add_re, sub_re, one_re, ofReal_re]
    change v/4 ≤ u.re - 1 + (1+u).sqrt.re - _ + 3
    suffices v/2 ≤ (1+u).sqrt.re by
      linarith [show √2 ≤ 2 by rw [Real.sqrt_le_iff]; norm_num]
    rw [show (1+u).sqrt.re = √((‖1+u‖+(1+u).re)/2) by rw [sqrt_eq_real_add_ite]; split <;> simp,
      he, add_re, one_re]
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (v-1/4)])

private lemma chord (y : ℝ) (h : |y| ≤ π) : |y|/2 ≤ ‖1 - exp (y*I)‖ := by
  have hc : Real.cos y ≤ 1 - 1/8*y^2 := (Real.cos_le_one_sub_mul_cos_sq h).trans (by
    gcongr 2; rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.pi_le_four, Real.two_le_pi])
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [div_pow,sq_abs,← normSq_eq_norm_sq,normSq_apply]
  simp [exp_re,exp_im]
  nlinarith [Real.sin_sq_add_cos_sq y]

private lemma chord_lower {d : ℝ} (x y : ℝ) (hd : 0 ≤ d)
    (h : y ∈ Icc d (2*π-d)) :
    d / 4 ≤ ‖1 - exp (x + y*I)‖ := by
  have hc : d/2 ≤ ‖1 - exp (y*I)‖ := by
    obtain ⟨l,r⟩ := h
    rcases le_total y π with h|h
    · linarith [chord y (by rw [abs_of_nonneg (hd.trans l)]; exact h), le_abs_self y]
    · have := chord (y-2*π) (by rw [abs_le]; constructor <;> linarith)
      simp [sub_mul,exp_sub] at this
      linarith [neg_abs_le (y-2*π)]
  have ht : ‖exp (x + y*I) - exp (y*I)‖ ≤ ‖1 - exp (x + y*I)‖ := by
    have := abs_norm_sub_norm_le (1:ℂ) (exp (x + y*I))
    simpa [exp_add,← sub_one_mul, ← ofReal_exp, ← ofReal_one, ← ofReal_sub,
      abs_sub_comm] using this
  linarith [norm_sub_le_norm_sub_add_norm_sub (1:ℂ) (exp (x + y*I)) (exp (y*I))]

variable {s x y : ℝ}

private lemma park_far (hs : 0 < s) (hs' : s ≤ 1) (hx : x ≤ s^3/256)
    (hy : y ∈ Icc (s^2) (2*π-s^2)) : Park (exp (x+y*I)) := by
  have hl := chord_lower x y (by positivity) hy
  refine ⟨(by positivity : (0:ℝ) < s^2/4).trans_le hl, ?_⟩
  rw [norm_exp, ← Real.exp_nat_mul]
  simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, zero_mul, sub_zero, add_zero, Nat.cast_ofNat]
  calc
    _ ≤ Real.exp (s^3/128) - 1 := by gcongr; linarith
    _ ≤ (s/2)^3/4 := by
      have hc : ‖((s^3/128 : ℝ) : ℂ)‖ ≤ 1 := by
        rw [norm_real, Real.norm_of_nonneg (by positivity)]
        linarith [pow_le_one₀ hs.le hs' (n:=3)]
      have := norm_exp_sub_one_le hc
      rw [← ofReal_exp, ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs,
        norm_real, Real.norm_of_nonneg (show 0 ≤ s^3/128 by positivity)] at this
      linarith [(le_abs_self _).trans this, pow_pos hs 3]
    _ ≤ _ := by gcongr 2; exact Real.le_sqrt_of_sq_le (by linarith)

private lemma park_close (hx : x < 0) : Park (exp (x+y*I)) := by
  have hz : ‖exp (x+y*I)‖ < 1 := by simpa [norm_exp]
  refine ⟨norm_pos_iff.mpr (sub_ne_zero.mpr ?_), le_trans (sub_nonpos.mpr ?_) (by positivity)⟩
  · intro he; rw [← he] at hz; simp at hz
  exact pow_le_one₀ (by positivity) hz.le

private lemma park_gain (hs : 0 < s) (hs' : s ≤ 1)
    (hx : x ∈ Icc (-(s^4)) (s^3/256))
    (hy : |y| ≤ s^2)
    (hp : Park (exp (x+y*I))) :
    s⁻¹ / 8 ≤ (g 1 (exp (x+y*I))).re + 3 := by
  have h : |x| ≤ s^2 := by
    obtain ⟨l,r⟩ := hx
    rw [abs_le]; constructor
    · linarith [pow_le_pow_of_le_one hs.le hs' (show 2 ≤ 4 by decide)]
    · linarith [pow_le_pow_of_le_one hs.le hs' (show 2 ≤ 3 by decide), sq_nonneg s]
  have hb : ‖1-exp (x+y*I)‖ ≤ (2*s)^2 := by
    refine (norm_sub_le_norm_sub_add_norm_sub 1 (exp (y*I)) _).trans ?_
    rw [exp_add,norm_sub_rev 1,norm_sub_rev (exp _) (_ * _), ← sub_one_mul,norm_mul,
      mul_comm (y : ℂ) I]
    have hx' := norm_exp_sub_one_le (x := (x:ℂ)) (by simpa using h.trans (pow_le_one₀ hs.le hs'))
    simp only [norm_real, Real.norm_eq_abs] at hx'
    rw [norm_exp, mul_re, ofReal_im, I_re, zero_mul, mul_zero, sub_zero, Real.exp_zero, mul_one]
    have hc := Real.norm_exp_I_mul_ofReal_sub_one_le (x := y)
    rw [Real.norm_eq_abs] at hc
    linarith [sq_nonneg s]
  refine hp.chart.2.trans' ?_
  have ht := one_div_le_one_div_of_le (Real.sqrt_pos_of_pos hp.1)
    ((Real.sqrt_le_iff).mpr ⟨by positivity, hb⟩)
  rw [one_div,one_div,mul_inv] at ht
  linarith

@[expose] public def speed (t : ℝ) := min (t / 8) (1 / 256)

private lemma core {t : ℝ} (ht : 0 < t) {n : ℕ}
    (hs : 0 < s) (hs' : s ≤ 1) (hsn : n*s^4 = 1) :
    ‖iteratedDeriv n (fun w => exp (-t * g 1 w)) 0 / n.factorial‖
      ≤ Real.exp (3*t + 2 - speed t * s⁻¹) := by
  let f (w : ℂ) := exp (-t * g 1 w)
  let a := -(s^4)
  let b := s^3/256
  have ha : a < 0 := neg_lt_zero.mpr (pow_pos hs 4)
  have hab : a ≤ b := ha.le.trans (by dsimp [b]; positivity)
  have hσ : s^2 ≤ 1 := pow_le_one₀ hs.le hs'
  let K := Real.exp (3*t + 1 - speed t*s⁻¹)
  have hp (x y : ℝ)
      (h : speed t*s⁻¹ - 1 ≤ t*((g 1 (exp (x+y*I))).re + 3) + n*x) :
      ‖integrand n f (x+y*I)‖ ≤ K := by
    dsimp [K, integrand, f]
    rw [norm_div,norm_pow,norm_exp,norm_exp, ← Real.exp_nat_mul, ← Real.exp_sub,
      Real.exp_le_exp]
    simp
    linarith
  have gain (x : ℝ) (hx : x ∈ Icc a b) (y : ℝ) (hy : |y| ≤ s^2) (hk : Park (exp (x+y*I))) :
      ‖integrand n f (x+y*I)‖ ≤ K := by
    have hx' : -(s^4) ≤ x := hx.1
    apply hp
    linarith only [
      mul_le_mul_of_nonneg_left (park_gain hs hs' hx hy hk) ht.le,
      mul_le_mul_of_nonneg_left hx' (Nat.cast_nonneg (α := ℝ) n),
      mul_le_mul_of_nonneg_right (show speed t ≤ t/8 from min_le_left ..) (inv_nonneg.mpr hs.le),
      hsn]
  have : 2*K ≤ Real.exp (3*t + 2 - speed t * s⁻¹) := by
    refine (mul_le_mul_of_nonneg_right (show 2 ≤ Real.exp 1 by linarith [Real.add_one_le_exp 1])
      (show 0 ≤ K from (Real.exp_pos _).le)).trans ?_
    unfold K; rw [← Real.exp_add, Real.exp_le_exp]; linarith
  refine (contour hab ?_ (σ := s^2) ⟨by positivity, hσ⟩ ?_ ?_ ?_ ?_ ?_).trans this
  · dsimp [a,b]
    linarith [pow_le_one₀ hs.le hs' (n:=3), pow_le_one₀ hs.le hs' (n:=4)]
  · intro w hw; rw [mem_closedBall,dist_zero_right] at hw
    exact ((analyticAt_const.mul (analyticAt_g 1 (hw.trans_lt (Real.exp_lt_one_iff.mpr ha)))).cexp
      ).differentiableAt.differentiableWithinAt
  · intro z hz him
    rw [← re_add_im z]
    exact (differentiableAt_const _ |>.mul (park_far hs hs' hz.2 him).chart.1).cexp
  · intro y hy; exact gain a ⟨le_rfl, hab⟩ y (abs_le.mpr hy) (park_close ha)
  · intro y hy
    have hl := (park_far hs hs' (x:=b) le_rfl hy).chart.2
    have hb : (n:ℝ)*b = s⁻¹ / 256 := by
      dsimp [b]
      field_simp
      linarith
    apply hp; rw [hb]
    linarith only [mul_nonneg ht.le (hl.trans' (by positivity)),
      mul_le_mul_of_nonneg_right (show speed t ≤ 1/256 from min_le_right ..) (inv_nonneg.mpr hs.le)]
  · intro x hx y hy
    have hσ' : s^2 ≤ 2*π-s^2 := by linarith [Real.two_le_pi]
    rcases hy with rfl|rfl
    · exact gain x hx _ (by simp) (park_far hs hs' hx.2 ⟨le_rfl, hσ'⟩)
    · have he : exp (x + ((2*π-s^2:ℝ):ℂ)*I) = exp (x + ((-(s^2):ℝ):ℂ)*I) := by
        simp [sub_mul,exp_add,exp_sub,exp_neg]
      have hj := park_far hs hs' hx.2 ⟨hσ', le_rfl⟩
      rw [he] at hj; rw [integrand, he]
      exact gain x hx _ (by simp) hj

public lemma speed_pos {t : ℝ} (ht : 0 < t) : 0 < speed t := by unfold speed; positivity

public lemma decay (a r : ℝ) (ha : 0 < a) (hr : 0 < r) :
    ∀ (n : ℕ) (t : ℝ), a ≤ t →
      |(q r n).eval t| ≤ Real.exp (3*r*t + 2 - speed (r*a) * (n:ℝ)^(1/4:ℝ)) := by
  intro n t ht
  have ht' := ha.trans_le ht
  rw [← Real.norm_eq_abs, ← norm_real, eval_q]
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp [g_zero]; linarith [mul_pos hr ht']
  have he : (fun w => exp (-t * g r w)) = (fun w => exp (- ((r*t:ℝ):ℂ) * g 1 w)) := by
    ext1 w; simp [g]; ring_nf
  rw [he]
  let v := (n:ℝ)^(1/4:ℝ)
  have hv : 1 ≤ v := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have hv' := zero_lt_one.trans_le hv
  have e : v^4 = (n:ℝ) := by
    dsimp [v]
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  refine (core (mul_pos hr ht') (s := v⁻¹) (by positivity) (inv_le_one_of_one_le₀ hv)
    (by rw [inv_pow, e]; exact mul_inv_cancel₀ (by positivity))).trans ?_
  rw [Real.exp_le_exp, inv_inv, ← mul_assoc]
  gcongr 2
  unfold speed; gcongr

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Chart
