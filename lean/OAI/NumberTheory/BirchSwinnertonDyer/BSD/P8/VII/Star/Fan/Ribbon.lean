module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Star.Stream
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Star

open BSDSpec.P8.VII BSD.Common Set Filter
open scoped BSD.Common.Analytic Topology

namespace Fan

variable (s : Fan)

open scoped Real BigOperators

def track (i : Ray) (t : ℂ) := s.ρ + s.b i * Complex.sin t ^ 2

private theorem step {t : ℂ} (ht : |t.im| ≤ 1/8) :
    ‖Complex.sin t ^ 2 - Complex.sin t.re ^ 2‖ ≤ 0.1275 := by
  have a (w) : ‖Complex.sin w‖ ≤ Real.cosh w.im := by
    rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, Real.cosh_eq]
    rw [Complex.norm_ofNat]
    exact div_le_div_of_nonneg_right ((norm_sub_le ..).trans (by simp [Complex.norm_exp]))
      (by norm_num)
  have e : Real.exp (1/4) ≤ 1.285 := by
    by_contra! gt
    have := pow_lt_pow_left₀ gt (by norm_num) (by decide : (4:ℕ) ≠ 0)
    rw [← Real.exp_nat_mul] at this
    norm_num at this
    linarith [Real.exp_one_lt_d9]
  have q : Real.sinh (1/4) ≤ 0.255 := by
    rw [Real.sinh_eq, Real.exp_neg]
    linarith [inv_anti₀ (Real.exp_pos _) e]
  rw [show Complex.sin t ^ 2 - Complex.sin t.re ^ 2 =
    Complex.sin (t-(t.re:ℂ))*Complex.sin (t+(t.re:ℂ)) by
      rw [Complex.sin_sub, Complex.sin_add]
      linear_combination (Complex.sin t.re)^2 * Complex.sin_sq_add_cos_sq t -
        (Complex.sin t)^2 * Complex.sin_sq_add_cos_sq t.re]
  rw [show t - (t.re:ℂ) = t.im * Complex.I by apply Complex.ext <;> simp,
    Complex.sin_mul_I, norm_mul, norm_mul, Complex.norm_I, mul_one,
    ← Complex.ofReal_sinh, Complex.norm_real, Real.norm_eq_abs]
  apply le_trans (mul_le_mul_of_nonneg_left (a _) (abs_nonneg _))
  have p : Real.sinh (2*t.im) ≤ 0.255 :=
    le_trans (Real.sinh_le_sinh.mpr (by linarith [le_abs_self t.im])) q
  have m : Real.sinh (-(2*t.im)) ≤ 0.255 :=
    le_trans (Real.sinh_le_sinh.mpr (by linarith [neg_le_abs t.im])) q
  rw [Real.sinh_neg] at m
  rw [Real.sinh_two_mul] at p m
  simp only [Complex.add_im, Complex.ofReal_im, add_zero]
  cases abs_cases (Real.sinh t.im) <;> rename_i h <;> rw [h.1] <;> linarith

theorem track_real (i) (u : ℝ) : s.track i u = s.arm i (Real.sin u ^ 2) := by
  simp [track, arm, mul_comm]

def others (i : Ray) := Finset.univ.erase i

theorem card (i) : (others i).card = 3 := by
  simp [others, Ray]

def tailProd (i) (x : ℂ) := -∏ j ∈ others i, (x - s.β j)

def sail (i) (x : ℂ) :=
  (s.tailProd i s.ρ).sqrt * ∏ j ∈ others i, ((x-s.β j)/(s.ρ-s.β j)).sqrt

/-- The two scalar integrands. -/
def density (i : Ray) (k : Fin 2) (t : ℂ) : ℂ :=
  (if k = 0 then 1 else s.track i t) / s.sail i (s.track i t)

theorem periodic (i k) : Function.Periodic (s.density i k) (π:ℂ) := by
  intro z; simp [density, track, Complex.sin_add_pi]

theorem mirror (i k z) : s.density i k ((π:ℂ)-z) = s.density i k z := by
  simp [density, track, Complex.sin_pi_sub]

namespace Good

variable {s} (h : s.Good)
include h

theorem drift {t : ℂ} (ht : |t.im| ≤ 1/8) (i) :
    ‖s.track i t - s.arm i (Real.sin t.re ^ 2)‖ < 0.23 := by
  rw [← track_real, track, track, add_sub_add_left_eq_sub, ← mul_sub, norm_mul]
  apply lt_of_le_of_lt (mul_le_mul (h.short i).le (step ht) (norm_nonneg _) (by norm_num))
  norm_num

theorem track_bound {t : ℂ} (ht : |t.im| ≤ 1/8) (i) : ‖s.track i t‖ ≤ 4 := by
  let u := Real.sin t.re ^ 2
  have a : ‖s.arm i u‖ ≤ 3 := by
    apply (norm_add_le ..).trans
    rw [norm_smul, Real.norm_eq_abs]
    have r : |u| ≤ 1 := by
      simpa [u, abs_pow] using pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one t.re) (n := 2)
    linarith [mul_le_mul_of_nonneg_right r (norm_nonneg (s.b i)), h.small, h.short i]
  linarith [h.drift ht i, norm_le_norm_sub_add (s.track i t) (s.arm i u)]

theorem avoids_seg {i j} (ne : i ≠ j) {t : ℂ} (ht : |t.im| ≤ 1/8)
    {a : ℝ} (ha : a ∈ Icc 0 1) :
    0.17 ≤ ‖a • (s.ρ-s.β j) + (1-a) • (s.track i t-s.β j)‖ := by
  let u := Real.sin t.re ^ 2
  let z := s.arm i ((1-a)*u) - s.β j
  let w := a • (s.ρ-s.β j) + (1-a) • (s.track i t-s.β j)
  have k : ‖w-z‖ ≤ 0.23 := by
    rw [show w-z = (1-a) • (s.track i t - s.arm i u) by unfold w z arm; module,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ha.2)]
    apply le_trans (mul_le_mul_of_nonneg_right (show 1-a ≤ 1 by linarith [ha.1]) (norm_nonneg _))
    rw [one_mul]; exact (h.drift ht i).le
  rw [norm_sub_rev] at k
  linarith [norm_le_norm_sub_add z w, show 0.4 < ‖z‖ from h.far ne _]

theorem apart (j) : s.ρ - s.β j ≠ 0 := by
  intro k
  have := h.east j
  simp [b, sub_eq_zero.mp k] at this

theorem sail_sq (i x) : s.sail i x ^ 2 = s.tailProd i x := by
  rw [sail, mul_pow, csq, ← Finset.prod_pow, tailProd, tailProd, neg_mul,
    ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [csq, mul_div_cancel₀ _ (h.apart j)]

theorem sail_bound (i) {t : ℂ} (ht : |t.im| ≤ 1/8) : 0.07 ≤ ‖s.sail i (s.track i t)‖ := by
  have k : (0.17 : ℝ) ^ 3 ≤ ‖s.sail i (s.track i t)‖^2 := by
    rw [← norm_pow, h.sail_sq, tailProd, norm_neg, norm_prod, ← card i, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (by intros; norm_num) fun j hj => ?_
    simpa using h.avoids_seg (Finset.mem_erase.mp hj).1.symm ht
      (left_mem_Icc.mpr zero_le_one)
  nlinarith [norm_nonneg (s.sail i (s.track i t))]

theorem sail_ne (i) {t : ℂ} (ht : |t.im| ≤ 1/8) : s.sail i (s.track i t) ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (h.sail_bound i ht))

theorem slit {i j} (ne : i ≠ j) {t : ℂ} (ht : |t.im| ≤ 1/8) :
    (s.track i t - s.β j)/(s.ρ - s.β j) ∈ Complex.slitPlane := by
  by_contra bad
  obtain ⟨a, ha, e⟩ := crosses (h.apart _) bad
  have := h.avoids_seg ne ht ⟨ha.1, ha.2.le⟩
  rw [e, norm_zero] at this
  norm_num at this

theorem sail_diff (i) {t : ℂ} (ht : |t.im| ≤ 1/8) :
    DifferentiableAt ℂ (s.sail i) (s.track i t) := by
  unfold sail
  apply DifferentiableAt.mul (by fun_prop)
  refine DifferentiableAt.fun_finsetProd ?_
  intro j hj
  refine DifferentiableAt.comp (f := fun x => (x - s.β j)/(s.ρ-s.β j)) _
    (Complex.differentiableAt_sqrt (h.slit (Finset.mem_erase.mp hj).1.symm ht)) (by fun_prop)

theorem diff (i k) {t : ℂ} (ht : |t.im| ≤ 1/8) : DifferentiableAt ℂ (s.density i k) t := by
  have dt : DifferentiableAt ℂ (s.track i) t := by unfold track; fun_prop
  unfold density
  refine DifferentiableAt.div ?_ ((h.sail_diff i ht).comp t dt) (h.sail_ne i ht)
  by_cases hz : k = 0
  · simp [hz]
  · simpa [hz]

theorem bound (i k) {t : ℂ} (ht : |t.im| ≤ 1/8) : ‖s.density i k t‖ ≤ 100 := by
  rw [density, norm_div, div_le_iff₀ (norm_pos_iff.mpr (h.sail_ne i ht))]
  split
  · rw [norm_one]
    linarith [h.sail_bound i ht]
  linarith [h.sail_bound i ht, h.track_bound ht i]

theorem eval_arm (i) (x : ℂ) :
    (quintic ℂ).eval x = (x - s.ρ)*(s.β i - x)*s.tailProd i x := by
  rw [h.eval, Fintype.prod_option, show s.root none = s.ρ from rfl,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), tailProd]
  simp only [root, others]; ring

theorem period_matrix :
    J.period = |(Matrix.of fun k i =>
      4 * (∫ t in (0:ℝ)..π/2, s.density (i, false) k t).re).det| := by
  let y (i) (t : ℂ) :=
    s.b i * (Complex.sin t * Complex.cos t) * s.sail i (s.track i t)
  have eq i t : y i t ^ 2 = (quintic ℂ).eval (s.track i t) := by
    rw [h.eval_arm i, show s.β i - s.track i t = s.b i * Complex.cos t ^ 2 by
      unfold track b
      linear_combination (s.ρ - s.β i) * Complex.sin_sq_add_cos_sq t]
    unfold y
    rw [mul_pow, h.sail_sq]
    unfold track
    ring
  have dx i t : HasDerivAt (s.track i) (s.b i * (2 * Complex.sin t * Complex.cos t)) t := by
    unfold track
    refine HasDerivAt.const_add _ (HasDerivAt.const_mul _ ?_)
    simpa using (Complex.hasDerivAt_sin t).fun_pow 2
  have strip (t : ℝ) : |(t : ℂ).im| ≤ 1/8 := by norm_num
  let r (i : Ray) : Run s i := {
    p t := ⟨_, _, eq i t⟩
    x := s.track_real i
    z t := 1 / s.sail i (s.track i t)
    hz := by
      simpa [density] using (show Continuous (fun t : ℝ => s.density i 0 t) from
        continuous_iff_continuousAt.mpr fun t =>
          (h.diff i 0 (strip t)).continuousAt.comp Complex.continuous_ofReal.continuousAt)
    dy := by
      intro t
      have yd : DifferentiableAt ℂ (y i) t :=
        (by fun_prop : DifferentiableAt ℂ _ _).mul
          ((h.sail_diff i (strip t)).comp _ (dx i _).differentiableAt)
      exact (yd.restrictScalars ℝ).comp t Complex.ofRealCLM.differentiableAt
    dx := by
      intro t
      have ne := h.sail_ne i (strip t)
      change HasDerivAt _ (_ * (2 * y i t)) t
      rw [show 1 / _ * (2 * y i t) =
        s.b i * (2 * Complex.sin t * Complex.cos t) by unfold y; field_simp]
      exact (dx i t).comp_ofReal
  }
  have he i k t : (r i).rate k t = s.density i k t := by
    simp [r, Run.rate, density]
    split <;> simp [div_eq_mul_inv]
  rw [Fan.period h (fun i => r _)]
  simp_rw [he]

end Good
end Fan
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Star
