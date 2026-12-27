module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Norm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.P1Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Decay
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Sampling
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Inversion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Integral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Continuous
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Varying-window zeta estimate: setup
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Zeta

open BSD.P1 Real MeasureTheory
open Set hiding center
open scoped ContDiff ComplexConjugate

/-- A compactly supported test, at a dilation X, modulation ξ and arbitrary phase. -/
structure Probe (D : ℝ) where
  f : ℝ → ℂ
  smooth : ContDiff ℝ ∞ f
  D1 : 1 ≤ D
  supp : Function.support f ⊆ Icc (-D) D
  T : ℝ
  R : ℝ
  T1 : 1 ≤ T
  lo : l2 f ≤ R
  hi : l2 (deriv f) ≤ T*R
  X : ℝ
  large : 2 ≤ X
  ξ : ℝ
  c : ℂ
  unit : ‖c‖ = 1

namespace Probe
variable {D : ℝ} (p : Probe D)

lemma short : HasCompactSupport p.f :=
  .of_support_subset_isCompact isCompact_Icc p.supp

def modulated (t : ℝ) : ℂ := p.f t * phase t p.ξ

def Right : Prop := D+1 ≤ log p.X

lemma left (hp : p.Right) (t : ℝ) (ht : t + log p.X ≤ 0) : p.f t = 0 := by
  by_contra hn
  unfold Right at hp
  linarith [(p.supp hn).1]

def pos (t : ℝ) : ℂ :=
  Complex.exp ((-1/2) * ↑t) * (p.c * p.modulated (t - log p.X))

def symm : ℝ → ℂ := p.pos + (fun t ↦ conj (p.pos (-t)))

def test (s : ℂ) : ℂ := laplace p.symm (s - 1/2)
def plus (s : ℂ) : ℂ := laplace p.pos (s - 1/2)

lemma one_le : 1 ≤ p.X := le_trans (by norm_num) p.large
lemma X_pos : 0 < p.X := zero_lt_one.trans_le p.one_le

lemma cont_pos : ContDiff ℝ ∞ p.pos := by
  unfold pos modulated phase
  have := p.smooth
  have hc : ContDiff ℝ ∞ Complex.ofReal := Complex.ofRealCLM.contDiff
  fun_prop

lemma short_pos : HasCompactSupport p.pos := by
  unfold pos modulated
  apply HasCompactSupport.mul_left
  apply HasCompactSupport.mul_left
  apply HasCompactSupport.mul_right
  exact p.short.comp_homeomorph (Homeomorph.subRight _)

private lemma cont_neg : ContDiff ℝ ∞ (fun t ↦ conj (p.pos (-t))) :=
  Complex.conjCLE.contDiff.comp (p.cont_pos.comp (by fun_prop))

private lemma short_neg : HasCompactSupport (fun t ↦ conj (p.pos (-t))) :=
  (p.short_pos.comp_homeomorph (Homeomorph.neg ℝ)).comp_left (map_zero (starRingEnd ℂ))

lemma cont_symm : ContDiff ℝ ∞ p.symm := p.cont_pos.add p.cont_neg

lemma short_symm : HasCompactSupport p.symm := p.short_pos.add p.short_neg

lemma symm_of_right (hp : p.Right) (t : ℝ) (ht : 0 ≤ t) :
    p.symm t = p.pos t := by
  have : p.pos (-t) = 0 := by simp [pos, modulated, p.left hp (-t - log p.X) (by linarith)]
  simp [symm, this]

private lemma integrable {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) (z : ℂ) :
    Integrable (fun x : ℝ ↦ Complex.exp (z*x) * f x) :=
  Continuous.integrable_of_hasCompactSupport ((by fun_prop : Continuous _).mul hf.continuous)
    hs.mul_left

lemma test_eq (s : ℂ) :
    p.test s = p.plus s + conj (p.plus (1-conj s)) := by
  rw [test, symm, plus, plus, laplace_add (integrable p.cont_pos p.short_pos _)
    (integrable p.cont_neg p.short_neg _), laplace_conj, laplace_reflect]
  simp only [map_sub, map_div₀, map_ofNat, map_one]
  ring_nf

lemma test_symm (s : ℂ) :
    p.test (1-conj s) = conj (p.test s) := by simp [p.test_eq, add_comm]

lemma test_diff : Differentiable ℂ p.test := by
  refine Differentiable.comp (g := laplace p.symm) ?_ (by fun_prop)
  exact fun z ↦ (analyticAt_laplace (.of_forall (integrable p.cont_symm p.short_symm))).differentiableAt

lemma plus_eq (s : ℂ) :
    p.plus s = p.c * Complex.exp ((s-1)*↑(log p.X)) * laplace p.modulated (s-1) := by
  rw [plus]
  unfold pos
  rw [laplace_mul_exp, laplace_const_mul, laplace_shift,
    show s - 1/2 + -1/2 = s-1 by ring, mul_assoc]

lemma plus_one : p.plus 1 = p.c * hat p.f p.ξ := by
  simp [p.plus_eq, laplace, modulated, hat]

lemma laplace_modulated (z : ℂ) :
    laplace p.modulated z = laplace p.f (z - Complex.I * p.ξ) := by
  rw [sub_eq_add_neg, ← laplace_mul_exp]
  congr 1
  ext1 t
  simp only [modulated, phase]
  ring_nf

lemma test_endpoints :
    (p.test 0 + p.test 1).re = 2 * (p.c * hat p.f p.ξ).re + 2 * (p.plus 0).re := by
  simp only [p.test_eq, map_zero, map_one, sub_self, sub_zero, Complex.add_re, Complex.conj_re,
    p.plus_one]; ring

lemma test_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ z, z.re ∈ Icc (-1) 2 → ‖p.test z‖ ≤ C / (1+|z.im|)^2 := by
  let g (_ : Unit) := p.symm
  have hd : HasDecay 3 g :=
    .of_compact (finite_range _) (fun _ ↦ p.cont_symm) (fun _ ↦ p.short_symm)
  have := decayNorm_nonneg 3 2 g
  refine ⟨2 / (3-2) * 3^2 * decayNorm 3 2 g + 1, by positivity, fun z hz ↦ ?_⟩
  have hz' : |(z - 1/2).re| ≤ 2 := by
    simp
    rw [abs_le]
    constructor <;> linarith [hz.1, hz.2]
  rw [le_div_iff₀' (by positivity)]
  calc
    _ ≤ (2 + ‖z - 1/2‖)^2 * ‖p.test z‖ := by
      gcongr
      · norm_num
      · simpa using Complex.abs_im_le_norm (z - 1/2)
    _ ≤ _ := (hd.laplace_rapid (by norm_num) hz' 2 ()).trans (le_add_of_nonneg_right zero_le_one)

private lemma meas : AEStronglyMeasurable (fun y ↦ p.test (center y)) volume :=
  (p.test_diff.continuous.comp (by unfold center; fun_prop)).aestronglyMeasurable

lemma test_integrable : Integrable (fun y ↦ p.test (center y)) := by
  obtain ⟨C, _, h⟩ := p.test_bound
  refine (integrable_weight.const_mul C).mono' p.meas (.of_forall fun y ↦ ?_)
  simpa [div_eq_mul_inv] using h (center y) (by norm_num)

lemma log_integrable : Integrable (fun y ↦ ‖p.test (center y)‖ * log (2+|y|)) := by
  obtain ⟨C, _, h⟩ := p.test_bound
  refine (integrable_log_weight.const_mul C).mono' (p.meas.norm.mul ?_) (.of_forall fun y ↦ ?_)
  · exact (by fun_prop : Measurable (fun y : ℝ ↦ log (2+|y|))).aestronglyMeasurable
  · have : 0 ≤ log (2+|y|) := log_nonneg (by linarith [abs_nonneg y])
    rw [Real.norm_of_nonneg (by positivity), ← mul_div_assoc, mul_div_right_comm]
    gcongr
    simpa using h (center y) (by norm_num)

lemma inversion (hp : p.Right) (t : ℝ) (ht : 0 ≤ t) :
    (∫ y : ℝ, Complex.exp (-Complex.I * y * t) * p.test (center y)) = (2 * π) * p.pos t := by
  have hi := p.test_integrable
  have he (y : ℝ) : p.test (center y) = laplace p.symm (Complex.I * y) := by
    rw [test, center, add_sub_cancel_left]
  rw [← p.symm_of_right hp t ht, mul_comm _ (p.symm t), ← div_eq_iff
    (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr pi_ne_zero))]
  simp only [he] at hi ⊢
  exact laplace_inversion (p.cont_symm.continuous.integrable_of_hasCompactSupport p.short_symm)
    hi p.cont_symm.continuous.continuousAt

lemma R0 : 0 ≤ p.R := l2_nonneg.trans p.lo

def scale : ℝ := √p.T * p.R

lemma scale0 : 0 ≤ p.scale := mul_nonneg (sqrt_nonneg _) p.R0
lemma le_scale : p.R ≤ p.scale := le_mul_of_one_le_left p.R0 (one_le_sqrt.mpr p.T1)

lemma fshort : Short p.f := .of_cont p.smooth.continuous p.short
lemma dshort : Short (deriv p.f) := by simpa using iter_short p.smooth p.short 1

lemma sup (x : ℝ) : ‖p.f x‖ ≤ 2 * p.scale := by
  have h := sample_sobolev (a := fun _ : Unit ↦ x) (b := fun _ ↦ x+1) (t := fun _ ↦ x)
    p.smooth.continuous (p.smooth.continuous_deriv (by simp))
    p.fshort.mem p.dshort.mem (fun y ↦ (p.smooth.differentiable (by simp) y).hasDerivAt)
    zero_lt_one ⟨by simp, by simp [Pairwise]⟩ (by simp) (by simp)
  simp only [Fintype.sum_unique, one_mul] at h
  refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) p.scale0)
  have ht := p.T1
  have : 0 ≤ l2 p.f := l2_nonneg
  have : 0 ≤ l2 (deriv p.f) := l2_nonneg
  have := p.R0
  apply h.trans
  calc
    _ ≤ p.R ^ 2 + 2 * (p.R * (p.T * p.R)) := by
      gcongr
      · exact p.lo
      · exact p.lo
      · exact p.hi
    _ ≤ _ := by
      rw [scale, mul_pow, mul_pow, sq_sqrt (by positivity)]
      nlinarith [sq_nonneg p.R]

lemma l1 : ∫ x, ‖p.f x‖ ≤ √(2*D) * p.R := by
  have := p.D1
  apply (l2_l1_supp p.fshort measurableSet_Icc p.supp (by simp)).trans
  rw [volume_real_Icc, sub_neg_eq_add, ← two_mul, max_eq_left (by positivity)]
  gcongr
  exact p.lo

lemma norm_modulated (t : ℝ) : ‖p.modulated t‖ = ‖p.f t‖ := by simp [modulated, norm_phase]

lemma plus_zero :
    ‖p.plus 0‖ ≤ exp D * √(2*D) * p.R / p.X := by
  rw [p.plus_eq, norm_mul, norm_mul, p.unit, one_mul, Complex.norm_exp, zero_sub,
    neg_one_mul, Complex.neg_re, Complex.ofReal_re, exp_neg, exp_log p.X_pos,
    inv_mul_eq_div]
  have := p.X_pos
  gcongr
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left p.l1 (by positivity))
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (p.fshort.integrable.norm.const_mul _) (.of_forall fun x ↦ ?_)
  rw [norm_mul, p.norm_modulated, Complex.norm_exp, neg_one_mul, Complex.neg_re, Complex.ofReal_re]
  by_cases hx : p.f x = 0
  · simp [hx]
  gcongr
  linarith [(p.supp hx).1]

/-- Transform of the balanced profile. -/
def stripe (g : ℝ → ℂ) (u : ℝ) : ℂ :=
  laplace g (-1/2 - Complex.I * u)

lemma center_bound (y : ℝ) :
    ‖p.test (center y)‖ ≤ 2 / √p.X * ‖stripe p.f (p.ξ - y)‖ := by
  rw [p.test_eq]
  apply (norm_add_le ..).trans
  simp only [conj_center, one_sub_center, neg_neg, RCLike.norm_conj, ← two_mul]
  rw [p.plus_eq, p.laplace_modulated, norm_mul, norm_mul, p.unit, one_mul, Complex.norm_exp,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.sub_re, Complex.one_re, center_re, stripe, Complex.ofReal_sub,
    show -1 / 2 - Complex.I * ((p.ξ:ℂ) - y) = center y - 1 - Complex.I * p.ξ by unfold center; ring,
    sqrt_eq_rpow, rpow_def_of_pos p.X_pos, div_eq_mul_inv (2:ℝ), ← exp_neg,
    show -(log p.X * (1/2)) = (1/2-1) * log p.X by ring, mul_assoc]

lemma edge (u : ℝ) :
    |u| * ‖stripe p.f u‖ ≤ ‖stripe (deriv p.f) u‖ := by
  have hd : HasDecay 3 (fun _ : Unit ↦ p.f) :=
    .of_compact (finite_range _) (fun _ ↦ p.smooth) (fun _ ↦ p.short)
  let z := -1/2 - Complex.I * u
  rw [stripe, stripe, hd.laplace_deriv (show |z.re| < 3 by norm_num [z]) (), norm_neg, norm_mul]
  gcongr
  simpa [z] using Complex.abs_im_le_norm z

private def cover (g : ℝ → ℂ) (x : ℝ) := g x * Complex.exp ((-1/2)*x)

private lemma stripe_hat (g : ℝ → ℂ) :
    stripe g = hat (cover g) := by
  ext1 u
  unfold stripe laplace hat cover phase
  congr 1
  ext1 x
  rw [mul_comm _ (g x), mul_assoc, ← Complex.exp_add]
  ring_nf

lemma stripe_cont : Continuous (stripe p.f) := by
  rw [stripe_hat]
  exact (p.fshort.mul (by fun_prop)).hat_contDiff.continuous

variable {ι : Type*} [Fintype ι] {a u v : ι → ℝ}

private lemma sample_aux (hD : 1 ≤ D) (ha : Apart a (fun i ↦ a i + 1))
    (hu : ∀ i, u i ∈ Icc (a i) (a i + 1))
    {g : ℝ → ℂ} (hg : Short g) (hs : Function.support g ⊆ Icc (-D) D)
    (v : ι → ℝ) :
    ∑ i, v i * ‖stripe g (u i)‖ ≤
      √(∑ i, v i ^ 2) * (5 * √(1+D) * exp D) * l2 g := by
  have hc : Short (cover g) := hg.mul (by fun_prop)
  have hm : l2 (cover g) ≤ exp D * l2 g := by
    refine l2_le_mul (by positivity) hg.mem (.of_forall fun x ↦ ?_)
    rw [cover, mul_comm, norm_mul, Complex.norm_exp]
    by_cases hx : g x = 0
    · simp [hx]
    gcongr
    simp
    linarith [(hs hx).1]
  rw [stripe_hat, mul_assoc, mul_assoc _ (exp D)]
  apply (Real.sum_mul_le_sqrt_mul_sqrt ..).trans
  gcongr
  apply le_trans _ (mul_le_mul_of_nonneg_left hm (by positivity))
  refine sample_hat (m := 0) hc (by positivity) (fun x hx ↦ ?_) zero_lt_one ha (by simp) hu
  rw [sub_zero]
  exact abs_le.mpr (hs (left_ne_zero_of_mul hx))

def roll (t : ℝ) := 2 + |t| / p.T

lemma one_le_roll (t : ℝ) : 1 ≤ p.roll t := by
  have := p.T1
  exact le_add_of_le_of_nonneg (by norm_num) (by positivity)

/-- Unit-bin weighted ℓ² estimate (dual form). In particular we may sample at
bin maxima. -/
lemma sample (ha : Apart a (fun i ↦ a i + 1)) (hu : ∀ i, u i ∈ Icc (a i) (a i + 1))
    (hv : ∀ i, 0 ≤ v i) :
    ∑ i, v i * (p.roll (u i) * ‖stripe p.f (u i)‖) ≤
      √(∑ i, v i ^ 2) * (15 * √(1+D) * exp D) * p.R := by
  let C := √(∑ i, v i ^ 2) * (5 * √(1+D) * exp D)
  have hC : 0 ≤ C := by unfold C; positivity
  have := p.T1
  have hd : Function.support (deriv p.f) ⊆ Icc (-D) D :=
    ((subset_tsupport _).trans tsupport_deriv_subset).trans (closure_minimal p.supp isClosed_Icc)
  calc
    _ ≤ (∑ i, v i * ‖stripe p.f (u i)‖) * 2 +
        (∑ i, v i * ‖stripe (deriv p.f) (u i)‖) / p.T := by
      rw [Finset.sum_mul, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [roll, add_mul, div_mul_eq_mul_div, mul_right_comm (v i) _ 2,
        mul_assoc, mul_div_assoc (v i), ← mul_add]
      have := hv i
      gcongr
      exact p.edge _
    _ ≤ C * p.R * 2 + (C * (p.T*p.R)) / p.T := by
      gcongr
      · exact (sample_aux p.D1 ha hu p.fshort p.supp v).trans (mul_le_mul_of_nonneg_left p.lo hC)
      · exact (sample_aux p.D1 ha hu p.dshort hd v).trans (mul_le_mul_of_nonneg_left p.hi hC)
    _ = _ := by
      rw [mul_div_assoc, mul_div_cancel_left₀ _ (by positivity)]
      unfold C
      ring

end Probe
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Zeta
