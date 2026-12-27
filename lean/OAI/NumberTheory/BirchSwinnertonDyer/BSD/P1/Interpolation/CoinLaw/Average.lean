module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Interpolation.Match
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Interpolation.Rademacher
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Integral


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1

namespace Interpolation
namespace CoinLaw

open MeasureTheory Real Set
open scoped ContDiff

variable {b : ℝ}

/-- Decaying envelope. -/
def phi (b x : ℝ) := exp (-b * √(1+x^2))

private lemma deriv_phi (b x : ℝ) :
    HasDerivAt (phi b) (phi b x * (-b * sin (arctan x))) x := by
  have hx := (((hasDerivAt_id' x).pow 2).const_add 1).sqrt (show 1+x^2 ≠ 0 by positivity)
  rw [sin_arctan]
  convert! (hx.const_mul (-b)).exp using 1
  simp only [Pi.pow_apply,phi]
  ring

-- As for reciprocal cosh, after factoring out the envelope we differentiate
-- a smooth function in an auxiliary bounded variable.
private lemma phi_iterated (b : ℝ) (k : ℕ) :
    ∃ p : ℝ → ℝ, ContDiff ℝ ∞ p ∧
      iteratedDeriv k (phi b) = fun x => phi b x * p (arctan x) := by
  induction k with
  | zero => exact ⟨fun _ => 1, contDiff_const, by simp⟩
  | succ k ih =>
    obtain ⟨p,hp,he⟩ := ih
    obtain ⟨hd,hd'⟩ := contDiff_infty_iff_deriv.mp hp
    refine ⟨fun y => -b * sin y * p y + deriv p y * cos y ^ 2, by fun_prop, ?_⟩
    rw [iteratedDeriv_succ,he]
    ext x
    refine ((deriv_phi b x).mul ((hd _).hasDerivAt.comp x (hasDerivAt_arctan x))).deriv.trans ?_
    dsimp
    rw [cos_arctan,div_pow,sq_sqrt (by positivity)]
    ring

abbrev base (b : ℝ) (_ : Unit) := phi b

lemma base_decay (hb : 0 < b) : HasDecay b (base b) := by
  constructor
  · intro j
    unfold base phi
    exact (contDiff_const.mul ((contDiff_const.add (contDiff_id.pow 2)).sqrt
      (fun x => show 1+x^2 ≠ 0 by positivity))).exp
  intro k
  obtain ⟨p,hp,he⟩ := phi_iterated b k
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := -(π/2)) (b := π/2)).exists_bound_of_continuousOn
    hp.continuous.continuousOn
  refine ⟨C, fun j x => ?_⟩
  rw [base, he, norm_mul, phi, norm_of_nonneg (exp_pos _).le,
    ← mul_assoc, ← exp_add]
  have hs : |x| ≤ √(1+x^2) := by
    rw [← sqrt_sq_eq_abs]
    exact sqrt_le_sqrt (by linarith)
  refine (mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr ?_)).trans
    (hC _ (Ioo_subset_Icc_self (arctan_mem_Ioo _)))
  linarith [mul_le_mul_of_nonneg_left hs hb.le]

section
variable (hb : 0 < b)
include hb

private lemma diff_phi (k : ℕ) : Differentiable ℝ (iteratedDeriv k (phi b)) :=
  ((base_decay hb).smooth ()).differentiable_iteratedDeriv k
    (by exact_mod_cast WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top k))

private lemma norm_phi {l k : ℕ} (hl : l ≤ k) (x y : ℝ) :
    ‖iteratedDeriv l (phi b) (x-y)‖ ≤
      decayNorm b k (base b) * exp (-b*|x|) * exp (b*|y|) := by
  rw [mul_assoc, ← exp_add]
  refine ((base_decay hb).iteratedDeriv_le hl () (x-y)).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (decayNorm_nonneg ..))
  have ht : |x| ≤ |x-y| + |y| := by simpa using abs_add_le (x-y) y
  linarith [mul_le_mul_of_nonneg_left ht hb.le]

end

variable {Ω ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
    {d : ι → ℝ} {M : ℝ → ℝ}

def average (μ : Measure Ω) (X : Ω → ℝ) (b : ℝ) (_ : Unit) (x : ℝ) :=
  ∫ w, phi b (x - X w) ∂μ

variable (h : CoinLaw d M μ X)
include h

lemma moments_abs (b : ℝ) : Integrable (fun w => exp (b*|X w|)) μ ∧
    ∫ w, exp (b*|X w|) ∂μ ≤ M b + M (-b) := by
  have hs := (h.moments b).1.add (h.moments (-b)).1
  have hbound w : exp (b*|X w|) ≤ exp (b*X w) + exp (-b*X w) := by
    rcases abs_choice (X w) with he|he
    · rw [he]; exact le_add_of_nonneg_right (exp_nonneg _)
    · rw [he,mul_neg,neg_mul]; exact le_add_of_nonneg_left (exp_nonneg _)
  have hi : Integrable (fun w => exp (b*|X w|)) μ := hs.mono'
    (measurable_const.mul (continuous_abs.measurable.comp h.meas)).exp.aestronglyMeasurable
    (.of_forall fun w => by rw [norm_of_nonneg (exp_nonneg _)]; exact hbound w)
  refine ⟨hi,(integral_mono hi hs hbound).trans ?_⟩
  rw [integral_add' (h.moments _).1 (h.moments _).1]
  exact add_le_add (h.moments _).2 (h.moments _).2

variable (hb : 0 < b)
include hb

private lemma integrable_phi (k : ℕ) (x : ℝ) :
    Integrable (fun w => iteratedDeriv k (phi b) (x - X w)) μ :=
  ((h.moments_abs b).1.const_mul _).mono'
    ((diff_phi hb k).continuous.measurable.comp (measurable_const.sub h.meas)).aestronglyMeasurable
    (.of_forall fun w => norm_phi hb le_rfl x (X w))

private lemma deriv_average (k : ℕ) (x : ℝ) :
    HasDerivAt (fun t => ∫ w, iteratedDeriv k (phi b) (t-X w) ∂μ)
      (∫ w, iteratedDeriv (k+1) (phi b) (x-X w) ∂μ) x := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le Filter.univ_mem
    (.of_forall fun t => (h.integrable_phi hb k t).1) (h.integrable_phi hb k x)
    (F' := fun t w => iteratedDeriv (k+1) (phi b) (t-X w))
    (h.integrable_phi hb (k+1) x).1 ?_
    ((h.moments_abs b).1.const_mul (decayNorm b (k+1) (base b))) ?_).2
  · exact .of_forall fun w t _ => (norm_phi hb le_rfl t (X w)).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (decayNorm_nonneg ..)
        (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr hb.le) (abs_nonneg _)))) (exp_nonneg _))
  · refine .of_forall fun w t _ => ?_
    rw [iteratedDeriv_succ]
    simpa using! ((diff_phi hb k) (t-X w)).hasDerivAt.comp t
      ((hasDerivAt_id' t).sub_const (X w))

lemma average_bound :
    HasDecay b (average μ X b) ∧
    ∀ k, decayNorm b k (average μ X b) ≤ decayNorm b k (base b) * (M b + M (-b)) := by
  obtain ⟨hi,hm⟩ := h.moments_abs b
  have he (k : ℕ) (j) : iteratedDeriv k (average μ X b j) =
      fun x => ∫ w, iteratedDeriv k (phi b) (x-X w) ∂μ := by
    induction k with
    | zero => simp only [iteratedDeriv_zero]; rfl
    | succ k ih => rw [iteratedDeriv_succ,ih]; exact funext fun x => (h.deriv_average hb k x).deriv
  refine hasDecay_and_norm_le _ (fun _ => mul_nonneg (decayNorm_nonneg ..)
    ((integral_nonneg fun _ => exp_nonneg _).trans hm)) ?_ ?_
  · exact fun j => contDiff_of_differentiable_iteratedDeriv fun k _ => by
      rw [he]
      exact fun x => (h.deriv_average hb k x).differentiableAt
  intro k l hl j x
  rw [he]
  have hbound := norm_integral_le_of_norm_le (hi.const_mul _)
    (.of_forall fun w => norm_phi hb hl x (X w))
  rw [integral_const_mul] at hbound
  refine (mul_le_mul_of_nonneg_left hbound (exp_nonneg _)).trans ?_
  rw [← mul_assoc, mul_left_comm, neg_mul, ← exp_add, add_neg_cancel, exp_zero, mul_one]
  exact mul_le_mul_of_nonneg_left hm (decayNorm_nonneg ..)

variable [IsProbabilityMeasure μ]

def sigma (d : ι → ℝ) := √(∑' i, d i ^ 2)

lemma average_lower (x : ℝ) :
    exp (-b*|x|) * exp (-b * (1 + sigma d)) ≤ average μ X b () x := by
  have hi := (h.moments_abs (-b)).1
  have hj := convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
    (.of_forall fun _ => mem_univ _) (h.integrable.abs.const_mul (-b)) hi
  rw [integral_const_mul] at hj
  rw [mul_add, exp_add, ← mul_assoc]
  have hl := (exp_le_exp.mpr (mul_le_mul_of_nonpos_left h.abs_le (by linarith : -b ≤ 0))).trans hj
  refine (mul_le_mul_of_nonneg_left hl (by positivity)).trans ?_
  rw [← integral_const_mul]
  have hp := h.integrable_phi hb 0 x
  rw [iteratedDeriv_zero] at hp
  refine integral_mono (hi.const_mul _) hp (fun w => ?_)
  dsimp only
  rw [← exp_add, ← exp_add, ← mul_add, ← mul_add, phi]
  refine exp_le_exp.mpr (mul_le_mul_of_nonpos_left ?_ (by linarith))
  have he : √(1+(x-X w)^2) ≤ 1 + |x-X w| := by
    rw [sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [sq_abs (x-X w), abs_nonneg (x-X w)]⟩
  linarith [abs_sub x (X w)]

open ProbabilityTheory

lemma average_transform {z : ℂ} (hz : |z.re| < b) :
    laplace (complexify (average μ X b) ()) z =
      complexMGF X μ z * laplace (complexify (base b) ()) z := by
  let f (x : ℝ) w := Complex.exp (z*x) * phi b (x-X w)
  have hi : Integrable (Function.uncurry f) (volume.prod μ) := by
    have hv := integrable_exp_neg_abs (sub_pos.mpr hz)
    refine ((hv.const_mul (decayNorm b 0 (base b))).mul_prod (h.moments_abs b).1).mono'
      ?_ (.of_forall fun ⟨x,w⟩ => ?_)
    · have := h.meas
      unfold Function.uncurry f phi
      fun_prop
    dsimp [f]
    rw [norm_mul, Complex.norm_exp, Complex.norm_real]
    have he : (z * (x:ℂ)).re ≤ |z.re| * |x| := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, ← abs_mul]
      exact le_abs_self _
    have hp := norm_phi hb (le_refl 0) x (X w)
    rw [iteratedDeriv_zero] at hp
    refine (mul_le_mul (exp_le_exp.mpr he) hp (norm_nonneg _) (exp_nonneg _)).trans_eq ?_
    rw [show -(b - |z.re|)*|x| = |z.re| *|x| + -b*|x| by ring, exp_add]
    ring
  have hout w : ∫ x, f x w = Complex.exp (z * X w) * laplace (complexify (base b) ()) z :=
    laplace_shift (complexify (base b) ()) (X w) z
  calc
    _ = ∫ x, ∫ w, f x w ∂μ := by
      simp [laplace,complexify,average,f,integral_const_mul,integral_complex_ofReal]
    _ = _ := by rw [integral_integral_swap hi]; simp [hout,integral_mul_const,complexMGF]

open Filter Topology

lemma average_jet {s : Finset ι} {t y : ℝ} (hs : ∀ i ∈ s, d i = t)
    (hy : Complex.cosh (iy y * t) = 0) {k : ℕ} (hk : k < s.card) :
    jet (average μ X b) y k () = 0 := by
  obtain ⟨G,hG,he⟩ := h.factor s
  have hz := iy_ok hb y
  let F (z : ℂ) := Complex.cosh (z * t)
  have hf : AnalyticAt ℂ F (iy y) := by unfold F Complex.cosh; fun_prop
  have h₁ : 1 ≤ analyticOrderAt F (iy y) :=
    Order.one_le_iff_ne_zero.mpr (hf.analyticOrderAt_ne_zero.mpr hy)
  have ha := (((h.average_bound hb).1.ofReal).laplaceAt hz ()).analyticAt
  refine (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha).mp ?_ k hk
  have hg := (hG (iy y)).mul ((base_decay hb).ofReal.laplaceAt hz ()).analyticAt
  have he' : laplace (complexify (average μ X b) ()) =ᶠ[𝓝 (iy y)]
      (F ^ s.card) * (G * laplace (complexify (base b) ())) := by
    filter_upwards [Complex.continuous_re.abs.continuousAt.eventually (gt_mem_nhds hz)]
      with z hz'
    have hh : ∏ i ∈ s, Complex.cosh (z * d i) = F z ^ s.card := by
      rw [← Finset.prod_const]
      exact Finset.prod_congr rfl fun i hi => by rw [hs i hi]
    rw [h.average_transform hb hz',congrFun he z,hh,mul_assoc]
    rfl
  rw [analyticOrderAt_congr he',analyticOrderAt_mul (hf.pow _) hg,analyticOrderAt_pow hf]
  refine le_add_right ?_
  simpa using nsmul_le_nsmul_right h₁ s.card

end CoinLaw
end Interpolation
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
