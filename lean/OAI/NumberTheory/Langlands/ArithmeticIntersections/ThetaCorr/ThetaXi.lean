module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ThetaCorr
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ThetaClosure
import Mathlib.NumberTheory.LSeries.Dirichlet
import OAI.Analysis.Langlands.LaplaceVerticalStrips

/-!
# Two calculations with the derivative of xi

The formula for xi'/xi by log differentiation; the formula for xi' by differentiation
under the integral.
The identity comparing them yields a pointwise oddness relation. See P1 scalar:annihilator;
throughout, use kernels already convolved with q to work with functions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ThetaCorr

open Analysis.Langlands

open _root_.MeasureTheory Filter Set
open scoped Topology
open Complex ArithmeticFunction

variable {s z : ℂ}

private lemma prime_log_deriv (hs : 1 < s.re) :
    primesL univ (1/2-s) = -deriv riemannZeta s / riemannZeta s := by
  rw [primesL, integral_primeMeasure (primes_far _ (by simp; linarith)),
    ← LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs, LSeries]
  let P (m : powersOf univ) := primeValue m
  have hi : Function.Injective P := primeValue_injective.comp Subtype.val_injective
  rw [← hi.tsum_eq]
  · refine tsum_congr fun ⟨m,_⟩ => ?_
    have hp := primeValue_pos m
    dsimp only [P]
    have hv : vonMangoldt (primeValue m) = logPrime m.1 :=
      (vonMangoldt_apply_pow m.2.pos.ne').trans (vonMangoldt_apply_prime m.1.2)
    rw [LSeries.term_of_ne_zero hp.ne', hv, cpow_def_of_ne_zero (by exact_mod_cast hp.ne'),
      real_smul, primeWeight]
    have he : Complex.log (primeValue m) = primeTime m := by
      rw [← log_primeValue, ofReal_log (by positivity), ofReal_natCast]
    push_cast
    rw [he, mul_assoc, ← exp_add, div_eq_mul_inv _ (exp _), ← Complex.exp_neg]
    ring_nf
  · intro n hn
    have hp : IsPrimePow n := by
      by_contra h
      exact hn (by simp [LSeries.term, vonMangoldt_eq_zero_iff.mpr h])
    obtain ⟨p,k,hp,hk,e⟩ := hp
    exact ⟨⟨(⟨p, Nat.prime_iff.mpr hp⟩, ⟨k,hk⟩), trivial⟩, e⟩

lemma deriv_xi (hs : 1 < s.re) :
    deriv xi s = xi s * (s⁻¹ + (s-1)⁻¹ - primesL univ (1/2-s) + digammaℝ s) := by
  have e : xi =ᶠ[𝓝 s] fun z => z * (z-1) * Gammaℝ z * riemannZeta z / 2 := by
    filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds hs)] with z hz
    have h0 : z ≠ 0 := by rintro rfl; norm_num at hz
    rw [xi_eq z h0 (by rintro rfl; simp at hz), riemannZeta_def_of_ne_zero h0]
    have hg : Gammaℝ z ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by linarith)
    field_simp
  have hg := Gammaℝ_ne_zero_of_re_pos (lt_trans zero_lt_one hs)
  have hz := riemannZeta_ne_zero_of_one_lt_re hs
  have h0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have h1 : s ≠ 1 := by rintro rfl; simp at hs
  have gd : DifferentiableAt ℂ Gammaℝ s := by
    simpa using (differentiable_Gammaℝ_inv s).fun_inv (inv_ne_zero hg)
  have zd := differentiableAt_riemannZeta h1
  have id := hasDerivAt_id' s
  rw [e.deriv_eq, e.eq_of_nhds,
    ((((id.fun_mul (id.sub_const 1)).fun_mul gd.hasDerivAt).fun_mul zd.hasDerivAt).div_const 2).deriv,
    prime_log_deriv hs, digammaℝ, logDeriv, Pi.div_apply]
  have : s - 1 ≠ 0 := sub_ne_zero.mpr h1
  field_simp
  ring

lemma thetaLap (z : ℂ) : HasLap thetaB z (xi (1/2-z)) := by
  have h : HasLap thetaB (-z) (xi (1/2-z)) := ⟨thetaB_laplaceIntegrable _, by
    rw [thetaB_laplace, sub_eq_add_neg]⟩
  simpa only [thetaB_even] using h.reflect

lemma thetaLap_deriv (z : ℂ) :
    HasLap (fun x => -x * thetaB x) z (deriv xi (1/2-z)) := by
  have h : HasLap (fun x => x * thetaB x) (-z) (deriv xi (1/2 + -z)) := by
    have hi : ∀ᶠ w in 𝓝 (-z), LaplaceIntegrable (fun x => (thetaB x : ℂ)) w :=
      Eventually.of_forall thetaB_laplaceIntegrable
    constructor
    · simpa using laplaceIntegrable_pow_smul hi 1
    · have h := hasDerivAt_laplace hi
      rw [funext thetaB_laplace] at h
      have h' := (xi_entire _).hasDerivAt.scomp (-z) ((hasDerivAt_id' _).const_add (1/2))
      simpa using h.unique h'
  simpa only [thetaB_even, sub_eq_add_neg] using h.reflect

lemma thetaMoment : Integrable (fun x => |x| * thetaB x) := by
  have e x : |-x * thetaB x| = |x| * thetaB x := by rw [abs_mul, abs_neg, abs_of_pos (thetaB_pos x)]
  simpa only [e] using (thetaLap_deriv 0).integrable.abs

lemma thetaBound (z : ℂ) : ∃ C, ∀ x, ‖Real.exp (z.re*x)*thetaB x‖ ≤ C := by
  obtain ⟨C, hC, h⟩ := thetaB_exp_decay 0 |z.re|
  simp only [iteratedDeriv_zero] at h
  refine ⟨C, fun x => ?_⟩
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left (h x) (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm, ← Real.exp_add]
  refine mul_le_of_le_one_right hC (Real.exp_le_one_iff.mpr ?_)
  rw [neg_mul, ← abs_mul]
  exact sub_nonpos.mpr (le_abs_self _)

lemma conv_theta {f : ℝ → ℝ} {w : ℂ} (hf : HasLap f z w) :
    (∀ y, Integrable (fun x => thetaB (y-x)*f x)) ∧ Continuous (fun y => ∫ x, thetaB (y-x)*f x) :=
  hf.conv_good thetaB_smooth.continuous (thetaBound z)

def poleExp (a : ℝ) : ℝ → ℝ :=
  (Ioi 0).indicator (fun x => Real.exp (a*x))

lemma poleExp_lap (a : ℝ) (hz : z.re+a < 0) :
    HasLap (poleExp a) z (-(z+a)⁻¹) := by
  have h : (z+a).re < 0 := by simpa
  have e : (fun x : ℝ => exp (z*x) • (poleExp a x : ℂ)) =
      (Ioi 0).indicator (fun x : ℝ => exp ((z+a)*x)) := by
    ext1 x
    by_cases hx : x ∈ Ioi 0 <;> simp [poleExp, hx, add_mul, exp_add]
  constructor
  · rw [LaplaceIntegrable, e, integrable_indicator_iff measurableSet_Ioi]
    exact integrableOn_exp_mul_complex_Ioi h _
  · rw [laplace, e, integral_indicator measurableSet_Ioi, integral_exp_mul_complex_Ioi h]
    simp [div_eq_mul_inv]

def polePlus (x : ℝ) := poleExp (1/2) x + poleExp (-(1/2)) x

lemma polePlus_lap (hz : z.re < -(1/2)) :
    HasLap polePlus z ((1/2-z)⁻¹ + (1/2-z-1)⁻¹) := by
  have h := (poleExp_lap (z := z) (1/2) (by linarith)).add
    (poleExp_lap (-(1/2)) (by linarith))
  push_cast at h
  rw [add_comm, show 1/2-z-1 = -(z+1/2) by ring, show 1/2-z = -(z+-(1/2)) by ring,
    inv_neg, inv_neg]
  exact h

variable (S : Set Nat.Primes) (r u : ℝ)

/-- Positive-time half of k (before convolution), convolved with q. -/
def kPlus (x : ℝ) :=
  (∫ y, pulseCorr r u (x-y)*polePlus y) - primes Sᶜ r u x

lemma kPlus_lap (hz : z.re < -(1/2)) :
    HasLap (kPlus S r u) z (((1/2-z)⁻¹ + (1/2-z-1)⁻¹ - primesL Sᶜ z)*Q r u z) := by
  rw [sub_mul]
  exact ((polePlus_lap hz).conv (q_lap ..)).sub (primes_lap _ _ _ (primes_far _ hz))

lemma kPlus_far : ∃ v, HasLap (kPlus S r u) (-1) v :=
  ⟨_, kPlus_lap _ _ _ (by norm_num)⟩

/-- Positive-time corrected kernel d, convolved with q. -/
def dq (x : ℝ) := kPlus S r u x + corrPlus S r u x

variable {S}

lemma dq_lap (hS : IsSparse S) (hz : z.re < -(1/2)) :
    HasLap (dq S r u) z
      (((1/2-z)⁻¹ + (1/2-z-1)⁻¹ - primesL univ z + digammaℝ (1/2-z))*Q r u z) := by
  have e : primesL univ z = primesL S z + primesL Sᶜ z := by
    unfold primesL
    rw [← primeMeasure_add_compl S]
    exact integral_add_measure (primes_far _ hz) (primes_far _ hz)
  rw [e]
  unfold dq
  convert (kPlus_lap S r u hz).add (corrPlus_lap r u hS (by linarith)) using 1
  ring

lemma dq_far (hS : IsSparse S) : ∃ v, HasLap (dq S r u) (-1) v :=
  ⟨_, dq_lap _ _ hS (by norm_num)⟩

lemma dq_smooth (hS : IsSparse S) :
    (fun y => ∫ x, thetaB (y-x) * dq S r u x) =
    (fun y => ∫ x, pulseCorr r u (y-x) * (-x * thetaB x)) := by
  obtain ⟨_, hd⟩ := dq_far r u hS
  have hq : ∃ C, ∀ y, ‖Real.exp ((0:ℂ).re*y) * pulseCorr r u y‖ ≤ C := by
    obtain ⟨C,hC⟩ := (pulseCorr_continuous r u).norm.bddAbove_range_of_hasCompactSupport
      (pulseCorr_hasCompactSupport r u).norm
    exact ⟨C, fun y => by simpa using hC (mem_range_self y)⟩
  apply HasLap.ext (conv_theta hd).2
    ((thetaLap_deriv 0).conv_good (pulseCorr_continuous r u) hq).2 (-1)
  intro z hz
  refine ⟨_, ?_, (thetaLap_deriv z).conv (q_lap ..)⟩
  rw [deriv_xi (by rw [sub_re, hz]; norm_num), sub_sub_cancel, mul_comm (xi _),
    mul_right_comm]
  exact (dq_lap r u hS (by linarith)).conv (thetaLap z)

/-- d*q smoothed against B is odd. -/
lemma dq_odd (hS : IsSparse S) (y : ℝ) :
    (∫ x, thetaB (-y-x) * dq S r u x) = -(∫ x, thetaB (y-x) * dq S r u x) := by
  have e := congrFun (dq_smooth r u hS)
  rw [e, e, ← integral_neg_eq_self]
  simp_rw [← neg_sub', pulseCorr_neg, thetaB_even]
  simp [integral_neg]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ThetaCorr
