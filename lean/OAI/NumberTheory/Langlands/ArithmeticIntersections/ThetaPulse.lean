module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ThetaCorr.ThetaXi
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.MixedTent

/-!
# Smoothing the scalar pulse kernel

* kPlus is its one-sided half.
* The theta smoothing identity gives an upper bound on scalar kernel averages.
* Thus testing a packable mode kernel at one frequency with the tent gives a lower bound.
* Also, the two-point lower bound extends Laplace integrability of d*q to the open half-plane.
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open _root_.MeasureTheory Filter Set
open Complex

variable (S : Set Nat.Primes) (r u : ℝ)

namespace ThetaCorr

lemma polePlus_eq : polePlus = (Ioi 0).indicator poleDensity := by
  ext x
  by_cases hx : x ∈ Ioi 0 <;> simp [polePlus, poleExp, hx, poleDensity]
  ring_nf

private lemma pole_split (x : ℝ) :
    pole (fun y => pulseCorr r u (x-y)) =
      ((∫ y, pulseCorr r u (x-y) * polePlus y) +
        (∫ y, pulseCorr r u (-x-y) * polePlus y) : ℝ) := by
  have hi t : Integrable (fun y => pulseCorr r u (t-y) * polePlus y) := by
    rw [polePlus_eq]
    rw [show (fun y => pulseCorr r u (t-y) * (Ioi 0).indicator poleDensity y) =
      (Ioi 0).indicator (fun y => pulseCorr r u (t-y) * poleDensity y) by
        ext y; by_cases hy : y ∈ Ioi 0 <;> simp [hy]]
    exact (Continuous.integrable_of_hasCompactSupport (by fun_prop)
      ((pulseCorr_hasCompactSupport r u).comp_homeomorph (Homeomorph.subLeft t)).mul_right).indicator
      measurableSet_Ioi
  rw [pole_eq, ← integral_neg_eq_self (fun y => pulseCorr r u (-x-y)*_),
    ← integral_add (hi x) ((hi (-x)).comp_neg), ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [show ∀ᵐ y : ℝ, y ≠ 0 from by simp [ae_iff]] with y hy
  rw [polePlus_eq, ← neg_sub', pulseCorr_neg]
  rcases hy.lt_or_gt with h|h <;> simp [indicator, h, not_lt.mpr h.le, poleDensity_neg, mul_comm]

lemma kPlus_even (x : ℝ) :
    (pulseK S 1 1 r u x).re = kPlus S r u x + kPlus S r u (-x) := by
  classical
  have hi t : Integrable (fun y => pulseCorr r u (t-y)) (primeMeasure Sᶜ) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop)
      ((pulseCorr_hasCompactSupport r u).comp_homeomorph (Homeomorph.subLeft t))
  unfold kPlus
  rw [sub_add_sub_comm, pulseK, timeKernel, pole_split, ofReal_one, one_mul]
  refine congrArg Complex.re ?_ |>.trans (ofReal_re _)
  rw [ofReal_sub]
  congr 1
  rw [primes, primes, ← integral_add (hi x) (hi (-x)),
    integral_primeMeasure (f := fun y => pulseCorr r u (x-y) + pulseCorr r u (-x-y))
      ((hi x).add (hi (-x)))]
  have he y : pulseCorr r u (-x-y) = pulseCorr r u (x- -y) := by
    rw [show -x-y = -(x- -y) by ring, pulseCorr_neg]
  rw [ofReal_tsum]
  simp only [he, smul_eq_mul, ofReal_mul, ofReal_add]
  refine Eq.trans ?_ (tsum_subtype {m : Nat.Primes × ℕ+ | m.1 ∈ Sᶜ}
    (fun m => (primeWeight m : ℂ) *
      ((pulseCorr r u (x-primeTime m) : ℂ) + pulseCorr r u (x- -primeTime m)))).symm
  simp [indicator]

lemma kPlus_left {x : ℝ} (hx : x < -u) : kPlus S r u x = 0 := by
  have hq y (hy : 0 < y) : pulseCorr r u (x-y) = 0 := by
    by_contra h
    linarith [(pulseCorr_support r u h).1]
  have e y : pulseCorr r u (x-y) * polePlus y = 0 := by
    by_cases hy : y ∈ Ioi 0
    · rw [hq y hy, zero_mul]
    · rw [polePlus_eq, indicator_of_notMem hy, mul_zero]
  have p : primes Sᶜ r u x = 0 := integral_eq_zero_of_ae (by
    filter_upwards [primeMeasure_ae_pos _] with y hy using hq y hy)
  simp [kPlus, p, e]

lemma pulse_split (x : ℝ) :
    (pulseK S 1 1 r u x).re = (dq S r u x + dq S r u (-x)) - corrEven S r u x := by
  rw [kPlus_even]; unfold dq corrEven; ring

variable {S}

lemma theta_corrEven (hS : IsSparse S) (y : ℝ) :
    Integrable (fun x => thetaB (y-x)*corrEven S r u x) := by
  have h := corrEven_lap r u hS 0
  exact (conv_theta h).1 y

/-- Smoothing identity, after convolution by q. -/
lemma pulse_smooth (hS : IsSparse S) (y : ℝ) :
    Integrable (fun x => thetaB (y-x) * (pulseK S 1 1 r u x).re) ∧
    (∫ x, thetaB (y-x) * (pulseK S 1 1 r u x).re) =
      -(∫ x, thetaB (y-x) * corrEven S r u x) := by
  obtain ⟨_, hd⟩ := dq_far r u hS
  have h1 := (conv_theta hd).1 y
  have h2 : Integrable (fun x => thetaB (y-x) * dq S r u (-x)) := by
    simpa only [← neg_sub', thetaB_even] using ((conv_theta hd).1 (-y)).comp_neg
  have h3 := theta_corrEven r u hS y
  simp_rw [pulse_split, mul_sub, mul_add]
  refine ⟨(h1.add h2).sub h3, ?_⟩
  rw [integral_sub _ h3, integral_add h1 h2]
  · have he := dq_odd r u hS y
    rw [← integral_neg_eq_self] at he
    simp only [← neg_sub', thetaB_even] at he
    rw [he]
    ring
  · exact h1.add h2

end ThetaCorr

variable {S r u}
open ThetaCorr

lemma ScalarPacked.tentUpper (h : ScalarPacked S r u) (hS : IsSparse S) :
    TentUpper (fun x => (pulseK S 1 1 r u x).re) := by
  apply tentUpper_of_average (continuous_re.comp (pulseK_continuous ..)) h.lower
    thetaB_smooth.continuous (fun x => (thetaB_pos x).le) integrable_thetaB
    (integral_pos_of_integrable_nonneg_nonzero thetaB_smooth.continuous integrable_thetaB
      (fun x => (thetaB_pos x).le) (thetaB_pos 0).ne')
    thetaMoment (fun y => (pulse_smooth r u hS y).1)
  change Integrable (fun y => ∫ x, thetaB (y-x) * (pulseK S 1 1 r u x).re)
  simp_rw [(pulse_smooth r u hS _).2]
  have hc := corrEven_lap r u hS 0
  simp only [ofReal_zero, mul_zero, neg_zero] at hc
  exact (hc.conv (thetaLap 0)).integrable.neg

lemma MixedPacked.tent {a : ℝ} {b : Nat.Primes × ℕ+ → ℂ}
    (h : MixedPacked S a b r u) (hp : ScalarPacked S r u) (hS : IsSparse S) (hu : 0 < u) :
    TentLower (pulseK S a b r u) :=
  h.tentLower hu.le (hp.tentUpper hS)

variable {C : ℝ} {z : ℂ}

namespace ThetaCorr

lemma kPlus_lower (hl : ∀ x, u < x → C ≤ (pulseK S 1 1 r u x).re)
    (hz : z.re < 0) :
    ∃ (f : ℝ → ℝ) (v : ℂ), HasLap f z v ∧ ∀ x, f x ≤ kPlus S r u x := by
  let f x := if x ≤ u then kPlus S r u x else C
  have hf x : f x ≤ kPlus S r u x := by
    by_cases hx : x ≤ u
    · simp [f, hx]
    · have hx' : -x < -u := neg_lt_neg (lt_of_not_ge hx)
      have h := hl x (lt_of_not_ge hx)
      rwa [kPlus_even, kPlus_left S r u hx', add_zero, show C = f x by simp [f,hx]] at h
  have hi := (kPlus_lap S r u (z := z-1) (by simp; linarith)).weighted
  have h1 : IntegrableOn (fun x => Real.exp (z.re*x) * f x) (Iic u) := by
    have h := hi.integrableOn (s := Iic u)
    have hb : ∀ᵐ x ∂(volume.restrict (Iic u)), ‖Real.exp x‖ ≤ Real.exp u := by
      filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
      simpa
    refine (h.integrable.bdd_mul (by fun_prop) hb).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    dsimp only [f]
    change x ≤ u at hx
    rw [ite_eq_left hx, ← mul_assoc, ← Real.exp_add, sub_re, one_re]
    ring_nf
  have h2 : IntegrableOn (fun x => Real.exp (z.re*x) * f x) (Ioi u) := by
    refine ((integrableOn_exp_mul_Ioi hz u).integrable.mul_const C).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    change u < x at hx
    simp [f, not_le.mpr hx]
  have h := h1.union h2
  rw [Iic_union_Ioi, integrableOn_univ] at h
  obtain ⟨_, hv⟩ := HasLap.of_weighted (z := z) h
  exact ⟨f, _, hv, hf⟩

lemma dq_lap_half (hS : IsSparse S) (hl : ∀ x, u < x → C ≤ (pulseK S 1 1 r u x).re)
    (hz : z.re < 0) :
    ∃ v, HasLap (dq S r u) z v ∧
      v * xi (1/2-z) = deriv xi (1/2-z) * Q r u z := by
  obtain ⟨_, hd⟩ := dq_far r u hS
  obtain ⟨_, _, hf, hl⟩ := kPlus_lower hl hz
  have hr := hf.add (corrPlus_lap r u hS hz.le)
  have hc : HasLap (fun y => ∫ x, thetaB (y-x) * dq S r u x) z
      (deriv xi (1/2-z) * Q r u z) := by
    rw [dq_smooth r u hS]
    exact (thetaLap_deriv z).conv (q_lap ..)
  obtain ⟨_, hv⟩ := (thetaLap z).of_conv thetaB_smooth.continuous thetaB_pos
    (thetaBound z) hr hd.aeStrong (fun x => add_le_add_left (hl x) _) (conv_theta hd).1 hc
  exact ⟨_, hv, (hv.conv (thetaLap z)).unique hc⟩

end ThetaCorr

end OAI.NumberTheory.Langlands.ArithmeticIntersections
