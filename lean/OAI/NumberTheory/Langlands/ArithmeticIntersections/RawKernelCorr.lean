module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RawKernel
public import OAI.Analysis.Langlands.CorrConv

/-!
# Raw kernel as a cross form
-/

@[expose] public section
noncomputable section

open MeasureTheory Function Filter
open scoped ComplexConjugate

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Analysis.Langlands

open Multiplicative TimeGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  {f g : TimeGroup G → ℝ}

lemma poleMoment_mulCorr (hf : IsSignal f) (hg : IsSignal g) (a : ℝ) :
    poleMoment (mulCorr (kappa G) f g) a = poleMoment f (-a) * poleMoment g a := by
  let u := fun z => f z * Real.exp (-a * z.1.toAdd)
  let v := fun z => g z * Real.exp (a * z.1.toAdd)
  have hu : IsSignal u := hf.mul_continuous (by fun_prop)
  have hv : IsSignal v := hg.mul_continuous (by fun_prop)
  refine Eq.trans ?_ (integral_mulCorr_self (μ := kappa G) hu hv)
  unfold poleMoment
  apply integral_congr_ae
  filter_upwards with z
  rw [mulCorr_real, mulCorr_real, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with y
  rw [mul_mul_mul_comm (f y), ← Real.exp_add]
  simp [mul_add]

private lemma pole_mulCorr (hf : IsSignal f) (hg : IsSignal g) :
    (∫ z, ((Real.exp (z.1.toAdd / 2) + Real.exp (-z.1.toAdd / 2) : ℝ) : ℂ) *
      ((mulCorr (kappa G) f g z : ℝ) : ℂ) ∂kappa G) =
      ↑(poleMoment f (-1/2) * poleMoment g (1/2) + poleMoment g (-1/2) * poleMoment f (1/2)) := by
  let C := mulCorr (kappa G) f g
  have hC : IsSignal C := hf.mulCorr hg
  have hc : (∫ z, (Real.exp (z.1.toAdd / 2) + Real.exp (-z.1.toAdd / 2)) * C z ∂kappa G) =
      poleMoment C (1/2) + poleMoment C (-1/2) := by
    simp only [add_mul]
    rw [integral_add]
    · simp only [poleMoment, neg_div, neg_mul, one_div_mul_eq_div, mul_comm (C _)]
    all_goals exact (hC.continuous_mul (by fun_prop)).integrable
  simp_rw [← Complex.ofReal_mul, integral_complex_ofReal]
  rw [hc, poleMoment_mulCorr hf hg, poleMoment_mulCorr hf hg, neg_div, neg_neg]
  rw [mul_comm (poleMoment g _)]

variable (S : Set Nat.Primes) (h : Nat.Primes → Measure G)

omit [SecondCountableTopology G] in
lemma rawKernelTerm_mulCorr (f g : TimeGroup G → ℝ) (q) :
    rawKernelTerm S h (fun z => ((mulCorr (kappa G) f g z : ℝ) : ℂ)) q =
      ↑(primeTerm S h f g q + primeTerm S h g f q) := by
  simp only [rawKernelTerm, mulCorr_inv, integral_complex_ofReal, primeTerm, primeCorr, ← mul_add]
  simp

variable [∀ p, IsFiniteMeasure (h p)]

lemma rawKernel_mulCorr (hf : IsSignal f) (hg : IsSignal g) :
    rawKernel S h (fun z => ((mulCorr (kappa G) f g z : ℝ) : ℂ)) = rawCross S h f g := by
  rw [rawKernel, pole_mulCorr hf hg, rawCross, rawForward_eq _ _ hf hg, rawForward_eq _ _ hg hf]
  simp_rw [rawKernelTerm_mulCorr]
  rw [← Complex.ofReal_tsum, (summable_primeTerm _ _ hf hg).tsum_add
    (summable_primeTerm _ _ hg hf), ← Complex.ofReal_sub, sub_add_sub_comm]

end OAI.NumberTheory.Langlands.ArithmeticIntersections
