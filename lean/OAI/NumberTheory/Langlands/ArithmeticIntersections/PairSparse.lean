module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraPair
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraKernel
public import OAI.NumberTheory.Langlands.IsSparse.SparseDefs
import OAI.NumberTheory.Langlands.PrimeSummable
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PairUnique
import OAI.NumberTheory.Langlands.ArithmeticIntersections.BetaOsc
import OAI.Analysis.Langlands.AngularSchwartzTransform
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Comparing spectra with sparsely different prime coefficients

Atomic parts are insensitive to changes supported on a sparse set (for bounded
coefficients); more generally, rapidly summable changes in the time weights correspond
to explicit smooth bounded changes in the spectral residual.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Analysis.Langlands

open Complex _root_.MeasureTheory Set
open scoped ComplexConjugate Real ContDiff
open scoped SchwartzMap

def FastWeights (d : Nat.Primes × ℕ+ → ℂ) : Prop :=
  ∀ n : ℕ, Summable fun m => ‖d m‖ * primeTime m ^ n

/-- Residual correction for a change in weighted coefficients. -/
def coeffSeries (d : Nat.Primes × ℕ+ → ℂ) (t : ℝ) : ℝ :=
  ∑' m, 2 * (d m * exp (-I * primeTime m * t)).re

variable {d : Nat.Primes × ℕ+ → ℂ}

lemma FastWeights.summable (h : FastWeights d) : Summable fun m => ‖d m‖ := by simpa using h 0

private lemma term_bound (a : ℂ) (x t : ℝ) :
    ‖2 * (a * exp (-I * x * t)).re‖ ≤ 2 * ‖a‖ := by
  rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  refine mul_le_mul_of_nonneg_left ((abs_re_le_norm _).trans ?_) (by norm_num)
  simp [norm_exp]

lemma coeffSeries_bound (hd : Summable fun m => ‖d m‖) (t : ℝ) :
    |coeffSeries d t| ≤ 2 * ∑' m, ‖d m‖ := by
  rw [← tsum_mul_left]
  have hs := (hd.mul_left 2).of_norm_bounded (fun m => term_bound (d m) (primeTime m) t)
  exact (norm_tsum_le_tsum_norm hs.norm).trans
    (hs.norm.tsum_le_tsum (fun _ => term_bound ..) (hd.mul_left 2))

lemma FastWeights.smooth (h : FastWeights d) : ContDiff ℝ ∞ (coeffSeries d) := by
  let z m := -I * primeTime m
  let X (n : ℕ) m (t : ℝ) := 2 * (d m * z m ^ n * exp (z m * t)).re
  have hb n m t : ‖X n m t‖ ≤ 2 * (‖d m‖ * primeTime m ^ n) := by
    unfold X z
    refine (term_bound ..).trans ?_
    simp [abs_of_pos (primeTime_pos m)]
  have hd n m t : HasDerivAt (X n m) (X (n+1) m t) t := by
    have dd : HasDerivAt (fun t : ℝ => d m * z m ^ n * exp (z m * t))
        (d m * z m ^ (n+1) * exp (z m * t)) t := by
      have de : HasDerivAt (fun t : ℝ => z m * t) (z m) t := by
        simpa using (ofRealCLM.hasDerivAt (x := t)).const_mul (z m)
      rw [show d m * z m ^ (n+1) * exp (z m * t) =
        d m * z m ^ n * (exp (z m * t) * z m) by ring]
      exact de.cexp.const_mul _
    exact (reCLM.hasFDerivAt.comp_hasDerivAt t dd).const_mul 2
  have eq : coeffSeries d = fun t => ∑' m, X 0 m t := by ext; simp [coeffSeries, X, z]
  rw [eq]
  apply contDiff_of_tower (fun n t => ∑' m, X n m t) _ 0
  intro n t
  exact hasDerivAt_tsum ((h _).mul_left 2) (hd n) (hb _)
    (((h n).mul_left 2).of_norm_bounded (fun _ => hb n _ t)) t

private lemma coeffSeries_test (hd : Summable fun m => ‖d m‖) (f : 𝓢(ℝ, ℂ)) :
    ∫ t, angFT f t * coeffSeries d t = 2 * π *
      ∑' m, (d m * f (primeTime m) + conj (d m) * f (- primeTime m)) := by
  let A m (t : ℝ) := angFT f t * ((2 * (d m * exp (-I * primeTime m * t)).re : ℝ) : ℂ)
  have hb m t : ‖A m t‖ ≤ ‖angFT f t‖ * (2 * ‖d m‖) := by
    unfold A; rw [norm_mul, norm_real]
    exact mul_le_mul_of_nonneg_left (term_bound ..) (norm_nonneg _)
  have hi := integrable_angFT_schwartz f
  have hA m : Integrable (A m) :=
    (hi.norm.mul_const _).mono' (by unfold A; fun_prop)
      (Filter.Eventually.of_forall (hb m))
  have hs : Summable fun m => ∫ t, ‖A m t‖ := by
    refine ((hd.mul_left 2).mul_left (∫ t, ‖angFT f t‖)).of_nonneg_of_le
      (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun m => ?_)
    rw [← integral_mul_const]
    exact integral_mono (hA m).norm (hi.norm.mul_const _) (hb m)
  have e t : angFT f t * coeffSeries d t = ∑' m, A m t := by
    rw [coeffSeries, ofReal_tsum, ← tsum_mul_left]
  simp_rw [e]
  rw [← integral_tsum_of_summable_integral_norm hA hs, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  let F (x t : ℝ) := exp (I * ↑(-x) * t) * angFT f t
  have hF x : Integrable (F x) :=
    hi.bdd_mul (c := 1) (by fun_prop)
      (Filter.Eventually.of_forall fun t => by simp [norm_exp])
  have hval x : ∫ t, F x t = 2 * π * f x := by
    simpa [angFT, laplace, F, real_smul] using
      angFT_inversion f.integrable hi (x := x) f.continuous.continuousAt
  have he t : A m t = d m * F (primeTime m) t + conj (d m) * F (- primeTime m) t := by
    unfold A F
    rw [← add_conj]
    simp only [map_mul, ← exp_conj, map_neg, conj_I, conj_ofReal, ofReal_neg,
      neg_neg, mul_neg, neg_mul]
    ring
  simp_rw [he]
  rw [integral_add ((hF _).const_mul _) ((hF _).const_mul _), integral_const_mul,
    integral_const_mul, hval, hval]
  ring

variable {S S' : Set Nat.Primes} {a : ℝ} {b b' : Nat.Primes × ℕ+ → ℂ}
  {M M' : Measure ℝ} {r r' : ℝ → ℝ}

lemma IsSpectralPair.change_fast (h : IsSpectralPair S a b M r)
    (hd : FastWeights (weightedCoeff S' b' - weightedCoeff S b)) :
    IsSpectralPair S' a b' M (r + coeffSeries (weightedCoeff S' b' - weightedCoeff S b)) := by
  let d := weightedCoeff S' b' - weightedCoeff S b
  let B := 2 * ∑' m, ‖d m‖
  have hb t : |coeffSeries d t| ≤ B := coeffSeries_bound hd.summable t
  change IsSpectralPair S' a b' M (r + coeffSeries d)
  refine ⟨?_, h.growth, h.discrete, h.smooth.add hd.smooth, ?_⟩
  · intro f hf hk
    let g := hk.toSchwartzMap hf
    have ir : Integrable (fun t => angFT f t * r t) := by
      simp_rw [mul_comm (angFT _ _), ← real_smul]
      exact h.poly.integrable (angFTCLM g)
    have id : Integrable (fun t => angFT f t * coeffSeries d t) := by
      refine (integrable_angFT_schwartz g).mul_bdd (c := B)
        (continuous_ofReal.comp hd.smooth.continuous).aestronglyMeasurable ?_
      exact Filter.Eventually.of_forall fun t => by simpa using hb t
    simp_rw [Pi.add_apply, ofReal_add, mul_add]
    rw [integral_add ir id, ← sub_sub, h.represents f hf hk]
    have test : ∫ t, angFT f t * coeffSeries d t =
        2 * π * (timeKernel S a b f - timeKernel S' a b' f) := by
      refine (coeffSeries_test hd.summable g).trans (congrArg _ ?_)
      rw [timeKernel_eq, timeKernel_eq, sub_sub_sub_cancel_left,
        ← (summable_primeKernel S' b' hk).tsum_sub (summable_primeKernel S b hk)]
      refine tsum_congr fun m => ?_
      simp only [Pi.sub_apply, map_sub, show ⇑g = f from rfl]
      ring
    rw [test]
    ring
  · obtain ⟨C, hc⟩ := h.log_bound
    have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hB : 0 ≤ B := (abs_nonneg _).trans (hb 0)
    refine ⟨C + B / Real.log 2, fun t => ?_⟩
    rw [Pi.add_apply, add_mul, div_mul_eq_mul_div, mul_div_assoc]
    refine (abs_add_le ..).trans (add_le_add (hc t) ((hb t).trans
      (le_mul_of_one_le_right hB ((one_le_div hp).mpr ?_))))
    exact Real.log_le_log (by norm_num) (le_add_of_nonneg_right (abs_nonneg _))

lemma IsSpectralPair.unique_of_fast (h : IsSpectralPair S a b M r)
    (h' : IsSpectralPair S' a b' M' r')
    (hd : FastWeights (weightedCoeff S' b' - weightedCoeff S b)) :
    M = M' ∧ r + coeffSeries (weightedCoeff S' b' - weightedCoeff S b) = r' :=
  (h.change_fast hd).unique h'

lemma fastWeights_of_sparse {T : Set Nat.Primes} (hT : IsSparse T)
    {C : ℝ} (hb : ∀ m, ‖d m‖ ≤ C * primeWeight m) (hz : ∀ m, m.1 ∉ T → d m = 0) :
    FastWeights d := by
  intro n
  let U := {m : Nat.Primes × ℕ+ | m.1 ∈ T}
  have hs : Summable (U.indicator (fun m => primeWeight m * (1 + primeTime m)^n)) :=
    summable_subtype_iff_indicator.mp (hT.summable_primeWeight_moment n)
  refine (hs.mul_left C).of_nonneg_of_le
    (fun m => mul_nonneg (norm_nonneg _) (pow_nonneg (primeTime_pos m).le _)) (fun m => ?_)
  by_cases hm : m ∈ U
  · rw [indicator_of_mem hm, ← mul_assoc]
    exact mul_le_mul (hb m)
      (pow_le_pow_left₀ (primeTime_pos m).le (le_add_of_nonneg_left zero_le_one) _)
      (pow_nonneg (primeTime_pos m).le _) ((norm_nonneg _).trans (hb m))
  · simp [indicator_of_notMem hm, hz m hm]

lemma fastWeights_of_cosparse (hb : ∀ m, m.1 ∉ S → ‖b m‖ ≤ 1)
    (hb' : ∀ m, m.1 ∉ S' → ‖b' m‖ ≤ 1)
    {T : Set Nat.Primes} (hT : IsSparse T) (hs : S ⊆ T) (hs' : S' ⊆ T)
    (he : ∀ m, m.1 ∉ T → b m = b' m) :
    FastWeights (weightedCoeff S' b' - weightedCoeff S b) := by
  apply fastWeights_of_sparse hT (C := 2)
  · intro m
    rw [Pi.sub_apply, two_mul]
    exact (norm_sub_le ..).trans
      (add_le_add (weightedCoeff_bound _ _ hb' m) (weightedCoeff_bound _ _ hb m))
  · intro m hm
    rw [Pi.sub_apply, weightedCoeff, weightedCoeff,
      indicator_of_mem (mem_compl (mt (@hs' _) hm)),
      indicator_of_mem (mem_compl (mt (@hs _) hm)), he m hm, sub_self]

lemma IsSpectralPair.measure_eq_of_cosparse (h : IsSpectralPair S a b M r)
    (h' : IsSpectralPair S' a b' M' r')
    (hb : ∀ m, m.1 ∉ S → ‖b m‖ ≤ 1) (hb' : ∀ m, m.1 ∉ S' → ‖b' m‖ ≤ 1)
    {T : Set Nat.Primes} (hT : IsSparse T) (hs : S ⊆ T) (hs' : S' ⊆ T)
    (he : ∀ m, m.1 ∉ T → b m = b' m) :
    M = M' :=
  (h.unique_of_fast h' (fastWeights_of_cosparse hb hb' hT hs hs' he)).1

end OAI.NumberTheory.Langlands.ArithmeticIntersections
