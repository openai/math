module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraKernel
public import OAI.NumberTheory.Langlands.PrimeBasic
import OAI.Analysis.Langlands.FourierBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HasLap.Lap
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
### Cost comparison inequality to pulse criterion

Part of a shortcut proof target for Paper 3 classical RH via Paper 1 KRIN.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Panels

open Analysis.Langlands

open Real Set MeasureTheory Filter Topology
set_option autoImplicit false

/-- Width of either band; less than half the shortest prime period. -/
def u : ℝ := 0.2
/-- Order ratio. -/
def b (X : ℝ) := exp (-X/2)

/-- Overlap √-weighted to one side. Used for |x|<u. -/
def overlap (x : ℝ) : ℝ := exp (min u (u+x)) - exp (max 0 x)

/-- Cost comparison needed for pairs of bands. -/
def Compare (X C : ℝ) : Prop :=
  ∀ s : Finset (Nat.Primes × ℕ+), (∀ m ∈ s, |X-primeTime m| < u) →
    b X * (1 - b X) * ∑ m ∈ s, logPrime m.1 * overlap (X-primeTime m) ≤
      C + exp (X/2) * (u * (exp u - 1))

lemma u_pos : 0 < u := by norm_num [u]

lemma u_short : 2 * u < log 2 := by
  have := Real.add_one_le_exp (-log 2)
  rw [exp_neg, exp_log (by norm_num : (0:ℝ)<2)] at this
  unfold u; linarith

lemma prime_unique {X : ℝ} {m n : Nat.Primes × ℕ+}
    (hm : |X-primeTime m| < u) (hn : |X-primeTime n| < u)
    (he : m.1 = n.1) : m = n := by
  rw [abs_lt, primeTime] at hm hn
  rw [he] at hm
  apply Prod.ext he; apply PNat.coe_injective
  have hp := u_short.trans_le (log_two_le_logPrime n.1)
  rcases lt_trichotomy (m.2 : ℕ) (n.2 : ℕ) with h|h|h
  · have hh : ((m.2 : ℕ) : ℝ) + 1 ≤ ((n.2 : ℕ) : ℝ) := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right hh (logPrime_pos n.1).le]
  · exact h
  · have hh : ((n.2 : ℕ) : ℝ) + 1 ≤ ((m.2 : ℕ) : ℝ) := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right hh (logPrime_pos n.1).le]

lemma corr_eq {x : ℝ} (hx : |x| ≤ u) :
    pulseCorr (1/2) u x = exp (-x/2) * overlap x := by
  have huu := u_pos
  have le : max 0 x ≤ min u (u+x) := by
    rcases abs_le.mp hx with ⟨_, _⟩
    rw [max_le_iff, le_min_iff, le_min_iff]
    constructor <;> constructor <;> linarith
  rw [← pulseCorr_neg, pulseCorr, overlap, ← integral_exp, intervalIntegral.integral_of_le le,
    ← integral_Icc_eq_integral_Ioc, ← integral_const_mul, ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  by_cases hy : y ∈ Icc (max 0 x) (min u (u+x))
  · rw [indicator_of_mem hy]
    rcases max_le_iff.mp hy.1 with ⟨hy₀, _⟩
    rcases le_min_iff.mp hy.2 with ⟨hy₁, _⟩
    have h : y + -x ∈ Icc 0 u := ⟨by linarith, by linarith⟩
    unfold pulse
    rw [indicator_of_mem (show y ∈ Icc 0 u from ⟨hy₀, hy₁⟩), indicator_of_mem h,
      ← exp_add, ← exp_add]
    congr 1; ring
  · rw [indicator_of_notMem hy]
    by_contra hn
    have h := pulse_support (1/2) u (left_ne_zero_of_mul hn)
    have h' := pulse_support (1/2) u (right_ne_zero_of_mul hn)
    exact hy ⟨max_le h.1 (by linarith [h'.1]), le_min h.2 (by linarith [h'.2])⟩

lemma corr_zero {x : ℝ} (hx : ¬|x| < u) : pulseCorr (1/2) u x = 0 := by
  rcases (not_lt.mp hx).lt_or_eq with h | h
  · exact not_not.mp fun hh => h.not_ge (abs_le.mpr (pulseCorr_support (1/2) u hh))
  · rcases (abs_eq u_pos.le).mp h.symm with rfl | rfl
    · rw [corr_eq (abs_of_pos u_pos).le, overlap]; simp [u_pos.le]
    · rw [pulseCorr_neg, corr_eq (abs_of_pos u_pos).le, overlap]; simp [u_pos.le]

private def polePart (X : ℝ) := pole (fun y => pulseCorr (1/2) u (X-y))

private lemma expansion {X : ℝ} (hX : u < X) :
    ∃ s : Finset (Nat.Primes × ℕ+), (∀ m ∈ s, |X-primeTime m| < u) ∧
      (pulseK ∅ 1 1 (1/2) u X).re =
      (polePart X).re - b X * ∑ m ∈ s, logPrime m.1 * overlap (X-primeTime m) := by
  have hf : {m | |X-primeTime m| < u}.Finite :=
    (finite_primeTime_le (X+u)).subset fun m hm => by
      show primeTime m ≤ _
      linarith [(abs_lt.mp (show |X-primeTime m| < u from hm)).1]
  refine ⟨hf.toFinset, by simp, ?_⟩
  have hz (m) : pulseCorr (1/2) u (X+primeTime m) = 0 :=
    corr_zero fun h => by linarith [(abs_lt.mp h).2, primeTime_pos m]
  simp [-one_div, pulseK, timeKernel, hz]
  rw [tsum_eq_sum (s := hf.toFinset)]
  · simp [-one_div, polePart]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' : |X-primeTime m| < u := hf.mem_toFinset.mp hm
    rw [primeWeight, corr_eq hm'.le, b, ← mul_assoc, mul_assoc (logPrime _) (exp _) (exp _),
      ← exp_add, show -primeTime m / 2 + -(X-primeTime m) / 2 = -X/2 by ring]
    ring
  · intro m hm
    simp only [Finite.mem_toFinset, mem_ofPred] at hm
    simp [-one_div, corr_zero hm]

def Comparison : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, 2 ≤ X → Compare X C

private lemma pulse_lap (r : ℝ) :
    HasLap (pulse (1/2) u) r ((∫ x in (0 : ℝ)..u, exp ((r + 1/2)*x)) : ℝ) := by
  let g : ℝ → ℂ := fun x => exp ((r + 1/2)*x)
  have he : (fun x : ℝ => Complex.exp ((r : ℂ)*x) • (pulse (1/2) u x : ℂ)) =
      (Icc 0 u).indicator g := by
    ext1 x
    by_cases hx : x ∈ Icc 0 u
    · simp [hx, g, pulse, add_mul, Complex.exp_add]
    · simp [hx, pulse]
  constructor
  · rw [LaplaceIntegrable, he, integrable_indicator_iff measurableSet_Icc]
    exact (show Continuous g by unfold g; fun_prop).continuousOn.integrableOn_compact isCompact_Icc
  · rw [laplace, he, integral_indicator measurableSet_Icc,
      intervalIntegral.integral_of_le u_pos.le, integral_Icc_eq_integral_Ioc]
    exact integral_complex_ofReal

private lemma moment :
    laplace (fun t => (pulseCorr (1/2) u t : ℂ)) (1/2) = ((u * (exp u - 1) : ℝ) : ℂ) := by
  have plus := pulse_lap (1/2)
  have minus := pulse_lap (-(1/2))
  norm_num at plus minus
  have e : pulseCorr (1/2) u = (fun y => ∫ x, pulse (1/2) u (-(y-x)) * pulse (1/2) u x) := by
    ext y
    rw [← pulseCorr_neg, pulseCorr]
    simp [mul_comm, sub_eq_add_neg]
  rw [e, (plus.conv minus.reflect).eq]
  simp [mul_comm]

lemma pulse_bound_of_comparison (hc : Comparison) :
    ∃ C : ℝ, ∀ x, C ≤ (pulseK ∅ 1 1 (1/2) u x).re := by
  obtain ⟨C, hC, h⟩ := hc
  let μ := u * (exp u - 1)
  have hμ : 0 < μ := mul_pos u_pos (sub_pos.mpr (one_lt_exp_iff.mpr u_pos))
  have pm (X) : (polePart X).re = exp (X/2) * μ + b X * μ := by
    rw [polePart]
    let f (t) := (pulseCorr (1/2) u t : ℂ)
    have he := laplace_comp_neg f (1/2)
    have hf : Continuous f := by unfold f; fun_prop
    rw [pole_conv hf (pulseCorr_hasCompactSupportC ..)]
    rw [← he, (by ext t; simp [f, pulseCorr_neg] : (fun t => f (-t)) = f)]
    have hmom := moment
    change laplace f (1/2) = (μ : ℂ) at hmom
    rw [hmom]
    simp [-Complex.ofReal_exp, b]
  have large (X : ℝ) (hX : 2 ≤ X) : -2*(C + μ) ≤ (pulseK ∅ 1 1 (1/2) u X).re := by
    obtain ⟨s, hs, he⟩ := expansion (show u < X by unfold u; linarith)
    rw [he, pm]
    have bi : b X * exp (X/2) = 1 := by simp [b, ← exp_add, neg_div]
    have bpos : 0 < b X := exp_pos _
    have ble : b X ≤ 1/2 := by
      rw [le_div_iff₀ (by norm_num), ← bi]
      gcongr
      linarith [Real.add_one_le_exp (X/2)]
    have H := h X hX s hs
    change _ ≤ C + exp (X/2) * μ at H
    apply le_of_mul_le_mul_left _ (show 0 < 1-b X by linarith)
    have ht0 : 0 ≤ (1-b X)*(b X*μ) := mul_nonneg (by linarith) (by positivity)
    have ht1 : 0 ≤ (1-2*b X)*(C + μ) := mul_nonneg (by linarith) (by positivity)
    linarith only [H, ht0, ht1, congrArg (· * μ) bi]
  let F (x) := (pulseK ∅ 1 1 (1/2) u x).re
  have hF : Continuous F := Complex.continuous_re.comp (pulseK_continuous ..)
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := 0) (b := 2)).bddBelow_image hF.continuousOn
  refine ⟨min D (-2*(C + μ)), fun x => ?_⟩
  have hx : F |x| = F x := by rcases abs_choice x with he | he <;> simp [F, he, pulseK_neg]
  change _ ≤ F x
  rw [← hx]
  rcases le_total 2 |x| with h | h
  · exact (min_le_right ..).trans (large _ h)
  · exact (min_le_left ..).trans (hD (mem_image_of_mem F ⟨abs_nonneg _, h⟩))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Panels
