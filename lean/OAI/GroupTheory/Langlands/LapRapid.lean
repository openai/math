module

public import OAI.NumberTheory.Langlands.CasimirDual
public import Mathlib.MeasureTheory.Group.Integral
import OAI.LieTheory.Langlands.IBP
import OAI.LieTheory.Langlands.JetDeriv

/-!
# Rapid decay from a sum-of-squares eigenvalue

Repeated integration by parts against a smooth test function.
-/

public section

universe u
namespace OAI.GroupTheory.Langlands

open LieTheory.Langlands NumberTheory.Langlands

open _root_.MeasureTheory
open scoped ContDiff

variable {G : Type*} [Group G] [TopologicalSpace G] [IsMatrixLie G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
  [μ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μ]
  {ι : Type*} [Fintype ι] (b : ι → LieAlg G)

private lemma gain {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {F : G → E} (hF : Smooth F) {a : ℝ} (ha : 0 ≤ a)
    (he : ∀ g, leftLap b F g = (-(a : ℂ)) • F g)
    {f : G → ℂ} (hf : Smooth f) (hc : HasCompactSupport f) :
    a * ‖∫ g, f g • F g ∂μ‖ ≤ ∑ i, ‖∫ g, leftDeriv (b i) (leftDeriv (b i) f) g • F g ∂μ‖ := by
  suffices h : (-(a : ℂ)) • ∫ g, f g • F g ∂μ =
      ∑ i, ∫ g, leftDeriv (b i) (leftDeriv (b i) f) g • F g ∂μ by
    refine le_trans ?_ (norm_sum_le _ _)
    rw [← h, norm_smul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ha]
  have hg (g : G) : (-(a : ℂ)) • (f g • F g) =
      ∑ i, f g • leftDeriv (b i) (leftDeriv (b i) F) g := by
    rw [smul_comm, ← he, leftLap, Finset.smul_sum]
  have hi i : Integrable (fun g ↦ f g • leftDeriv (b i) (leftDeriv (b i) F) g) μ :=
    (hf.continuous.smul
      ((hF.smooth_leftDeriv _).smooth_leftDeriv _).continuous).integrable_of_hasCompactSupport
        hc.smul_right
  rw [← integral_smul]
  simp_rw [hg]
  rw [integral_finsetSum _ (fun i _ ↦ hi i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa [leftItr] using integral_smul_leftItr (μ := μ) [b i, b i] (hf.isC _) hc (hF.isC _)

theorem rapid_of_leftLap {s : Set G} (hs : IsCompact s) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
        {F : G → E}, Smooth F → ∀ {B : ℝ}, (∀ g, ‖F g‖ ≤ B) →
        ∀ {a : ℝ}, 0 ≤ a → (∀ g, leftLap b F g = (-(a : ℂ)) • F g) →
        ∀ {f : G → ℂ}, Smooth f → tsupport f ⊆ s →
          (1 + a)^n * ‖∫ g, f g • F g ∂μ‖ ≤ C * smoothNorm (2*n) f * B := by
  induction n with
  | zero =>
    refine ⟨μ.real s, measureReal_nonneg, ?_⟩
    intro E _ _ _ F _ B hB a _ _ f hf ht
    have hc := hs.of_isClosed_subset (isClosed_tsupport f) ht
    rw [pow_zero, one_mul, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := s)
      (fun g hg ↦ by rw [image_eq_zero_of_notMem_tsupport (mt (@ht g) hg), zero_smul]),
      mul_assoc, mul_comm (μ.real s)]
    refine norm_setIntegral_le_of_norm_le_const hs.measure_lt_top fun g _ ↦ ?_
    rw [norm_smul]
    exact mul_le_mul (norm_le_smoothNorm (hf.isC _) hc _) (hB _) (norm_nonneg _)
      (smoothNorm_nonneg ..)
  | succ n ih =>
    obtain ⟨C, hC, bound⟩ := ih
    obtain ⟨D, hD, d⟩ := smoothNorm_leftDeriv_le G ℂ (2*n)
    obtain ⟨D', hD', d'⟩ := smoothNorm_leftDeriv_le G ℂ (2*n + 1)
    refine ⟨C + ∑ i, C * ‖b i‖^2 * D * D', by positivity, ?_⟩
    intro E _ _ _ F hF B hB a ha he f hf ht
    have hb : 0 ≤ B := (norm_nonneg _).trans (hB 1)
    have hc : HasCompactSupport f := hs.of_isClosed_subset (isClosed_tsupport f) ht
    rw [pow_succ, mul_assoc, add_mul, one_mul, mul_add, add_mul C, add_mul,
      show 2*(n+1) = 2*n + 1 + 1 by omega]
    refine add_le_add ((bound hF hB ha he hf ht).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (smoothNorm_mono (hf.isC _) hc (by omega)) hC) hb)) ?_
    refine (mul_le_mul_of_nonneg_left (gain μ b hF ha he hf hc) (by positivity)).trans ?_
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hg := hf.smooth_leftDeriv (b i)
    refine (bound hF hB ha he (hg.smooth_leftDeriv _)
      ((tsupport_leftDeriv_subset ..).trans ((tsupport_leftDeriv_subset ..).trans ht))).trans ?_
    apply mul_le_mul_of_nonneg_right _ hb
    calc
      _ ≤ C * (‖b i‖ * (D * (‖b i‖ * (D' * smoothNorm (2*n + 1 + 1) f)))) := by
        apply mul_le_mul_of_nonneg_left _ hC
        refine (d _ (by simpa using hg.isC (2*n + 1)) (hc.leftDeriv _) _).trans ?_
        gcongr
        exact d' _ (by simpa using hf.isC (2*n + 1 + 1)) hc _
      _ = _ := by ring

end OAI.GroupTheory.Langlands
