module

public import OAI.MeasureTheory.Langlands.HaarProb
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Integral.Prod

/-!
A step of P2 fc:lev:unique on balanced cocycles. Instead of Peter–Weyl, test
the operator of convolution directly. The hypothesis means the composition
with its adjoint kills centered functions.
-/

namespace OAI.MeasureTheory.Langlands
open _root_.MeasureTheory

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ]
  (h : (μ.prod μ).map (fun p ↦ p.1 * p.2⁻¹) = haarProb G)

include h

private lemma centered (f : G → ℝ) (hf : Continuous f)
    (hf0 : ∫ x, f x ∂haarProb G = 0) : ∫ x, f x ∂μ = 0 := by
  let F (t : G) := ∫ x, f (x * t) ∂μ
  have hF : Continuous F := by
    unfold F
    rw [← Measure.restrict_univ (μ := μ)]
    exact continuous_parametric_integral_of_continuous (by fun_prop) isCompact_univ
  have hzero (t : G) : ∫ x, F (x⁻¹ * t) ∂μ = 0 := by
    rw [← hf0, ← integral_mul_right_eq_self f t, ← h, integral_map,
      integral_prod_symm]
    · simp only [mul_assoc, F]
    · exact Continuous.integrable_of_hasCompactSupport (by fun_prop)
        (HasCompactSupport.of_compactSpace _)
    · fun_prop
    · fun_prop
  suffices ∫ t, F t * F t ∂haarProb G = 0 by
    by_contra! hne
    have h1 : F 1 ≠ 0 := by simpa [F] using hne
    exact this.not_gt ((hF.mul hF).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (HasCompactSupport.of_compactSpace _) (fun _ ↦ mul_self_nonneg _) (mul_ne_zero h1 h1))

  calc
    _ = ∫ t, ∫ x, f (x * t) * F t ∂μ ∂haarProb G := by simp only [integral_mul_const, F]
    _ = ∫ x, ∫ t, f (x * t) * F t ∂haarProb G ∂μ := integral_integral_swap
      (Continuous.integrable_of_hasCompactSupport (by fun_prop)
        (HasCompactSupport.of_compactSpace _))
    _ = ∫ x, ∫ t, f t * F (x⁻¹ * t) ∂haarProb G ∂μ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [← integral_mul_left_eq_self _ x⁻¹]
      simp only [mul_inv_cancel_left]
    _ = ∫ t, ∫ x, f t * F (x⁻¹ * t) ∂μ ∂haarProb G := integral_integral_swap
      (Continuous.integrable_of_hasCompactSupport (by fun_prop)
        (HasCompactSupport.of_compactSpace _))
    _ = 0 := by simp only [integral_const_mul, hzero, mul_zero, integral_zero]

/-- If the quotient of two independent copies has Haar law, then so does each copy. -/
public theorem haar_of_haar_mul_inv : μ = haarProb G := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let c := ∫ t, f t ∂haarProb G
  have aux (ν : Measure G) [IsProbabilityMeasure ν] :
      (∫ t, (f t - c) ∂ν) = 0 ↔ ∫ t, f t ∂ν = c := by
    rw [integral_sub (f.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (integrable_const c)]
    simp [sub_eq_zero]
  exact (aux μ).mp (centered μ h _ (f.continuous.sub continuous_const) ((aux _).mpr rfl))

end OAI.MeasureTheory.Langlands
