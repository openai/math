module

public import OAI.GroupTheory.Langlands.FourierTrig
public import OAI.NumberTheory.Langlands.FourierNorm
import OAI.NumberTheory.Langlands.UDual.Schur

/-!
# Compact correlations and centralization
-/

public section

open MeasureTheory
open scoped ComplexConjugate Matrix OAI.Analysis.Langlands.Frobenius

namespace OAI.NumberTheory.Langlands

open GroupTheory.Langlands MeasureTheory.Langlands

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

namespace UDual

variable (X : UDual G)


/-- Centralization projects the Fourier matrix onto the scalars. -/
lemma integral_poly_conj (A : X.Mat) (k : G) :
    ∫ h, X.poly A (h * k * h⁻¹) ∂haarProb G = A.trace * X.char k := by
  have hd : (X.dim : ℂ) ≠ 0 := by exact_mod_cast X.dim_pos.ne'
  rw [poly_eq_sum]
  simp only [ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
  rw [integral_finsetSum, Matrix.trace, Finset.sum_mul]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum]
    · simp only [integral_const_mul, show ∀ j x, X.coeff j i x = X.ρ x j i from fun _ _ => rfl, X.integral_ρ_conj,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.diag_apply]
      field_simp
    · exact fun _ _ => integrable_haarProb_continuous (by fun_prop)
  · exact fun _ _ => integrable_haarProb_continuous (by fun_prop)


end UDual

variable [T2Space G]

/-- Reconstruction of cross correlation from modes in the left function. -/
lemma correlation_right {f : C(G, ℂ)} {s : Finset (UDual G)}
    (h : ∀ X : UDual G, X ∉ s → X.fourier f = 0)
    (g : C(G, ℂ)) (k : G) :
    ∫ x, conj (f x) * g (x*k) ∂haarProb G =
      ∑ X ∈ s, X.poly (X.fourier g * (X.fourier f)ᴴ) k := by
  conv_lhs => rw [← sum_proj_eq_of_fourier h]
  simp only [ContinuousMap.sum_apply, map_sum, Finset.sum_mul]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun X _ => ?_
    unfold UDual.proj
    rw [X.integral_conj_poly_mul _ (integrable_haarProb_continuous (by fun_prop)),
      X.fourier_mul_right (integrable_haarProb_continuous g.continuous),
      X.poly_apply, ← mul_assoc, Matrix.trace_mul_cycle]
  · exact fun _ _ => integrable_haarProb_continuous (by fun_prop)


/-- Centralized autocorrelation. -/
lemma autocorrelation_right {f : C(G, ℂ)} {s : Finset (UDual G)}
    (h : ∀ X : UDual G, X ∉ s → X.fourier f = 0) (k : G) :
    ∫ u, ∫ x, conj (f x) * f (x * (u*k*u⁻¹)) ∂haarProb G ∂haarProb G =
      ∑ X ∈ s, ((‖X.fourier f‖ ^ 2 : ℝ) : ℂ) * X.char k := by
  simp_rw [correlation_right h f]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun X _ => ?_
    rw [X.integral_poly_conj, Matrix.trace_mul_comm, trace_conjTranspose_mul_self]
  · exact fun _ _ => integrable_haarProb_continuous (by fun_prop)

lemma parseval_finite {f : C(G, ℂ)} {s : Finset (UDual G)}
    (h : ∀ X : UDual G, X ∉ s → X.fourier f = 0) :
    ∫ x, ‖f x‖ ^ 2 ∂haarProb G =
      ∑ X ∈ s, ‖X.fourier f‖ ^ 2 * (X.dim : ℝ) := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  have hc (X : UDual G) : X.char 1 = X.dim := X.urep.char_one
  simpa [Complex.conj_mul', hc] using autocorrelation_right h 1

end OAI.NumberTheory.Langlands

