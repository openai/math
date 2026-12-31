module

public import OAI.NumberTheory.Langlands.UDual.FourierPoly
import OAI.NumberTheory.Langlands.Matrix.Frobenius

/-!
# Norms of single-mode polynomials
-/

public section

open MeasureTheory
open scoped Matrix OAI.Analysis.Langlands.Frobenius ComplexConjugate

namespace OAI.NumberTheory.Langlands

lemma trace_conjTranspose_mul_self {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    (Aᴴ * A).trace = ((‖A‖ ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.trace_mul_comm, Matrix.frobenius_norm_sq]
  simp only [Complex.ofReal_sum, Complex.ofReal_pow, ← Complex.mul_conj']
  rfl

namespace UDual

open MeasureTheory.Langlands

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (X : UDual G)

lemma integral_norm_sq_poly (A : X.Mat) :
    (∫ g, ‖X.poly A g‖ ^ 2 ∂haarProb G) = X.dim * ‖A‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_natCast, ← trace_conjTranspose_mul_self]
  conv_rhs => arg 2; arg 1; arg 2; rw [← X.fourier_poly A]
  rw [← integral_complex_ofReal, ← X.integral_conj_poly_mul _
    (integrable_haarProb_continuous (X.poly A).continuous)]
  apply integral_congr_ae
  filter_upwards with g
  rw [mul_comm, Complex.mul_conj, Complex.sq_norm]

end UDual
end OAI.NumberTheory.Langlands
