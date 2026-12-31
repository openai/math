module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# Rectangular QR decomposition

A real or complex matrix with linearly independent rows factors as
a nonsingular lower triangular matrix times a matrix with orthonormal rows.
-/

public section

open Matrix InnerProductSpace

namespace OAI.LinearAlgebra.Langlands

variable {m n 𝕜 : Type*} [Fintype m] [Fintype n] [RCLike 𝕜]

theorem exists_RowQR [LinearOrder m] {P : Matrix m n 𝕜} (h : LinearIndependent 𝕜 P.row) :
    ∃ (L : Matrix m m 𝕜) (Q : Matrix m n 𝕜),
      P = L * Q ∧ L.BlockTriangular OrderDual.toDual ∧ IsUnit L ∧ Q * Qᴴ = 1 := by
  let : LocallyFiniteOrderBot m :=
    ⟨fun a ↦ {i | i < a}, fun a ↦ {i | i ≤ a}, by simp, by simp⟩
  let f : m → EuclideanSpace 𝕜 n := WithLp.toLp 2 ∘ P.row
  have hf : LinearIndependent 𝕜 f := by
    let e : (n → 𝕜) ≃ₗ[𝕜] EuclideanSpace 𝕜 n := (WithLp.linearEquiv 2 𝕜 _).symm
    exact h.map' e.toLinearMap e.ker
  let g := gramSchmidtNormed 𝕜 f
  let Q : Matrix m n 𝕜 := of (WithLp.ofLp ∘ g)
  have hQ : Q * Qᴴ = 1 := by
    ext i j
    rw [one_apply]
    simp only [eq_comm (a := i)]
    change Q.row i ⬝ᵥ star (Q.row j) = _
    rw [← EuclideanSpace.inner_toLp_toLp]
    exact orthonormal_iff_ite.mp (gramSchmidtNormed_orthonormal hf) j i
  have hLg (i) : ∃ l : m → 𝕜, ∑ j, l j • g j = f i := by
    rw [← Submodule.mem_span_range_iff_exists_fun]
    unfold g
    rw [span_gramSchmidtNormed_range, span_gramSchmidt]
    exact Submodule.subset_span (Set.mem_range_self _)
  choose l hl using hLg
  have hP : P = of l * Q := by
    ext i j
    have e := congrArg WithLp.ofLp (hl i)
    rw [WithLp.ofLp_sum] at e
    have ee := congrFun e.symm j
    rw [Finset.sum_apply] at ee
    exact ee
  refine ⟨of l, Q, hP, ?_, ?_, hQ⟩
  · rw [show of l = P * Qᴴ from by rw [hP, Matrix.mul_assoc, hQ, mul_one]]
    intro i j hij
    change P.row i ⬝ᵥ star (Q.row j) = 0
    rw [← EuclideanSpace.inner_toLp_toLp]
    change inner 𝕜 (g j) (f i) = 0
    dsimp only [g]
    rw [gramSchmidtNormed, inner_smul_left,
      gramSchmidt_inv_triangular 𝕜 f (show i < j from hij), mul_zero]
  · rw [← linearIndependent_rows_iff_isUnit]
    apply LinearIndependent.of_comp Q.vecMulLinear
    rwa [hP] at h

theorem exists_RowQR_upper [LinearOrder m] {P : Matrix m n 𝕜}
    (h : LinearIndependent 𝕜 P.row) :
    ∃ (U : Matrix m m 𝕜) (Q : Matrix m n 𝕜),
      P = U * Q ∧ U.BlockTriangular id ∧ IsUnit U ∧ Q * Qᴴ = 1 :=
  exists_RowQR (m := mᵒᵈ) h

end OAI.LinearAlgebra.Langlands
