module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Data.Matrix.Mul

/-!
# Vector tools for local words

Dot products and adjoints on coordinate spaces, and basic non-archimedean norm bounds.
These also apply to coordinate models of rows and columns.
-/

@[expose] public section

noncomputable section

namespace OAI.LinearAlgebra.Langlands

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

section Adj
variable {R : Type*} [CommRing R]

theorem sum_basisFun (x : ι → R) : ∑ i, x i • Pi.basisFun R ι i = x :=
  (Pi.basisFun R ι).sum_repr x

theorem basisFun_dot (i : ι) (x : ι → R) : Pi.basisFun R ι i ⬝ᵥ x = x i := by
  classical
  rw [Pi.basisFun_apply, single_dotProduct, one_mul]

theorem ext_dot {x y : ι → R} (h : ∀ z, z ⬝ᵥ x = z ⬝ᵥ y) : x = y := by
  funext i
  rw [← basisFun_dot i x, h, basisFun_dot]

/-- Dot-product adjoint (transpose) of a linear map. -/
def dotAdj (f : (ι → R) →ₗ[R] (κ → R)) : (κ → R) →ₗ[R] (ι → R) where
  toFun y i := f (Pi.basisFun R ι i) ⬝ᵥ y
  map_add' _ _ := funext fun _ ↦ dotProduct_add ..
  map_smul' _ _ := funext fun _ ↦ dotProduct_smul ..

theorem dotAdj_apply (f : (ι → R) →ₗ[R] (κ → R)) (y : κ → R) (i : ι) :
    dotAdj f y i = f (Pi.basisFun R ι i) ⬝ᵥ y := rfl

theorem dot_dotAdj (f : (ι → R) →ₗ[R] (κ → R)) (x : ι → R) (y : κ → R) :
    x ⬝ᵥ dotAdj f y = f x ⬝ᵥ y := by
  conv_rhs => rw [← sum_basisFun x, map_sum, sum_dotProduct]
  rw [dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dotAdj_apply, map_smul]
  rw [smul_dotProduct, smul_eq_mul]

theorem dotAdj_dot (f : (ι → R) →ₗ[R] (κ → R)) (y : κ → R) (x : ι → R) :
    dotAdj f y ⬝ᵥ x = y ⬝ᵥ f x := by
  rw [dotProduct_comm, dot_dotAdj, dotProduct_comm]

theorem dotAdj_dotAdj (f : (ι → R) →ₗ[R] (κ → R)) : dotAdj (dotAdj f) = f := by
  apply LinearMap.ext
  intro x
  exact ext_dot fun y ↦ by rw [dot_dotAdj, dotAdj_dot]

theorem dotAdj_comp {ν : Type*} [Fintype ν]
    (g : (κ → R) →ₗ[R] (ν → R)) (f : (ι → R) →ₗ[R] (κ → R)) :
    dotAdj (g.comp f) = (dotAdj f).comp (dotAdj g) := by
  apply LinearMap.ext
  intro x
  exact ext_dot fun y ↦ by simp only [dot_dotAdj, LinearMap.comp_apply]

/-- Dot-product adjoint of an equivalence. -/
def dotAdjEquiv (e : (ι → R) ≃ₗ[R] (κ → R)) : (κ → R) ≃ₗ[R] (ι → R) where
  __ := dotAdj e.toLinearMap
  toFun := dotAdj e.toLinearMap
  invFun := dotAdj e.symm.toLinearMap
  left_inv x := ext_dot fun y ↦ by
    simp only [dot_dotAdj, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  right_inv x := ext_dot fun y ↦ by
    simp only [dot_dotAdj, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

theorem dotAdjEquiv_apply (e : (ι → R) ≃ₗ[R] (κ → R)) (x) :
    dotAdjEquiv e x = dotAdj e.toLinearMap x := rfl

theorem dotAdjEquiv_symm_apply (e : (ι → R) ≃ₗ[R] (κ → R)) (x) :
    (dotAdjEquiv e).symm x = dotAdj e.symm.toLinearMap x := rfl

theorem dot_dotAdjEquiv (e : (ι → R) ≃ₗ[R] (κ → R)) (x y) :
    x ⬝ᵥ dotAdjEquiv e y = e x ⬝ᵥ y := dot_dotAdj ..

end Adj

variable {K : Type*} [NormedField K]

theorem norm_basisFun (i : ι) : ‖Pi.basisFun K ι i‖ = 1 := by
  classical
  simp only [Pi.basisFun_apply, Pi.norm_single, norm_one]

variable [IsUltrametricDist K]

theorem norm_dotProduct_le (x y : ι → K) : ‖x ⬝ᵥ y‖ ≤ ‖x‖ * ‖y‖ := by
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ?_ ?_
  · positivity
  · intro i _
    rw [norm_mul]
    exact mul_le_mul (norm_le_pi_norm ..) (norm_le_pi_norm ..) (norm_nonneg _) (norm_nonneg _)

theorem norm_dotAdj_le_mul (f : (ι → K) →ₗ[K] (κ → K)) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ i, ‖f (Pi.basisFun K ι i)‖ ≤ C) (y : κ → K) :
    ‖dotAdj f y‖ ≤ C * ‖y‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  rw [dotAdj_apply]
  exact (norm_dotProduct_le ..).trans (mul_le_mul_of_nonneg_right (h i) (norm_nonneg _))

theorem norm_map_le_mul_of_basisFun (f : (ι → K) →ₗ[K] (κ → K)) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ i, ‖f (Pi.basisFun K ι i)‖ ≤ C) (x : ι → K) : ‖f x‖ ≤ C * ‖x‖ := by
  rw [← dotAdj_dotAdj f]
  refine norm_dotAdj_le_mul _ hC (fun j ↦ ?_) x
  simpa only [norm_basisFun, mul_one] using norm_dotAdj_le_mul f hC h (Pi.basisFun K κ j)

theorem norm_dotAdj_le (f : (ι → K) →ₗ[K] (κ → K)) (h : ∀ x, ‖f x‖ ≤ ‖x‖) (y : κ → K) :
    ‖dotAdj f y‖ ≤ ‖y‖ := by
  simpa only [one_mul] using norm_dotAdj_le_mul f zero_le_one
    (fun i ↦ (h _).trans_eq (norm_basisFun i)) y

theorem norm_map_le_of_basisFun (f : (ι → K) →ₗ[K] (κ → K))
    (h : ∀ i, ‖f (Pi.basisFun K ι i)‖ ≤ 1) (x : ι → K) : ‖f x‖ ≤ ‖x‖ := by
  simpa only [one_mul] using norm_map_le_mul_of_basisFun f zero_le_one h x

end OAI.LinearAlgebra.Langlands
