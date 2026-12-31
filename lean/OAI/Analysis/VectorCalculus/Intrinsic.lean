module

public import OAI.Analysis.VectorCalculus.Identities
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Coordinate and intrinsic differential operators on Euclidean space

These identities let a calculation in the standard Cartesian coordinates
be used in an equation written with Mathlib's gradient, Laplacian and
trace. Identifying the Laplacians needs a second derivative at the point.
-/

namespace OAI.Analysis.VectorCalculus

public section

open InnerProductSpace
open scoped Laplacian

variable {d : ℕ}

/-- The real coordinate gradient represents the Fréchet derivative. -/
theorem grad_eq_gradient (f : V d → ℝ) (x : V d) :
    grad f x = gradient f x := by
  apply (toDual ℝ (V d)).injective
  rw [toDual_gradient]
  exact innerSL_grad f x

/-- Divergence is the trace of the derivative in any orthonormal basis. -/
theorem coordDivergence_eq_trace (u : V d → V d) (x : V d) :
    coordDivergence u x = LinearMap.trace ℝ (V d) (fderiv ℝ u x).toLinearMap := by
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin d) ℝ)]
  simp [coordDivergence, partialDeriv, EuclideanSpace.basisFun_apply, unitVec,
    EuclideanSpace.inner_single_left]

/-- For a twice continuously differentiable germ, summing pure second
partials gives the intrinsic Laplacian with the positive second-derivative convention. -/
theorem coordLaplacian_eq_laplacian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V d → E} {x : V d} (hf : ContDiffAt ℝ 2 f x) :
    coordLaplacian f x = Δ f x := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin d) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hv : (fun _ : Fin 2 => unitVec (𝕜 := ℝ) i) =
      ![(EuclideanSpace.basisFun (Fin d) ℝ) i, (EuclideanSpace.basisFun (Fin d) ℝ) i] := by
    funext j
    fin_cases j <;> simp [unitVec]
  rw [← hv]
  change iteratedPartialDeriv [i, i] f x = _
  simpa using iteratedPartialDeriv_ofFn (fun _ : Fin 2 => i) hf

end

end OAI.Analysis.VectorCalculus
