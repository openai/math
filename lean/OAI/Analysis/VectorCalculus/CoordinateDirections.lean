module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Ordered Cartesian derivatives

Coordinates use the orthonormal basis of Euclidean space. Spatial
partial derivatives evaluate the Fréchet derivative on a basis vector.
Iteration keeps the order of the directions without assumptions of
smoothness or symmetry.
-/

namespace OAI.Analysis.VectorCalculus

@[expose] public noncomputable section

/-- Euclidean space of a given dimension, real by default. -/
abbrev V (d : ℕ) (𝕜 : Type := ℝ) := EuclideanSpace 𝕜 (Fin d)

variable {d : ℕ} {𝕜 : Type} [RCLike 𝕜]

/-- Standard basis vector. -/
def unitVec (i : Fin d) : V d 𝕜 := EuclideanSpace.single i 1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The partial derivative in coordinate `i`. We apply the Fréchet derivative
of `f` at `x` to the `i`th unit vector. If `f` is not differentiable at `x`,
this is zero, even when the restriction to the coordinate line has a derivative. -/
def partialDeriv (i : Fin d) (f : V d → E) (x : V d) : E :=
  fderiv ℝ f x (unitVec i)

/-- The first index gives the outermost derivative. -/
def iteratedPartialDeriv (is : List (Fin d)) (f : V d → E) : V d → E :=
  is.foldr partialDeriv f

end

end OAI.Analysis.VectorCalculus
