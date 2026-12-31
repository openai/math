module

public import OAI.Analysis.VectorCalculus.CoordinateDirections
public import OAI.Combinatorics.Fin.SmallCardinal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.FDeriv.Defs

/-! # Conventions for vectors and differential operators

We use `V d` for real Euclidean space, `V d 𝕜` for vectors with real or
complex entries. Spatial fields have domain `V d`, including when the
target carries complex scalars. `dot` is *bilinear*, not sesquilinear;
our differential operators extend complex linearly.
-/

namespace OAI.Analysis

@[expose] public noncomputable section

namespace VectorCalculus

abbrev R2 := V 2
abbrev R3 := V 3
abbrev C2 := V 2 ℂ
abbrev C3 := V 3 ℂ

variable {d : ℕ} {𝕜 : Type} [RCLike 𝕜]

/-- Bilinear Euclidean pairing, **without** conjugation. -/
def dot (v w : V d 𝕜) : 𝕜 := ∑ i, v i * w i

def cross (v w : V 3 𝕜) : V 3 𝕜 :=
  !₂[v 1 * w 2 - v 2 * w 1, v 2 * w 0 - v 0 * w 2, v 0 * w 1 - v 1 * w 0]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

@[simp] theorem iteratedPartialDeriv_nil (f : V d → E) : iteratedPartialDeriv [] f = f := rfl

theorem iteratedPartialDeriv_cons (i : Fin d) (is : List (Fin d)) (f : V d → E) :
    iteratedPartialDeriv (i :: is) f = partialDeriv i (iteratedPartialDeriv is f) := rfl

/-- Laplacian (+ second derivatives). -/
def coordLaplacian (f : V d → E) (x : V d) : E :=
  ∑ i, partialDeriv i (partialDeriv i f) x

def grad (f : V d → 𝕜) (x : V d) : V d 𝕜 :=
  WithLp.toLp 2 fun i => partialDeriv i f x

def coordDivergence (u : V d → V d 𝕜) (x : V d) : 𝕜 :=
  ∑ i, partialDeriv i u x i

def curl (u : R3 → V 3 𝕜) (x : R3) : V 3 𝕜 :=
  !₂[partialDeriv 1 u x 2 - partialDeriv 2 u x 1, partialDeriv 2 u x 0 -
    partialDeriv 0 u x 2, partialDeriv 0 u x 1 - partialDeriv 1 u x 0]

/-- Directional derivative along a field (advection, $u\cdot\nabla f$). -/
def advect [NormedSpace 𝕜 E] (u : V d → V d 𝕜) (f : V d → E) (x : V d) : E :=
  ∑ i, u x i • partialDeriv i f x

end VectorCalculus

end

end OAI.Analysis
