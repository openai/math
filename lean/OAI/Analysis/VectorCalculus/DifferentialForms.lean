module

public import OAI.Analysis.VectorCalculus.Matrix

/-! # Lie differentiation and pullback

A one-form is represented by its coefficient vector. In dimension 3, a
two-form is represented by the vector field whose insertion into the
standard volume form gives that form. `pullTwo`/`lieTwo` are named for this
case; more generally they act on vector densities (forms of degree d−1),
**not** degree 2 when d ≠ 3.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public section
noncomputable section
namespace VectorCalculus

variable {d m : ℕ} {𝕜 : Type} [RCLike 𝕜]

def lieBracket (u v : V d → V d 𝕜) (x : V d) : V d 𝕜 :=
  advect u v x - advect v u x

def lieOne (u a : V d → V d 𝕜) (x : V d) : V d 𝕜 :=
  advect u a x + transp (jacobian u x) (a x)

def lieTwo (u b : V d → V d 𝕜) (x : V d) : V d 𝕜 :=
  lieBracket u b x + coordDivergence u x • b x

def pullVec (φ : V d → V d) (u : V d → V d 𝕜) (x : V d) : V d 𝕜 :=
  ofRealMat 𝕜 (jacobian φ x).inverse (u (φ x))

def pullOne (φ : V d → V m) (a : V m → V m 𝕜) (x : V d) : V d 𝕜 :=
  ofRealMat 𝕜 (transp (jacobian φ x)) (a (φ x))

def pullTwo (φ : V d → V d) (b : V d → V d 𝕜) (x : V d) : V d 𝕜 :=
  ofRealMat 𝕜 (adjug (jacobian φ x)) (b (φ x))

end VectorCalculus

end

end

end OAI.Analysis
