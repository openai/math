module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsHomDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CoreAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.Split
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Pack.APIMatrix

/-!
# Exterior algebra for principal symbols and paths

`Icon.w₀, w₁, w₂` are ordinary wedges by a real covector on
coefficient-valued forms; `Icon.i₁, i₂, i₃` are contraction by a vector,
insertion into the **first** slot.

Contract `IconAPI` with three parts:

* `Icon.real E`: finite identities including naturality under
  pullback and the rank-one perturbation formula;
* `Icon.mat I`: identities for the complexified matrices;
* `Icon.pack d`: comparison identifying `wedge` and `icon` matrices
  in packed bases.

These operations occur in the gauges and their symbols (ADS `xlocal`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section
noncomputable section

open CEFE Action
open scoped Matrix ComplexConjugate

namespace Icon

variable {E : Type} [AddCommGroup E] [Module ℝ E]

def w₀ (ξ : V 4) (x : E) : Frm E := fun i => ξ i • x

def w₁ (ξ : V 4) (x : Frm E) : Two E := w11 (· • ·) ξ x

def w₂ (ξ : V 4) (x : Two E) : Tri E := w12 (· • ·) ξ x

def i₁ (v : V 4) (x : Frm E) : E := ∑ i, v i • x i

def i₂ (v : V 4) (x : Two E) : Frm E := fun j => ∑ i, v i • x.get i j

def i₃ (v : V 4) (x : Tri E) : Two E :=
  let z := w₁ v x
  (-z.2, -z.1)

/-- Complexify a real vector. -/
def cx (v : V 4) : Fin 4 → ℂ := fun i => v i

/-! ## Contract: real identities -/

structure RealFacts (E : Type) [AddCommGroup E] [Module ℝ E] : Prop where
  w₀_bil : IsBilinearMap ℝ (w₀ (E := E))
  w₁_bil : IsBilinearMap ℝ (w₁ (E := E))
  w₂_bil : IsBilinearMap ℝ (w₂ (E := E))
  i₁_bil : IsBilinearMap ℝ (i₁ (E := E))
  i₂_bil : IsBilinearMap ℝ (i₂ (E := E))
  i₃_bil : IsBilinearMap ℝ (i₃ (E := E))

  ww₀ (ξ) (x : E) : w₁ ξ (w₀ ξ x) = 0
  ww₁ (ξ) (x : Frm E) : w₂ ξ (w₁ ξ x) = 0
  cartan₀ (ξ v) (x : E) : i₁ v (w₀ ξ x) = (ξ ⬝ᵥ v) • x
  cartan₁ (ξ v) (x : Frm E) :
    i₂ v (w₁ ξ x) + w₀ ξ (i₁ v x) = (ξ ⬝ᵥ v) • x
  cartan₂ (ξ v) (x : Two E) :
    i₃ v (w₂ ξ x) + w₁ ξ (i₂ v x) = (ξ ⬝ᵥ v) • x

  test₀ (x : E) : (∀ ξ, w₀ ξ x = 0) → x = 0
  test₁ (x : Frm E) : (∀ ξ, w₁ ξ x = 0) → x = 0
  test₂ (x : Two E) : (∀ ξ, w₂ ξ x = 0) → x = 0

  w₀_pull (P : Mat 4 4) (ξ) (x : E) :
    w₀ (Pᵀ *ᵥ ξ) x = pull₁ P (w₀ ξ x)
  w₁_pull (P : Mat 4 4) (ξ) (x : Frm E) :
    w₁ (Pᵀ *ᵥ ξ) (pull₁ P x) = pull₂ P (w₁ ξ x)
  w₂_pull (P : Mat 4 4) (ξ) (x : Two E) :
    w₂ (Pᵀ *ᵥ ξ) (pull₂ P x) = pull₃ P (w₂ ξ x)
  i₁_pull (P : Mat 4 4) (v) (x : Frm E) :
    i₁ v (pull₁ P x) = i₁ (P *ᵥ v) x
  i₂_pull (P : Mat 4 4) (v) (x : Two E) :
    i₂ v (pull₂ P x) = pull₁ P (i₂ (P *ᵥ v) x)
  i₃_pull (P : Mat 4 4) (v) (x : Tri E) :
    i₃ v (pull₃ P x) = pull₂ P (i₃ (P *ᵥ v) x)

  rank₁ (P : Mat 4 4) (v ξ : V 4) (x : Frm E) :
    pull₁ (P + Matrix.vecMulVec v ξ) x =
      pull₁ P x + w₀ ξ (i₁ v x)
  rank₂ (P : Mat 4 4) (v ξ : V 4) (x : Two E) :
    pull₂ (P + Matrix.vecMulVec v ξ) x =
      pull₂ P x + w₁ ξ (pull₁ P (i₂ v x))
  rank₃ (P : Mat 4 4) (v ξ : V 4) (x : Tri E) :
    pull₃ (P + Matrix.vecMulVec v ξ) x =
      pull₃ P x + w₂ ξ (pull₂ P (i₃ v x))

/-! ## Contract: matrix identities -/

structure MatFacts (I : Type) [Fintype I] : Prop where
  wedge₀_lin : IsLinearMap ℂ (wedge₀ (I := I))
  wedge₁_lin : IsLinearMap ℂ (wedge₁ (I := I))
  wedge₂_lin : IsLinearMap ℂ (wedge₂ (I := I))
  icon₁_lin : IsLinearMap ℂ (icon₁ (I := I))
  icon₂_lin : IsLinearMap ℂ (icon₂ (I := I))
  icon₃_lin : IsLinearMap ℂ (icon₃ (I := I))

  wedge₀_conj (v) : (wedge₀ (I := I) v).map conj = wedge₀ (star v)
  wedge₁_conj (v) : (wedge₁ (I := I) v).map conj = wedge₁ (star v)
  wedge₂_conj (v) : (wedge₂ (I := I) v).map conj = wedge₂ (star v)
  icon₁_conj (v) : (icon₁ (I := I) v).map conj = icon₁ (star v)
  icon₂_conj (v) : (icon₂ (I := I) v).map conj = icon₂ (star v)
  icon₃_conj (v) : (icon₃ (I := I) v).map conj = icon₃ (star v)

  wedge₀_sq (v) : wedge₁ (I := I) v * wedge₀ (I := I) v = 0
  wedge₁_sq (v) : wedge₂ (I := I) v * wedge₁ (I := I) v = 0
  icon₂_sq (v) : icon₁ (I := I) v * icon₂ (I := I) v = 0
  icon₃_sq (v) : icon₂ (I := I) v * icon₃ (I := I) v = 0

  cartan₀ [DecidableEq I] (ξ v) :
    icon₁ (I := I) v * wedge₀ (I := I) ξ = (ξ ⬝ᵥ v) • 1
  cartan₁ [DecidableEq I] (ξ v) :
    icon₂ (I := I) v * wedge₁ (I := I) ξ + wedge₀ (I := I) ξ * icon₁ (I := I) v = (ξ ⬝ᵥ v) • 1
  cartan₂ [DecidableEq I] (ξ v) :
    icon₃ (I := I) v * wedge₂ (I := I) ξ + wedge₁ (I := I) ξ * icon₂ (I := I) v = (ξ ⬝ᵥ v) • 1

/-! ## Contract: packing -/

open scoped FastInstances FastInstances.Normed

structure PackFacts {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
    (d : E ≃ₗ[ℝ] (I → ℝ)) : Prop where
  w₀_mat (ξ) : Pack.matrix d (Pack.one d) (w₀ ξ) = wedge₀ (cx ξ)
  w₁_mat (ξ) : Pack.matrix (Pack.one d) (Pack.two d) (w₁ ξ) = wedge₁ (cx ξ)
  w₂_mat (ξ) : Pack.matrix (Pack.two d) (Pack.one d) (w₂ ξ) = wedge₂ (cx ξ)

  i₁_mat (v) : Pack.matrix (Pack.one d) d (i₁ v) = icon₁ (cx v)
  i₂_mat (v) : Pack.matrix (Pack.two d) (Pack.one d) (i₂ v) = icon₂ (cx v)
  i₃_mat (v) : Pack.matrix (Pack.one d) (Pack.two d) (i₃ v) = icon₃ (cx v)

end Icon

class IconAPI : Prop where
  real (E : Type) [AddCommGroup E] [Module ℝ E] : Icon.RealFacts E
  mat (I : Type) [Fintype I] : Icon.MatFacts I
  pack {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
    (d : E ≃ₗ[ℝ] (I → ℝ)) : Icon.PackFacts d

namespace Icon
export IconAPI (real mat pack)
end Icon

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
