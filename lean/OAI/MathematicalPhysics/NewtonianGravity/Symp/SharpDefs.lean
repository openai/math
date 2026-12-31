module

public import OAI.MathematicalPhysics.NewtonianGravity.Symp.Defs

@[expose] public section

noncomputable section

open ContinuousLinearMap
open scoped Topology

namespace OAI.MathematicalPhysics.NewtonianGravity.Symp

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Type used to represent bivectors. -/
abbrev Bivec (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (E →L[ℝ] ℝ) →L[ℝ] E

namespace Sharp

/-- Skew sharp map. -/
def IsSkew (P : Bivec E) : Prop := ∀ a b : E →L[ℝ] ℝ, a (P b) = -b (P a)

/-- Poisson condition at a point: differentiability there, skewness locally,
and Jacobi tensor zero there. -/
structure IsPoissonAt (P : E → Bivec E) (x : E) : Prop where
  diff : DifferentiableAt ℝ P x
  eventually_skew : ∀ᶠ y in 𝓝 x, IsSkew (P y)
  cyclic (a b c : E →L[ℝ] ℝ) :
    a (fderiv ℝ P x (P x c) b) +
      b (fderiv ℝ P x (P x a) c) +
      c (fderiv ℝ P x (P x b) a) = 0

/-- Hamiltonian vector field. -/
def ham (P : E → Bivec E) (H : E → ℝ) (x : E) : E :=
  P x (fderiv ℝ H x)

/-- Poisson bracket. -/
def poisson (P : E → Bivec E) (H K : E → ℝ) (x : E) : ℝ :=
  fderiv ℝ H x (ham P K x)

/-- Linear pushforward. -/
def push (P : Bivec E) (A : E →L[ℝ] F) : Bivec F :=
  A.comp <| P.comp <| (compL ℝ E F ℝ).flip A

theorem push_apply (P : Bivec E) (A : E →L[ℝ] F) (a : F →L[ℝ] ℝ) :
    push P A a = A (P (a.comp A)) := rfl

/-- Direct sum. -/
def prod (P : Bivec E) (Q : Bivec F) : Bivec (E × F) :=
  push P (inl ℝ E F) + push Q (inr ℝ E F)

theorem prod_apply (P : Bivec E) (Q : Bivec F) (a : E × F →L[ℝ] ℝ) :
    prod P Q a = (P (a.comp (inl ℝ E F)), Q (a.comp (inr ℝ E F))) := by
  simp only [prod, add_apply, push_apply, inl_apply, inr_apply, Prod.mk_add_mk,
    add_zero, zero_add]

end Sharp
end OAI.MathematicalPhysics.NewtonianGravity.Symp
