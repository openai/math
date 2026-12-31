module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LinBasic

/-!
# Diffraction estimate for use in force bounds

A quadratic propagation has an elliptical intensity envelope. We need only
the diameter bound and a single thin projection.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon

set_option autoImplicit false

@[expose] public noncomputable section

/-- Jacobi transverse response to initial momentum. -/
def Quad.jacobi (q : Quad) (u r t : ℝ) : Mat 2 :=
  fun i j ↦ (q.S u r t (0, Pi.single j 1)).1 i

/-- Pointwise dispersion profile, with X in units of the waist width ℓ.
D is the area scale. n gives a thin projection. -/
def Diffraction (K : Scale) (B : ℋ ℝ) (J : ℋ (Mat 2)) (A : ℋ ℝ)
    (f : ℋ (X 2 → ℂ)) (ok : ℋ (X 2) → Prop := fun _ ↦ True) : Prop :=
  ∃ (D : ℋ ℝ) (n : ℋ (X 2)),
    Ev (0 < D) ∧
    K.g.Dom (1 + B * ‖J‖ + B^2 * |J.det|) D ∧
    K.g.Dom D (B^2) ∧
    K.g.Dom (1 : ℋ ℝ) (D * ‖n‖^2) ∧
    K.g.Dom n 1 ∧
    ∀ x : ℋ (X 2), ok x →
      K.g.Dom (‖f x‖^2) (A^2 / D / (1 + (n ⬝ᵥ x)^2 + (‖x‖ / B)^2))

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon
