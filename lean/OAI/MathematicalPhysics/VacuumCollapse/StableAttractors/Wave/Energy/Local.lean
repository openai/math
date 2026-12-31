module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Window
public import Mathlib.Basic.Real.Sign

/-!
# Notation for local energy estimates

We measure the wave pair `u` (displacement), `v` (velocity) by the L²-norm of the jet
`jet u v`. Naturally the error in the equation has one spatial derivative measured
in its displacement row as well.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy

set_option autoImplicit false

open Set Filter
open scoped Topology

variable {p : X 4 → WP} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Regular hyperbolic principal coefficients. -/
structure Regular (p : X 4 → WP) (s : Set (X 4)) : Prop where
  smooth : COn 1 p s
  good : ∀ x ∈ s, (p x).Good

/-- Quantitative regularity controls. -/
structure Cost (p : X 4 → WP) (s : Set (X 4)) (M : ℝ) : Prop where
  coeff : ∀ x ∈ s, ‖p x‖ ≤ M
  deriv : ∀ x ∈ s, ∀ i, ‖pd i p x‖ ≤ M
  quad : ∀ x ∈ s, ∀ ξ, ‖ξ‖ ^ 2 ≤ M * (p x).quad ξ

/-- Jet of the residual in the pair of principal evolution equations.
The displacement residual is `pd 0 u - v`. -/
def error (p : X 4 → WP) (u v : X 4 → E) : X 4 → (Option (Fin 4) → E) :=
  jet (pd 0 u - v) (fun x => pd 0 v x - (p x).vel u v x)

/-- Locally, error absorbed by the first jet (e.g. homogeneous equation
with locally bounded lower coefficients). -/
def HomAt (p : X 4 → WP) (u v : X 4 → E) (s : Set (X 4)) (x : X 4) : Prop :=
  ∃ C : ℝ, ∀ᶠ y in 𝓝[s] x, ‖error p u v y‖ ≤ C * ‖jet u v y‖

/-- Classical pair with locally controlled homogeneous lower terms near s.
All smoothness assumed at the points of s as usual; the error bound is local
*within* s. -/
structure Quiet (p : X 4 → WP) (u v : X 4 → E) (s : Set (X 4)) : Prop
    extends Regular p s where
  disp : COn 2 u s
  vel : COn 1 v s
  hom : ∀ x ∈ s, HomAt p u v s x

/-- Squared spatial L² norm on a time slice. -/
def sliceSq {F : Type} [Norm F] (s : Set (X 4)) (w : X 4 → F) (t : ℝ) : ℝ :=
  ∫ y in cut s t, ‖w (X.cons t y)‖ ^ 2

/-- Conclusions for quantitative estimates, with loss L.
The trace variant avoids the exponential by paying for the spacetime L² quantity. -/
structure Estimates {F : Type} [Norm F] (a b : ℝ) (s : Set (X 4))
    (w : X 4 → F) (f : X 4 → ℝ) (L : ℝ) : Prop where
  energy : sliceSq s w b + (∫ x in s, ‖w x‖ ^ 2) ≤
    L * Real.exp (L * |b-a|) * (sliceSq s w a + ∫ x in s, f x ^ 2)
  trace : sliceSq s w b ≤
    L * (sliceSq s w a + (∫ x in s, ‖w x‖ ^ 2) + ∫ x in s, f x ^ 2)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy
