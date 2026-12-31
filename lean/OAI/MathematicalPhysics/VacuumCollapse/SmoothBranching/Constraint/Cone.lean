module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.SobolevDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBase

/-!
# Support geometry for constraint repair

See Zd1 and Al1.3. We take the support classes to be a family of periodic closed sets admitting
a common system of inward cones. Examples include the periodization of the closure of one
Lipschitz domain compactly contained in a fundamental cube. Small translations and small
boundary offsets of such a set can be treated together; locally the graphs need only be uniformly
Lipschitz and sufficiently close. No smoothness in a parameter for the supports is required.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint

set_option autoImplicit false

open Function Set

/-- Uniform cone geometry. The radius `r` controls both the patch size and the cone aperture
(ball of admissible directions around `v`); the depth parameter is in `(0,1]`.

At points well away from all the boundaries, one may take `v = 0`. -/
structure ConeFamily (𝒟 : Set (Set (V 3))) : Prop where
  closed : ∀ ⦃D⦄, D ∈ 𝒟 → IsClosed D
  periodic : ∀ ⦃D⦄, D ∈ 𝒟 → ∀ (x : V 3) (n : Fin 3 → ℤ),
    x + (fun i => (n i : ℝ)) ∈ D ↔ x ∈ D
  cone : ∀ x : V 3, ∃ r : ℝ, 0 < r ∧ ∃ v : V 3, ∀ D ∈ 𝒟, ∀ y ∈ D,
    dist x y < r → ∀ t ∈ Ioc (0 : ℝ) 1, Metric.ball (y + t • v) (t * r) ⊆ D

/-- Region of exact repair in the directed solver: every point within distance less than the
margin from some point outside the permitted support. -/
def front (D : Set (V 3)) (a : ℝ) : Set (V 3) :=
  {x | ¬ Metric.ball x a ⊆ D}

open PDE

/-- Interface for approximation with a margin. -/
class Advance.API : Prop where
  /-- Periodic fields supported in a closed set with inward cones can be approximated
  by fields supported deeper in the set. Both the hypothesis and the approximation use
  whole-torus Sobolev norms. -/
  advance {𝒟 : Set (Set (V 3))} (hc : ConeFamily 𝒟) {D : Set (V 3)} (hD : D ∈ 𝒟)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {m : ℕ} (hm : 6 ≤ m)
    {f : V 3 → E} {a : ℝ} (hf : HBall m f a) (hs : support f ⊆ D) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ g : V 3 → E, HBall m (g - f) ε ∧ EqOn g 0 (front D δ)

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint
