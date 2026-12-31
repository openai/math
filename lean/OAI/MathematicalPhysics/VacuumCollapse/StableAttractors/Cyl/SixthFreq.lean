module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoords
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flow
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Frequency and repulsion rates

For rays of a regular temporal cylinder metric, use slice time
as parameter and frequency = Euclidean length of the spatial covector
in `Ray.Sol` phase coordinates. `Ray.factor` is the ratio of final
to initial frequency. We work with (nonzero) null covectors.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

open Ray

/-- Uniform red/blue shift bounds, strictly between given logarithmic
rates. We use this directly on *all* surviving segments instead of
trapped invariant measures. -/
def Freq (g : GField) (D : Set (X 4)) (lo hi : ℝ) : Prop :=
  ∃ l > lo, ∃ u < hi, ∃ B : ℝ, ∀ a b z, a ≤ b → Segment g a b z D →
    l * (b-a) - B ≤ Real.log (factor g a b z) ∧
    Real.log (factor g a b z) ≤ u * (b-a) + B

/-- Data for a ray periodic in position and direction.
κ records mean log *loss* of frequency per time; not the frequency
measured by an observer. -/
structure Orbit where
  p : ℝ → Phase 3
  κ : ℝ

def Orbit.x (m : Orbit) (t : ℝ) := event t (m.p t)

/-- Verify the trajectory, periodicity up to dilation of momentum,
and value of κ (intended for nonzero period in cylinder coordinates). -/
structure IsOrbit (g : GField) (L : ℝ) (m : Orbit) : Prop where
  sol : Sol g 0 m.p Set.univ
  shift : ∀ t, m.p (t + L) = dil (Real.exp (-m.κ * L)) (m.p t)

/-- Interior marked ray, with repulsion in direction space.
The arguments of the differentials are normalized phase points
(differential in the full six-dimensional space). -/
structure Repels (g : GField) (L c : ℝ) (m : Orbit) : Prop extends IsOrbit g L m where
  clearance : ∀ t, rad (m.x t) ∈ Set.Ioo 0.2 0.3
  backward : ∃ u < 0, ∃ B : ℝ, ∀ a b : ℝ, a ≤ b →
    ‖fderiv ℝ (dflow g b a) (dir (m.p b))‖ ≤ B * Real.exp (u * (b-a))
  forward : ∃ u < 0.01 * c, ∃ B : ℝ, ∀ a b : ℝ, a ≤ b →
    ‖fderiv ℝ (dflow g a b) (dir (m.p a))‖ ≤ B * Real.exp (u * (b-a))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl
