module
public import Mathlib.Analysis.Calculus.FDeriv.Defs

/-!
# A finite Morse diagram test on a stationary return

The hypothesis used for the measure-zero argument replacing the bridge-duration
analysis in Ih1.4. Only required of a **limit** station (not of tickets, not
of actual spacetimes). Dimensions and magnitudes below do not matter: we just
need finitely many limiting periodic orbits with heteroclinics ordered
acyclically, and one expanding direction at each.

## Why this particular engine input

Here is how the test reads on the station in the manuscript.

* Use Va3.1 (for A, see Ai1). We need Xa2 (Ah1 for A, which specifically
  doesn't change the I conclusions) on I, in particular gentle geometry +
  source conditions of Za4 and Hc3.1. Use the specified period first.
* Let `s` consist of starting slope states `(x,v)` for null rays staying in
  the closed disk through one period, and `F` the period map in slope coordinates.
  A slope is spatial velocity with time the slicing variable. Off this set,
  `F` only matters near `s`, where it's extended to the ambient (six-dimensional)
  slope state space as the return map of the pregeodesic ODE. This also
  preserves locally the submanifold of null directions on the seam; its
  restriction to that submanifold is smoothly conjugate to any of the other
  representations of null return (e.g. using normalized spatial covectors).
  The constant metric rescaling from echo to echo doesn't affect these maps.
* Each complete orbit in `s` therefore gives a ray to which Hb5.1 applies.
  A future-staying ray is either a horizon generator or tends to a bridge.
  For a generator, the complete orbit runs from the source to the sink or
  is a fixed point, by Za4.2. Otherwise the positive limit is a bridge and
  the negative limit is a bridge or a pole. (If asymptotic to a bridge,
  convergence here is to a seam fixed point, Hb3.1.)
  To see the negative-limit assertion when tending backwards to the lifted
  horizon, project to the latter. This gives asymptotic iterates of a map
  (the inverse return) with north-south dynamics, with errors tending to zero.
  If not tending to the repeller, take a subsequence with positive distance
  from it and hence forced into any given sufficiently small trapping
  neighborhood of the attractor after a bounded number of further iterates.
  So we can rank the two poles in order followed by all bridges in topological
  order in the DAG of Hb5.1 (since a non-bridge going from a bridge to a
  bridge requires an edge).
* At every one of these fixed points the derivative of the return on null
  directions has an eigenvalue of modulus greater than one. At bridges
  this is by definition (Hb3.1); at either pole the contact multiplier
  (eigenvalue on the contact quotient) is expanding since the frequency rate
  on the generator is strictly negative (Za4.1, shrinking time).
  Thus the ambient derivative also has such an eigenvalue.
* Take a long multiple of the period, just for these tests/estimates (this
  doesn't mean modifying the echoes or the solution constructed by the
  engine). Complete null orbits still converge as before, since they are
  subsequences, with no new fixed points. And for every fixed point the
  derivative of the ambient return now has the `HasExpandingCone` property
  below. Indeed write the invariant splitting into generalized eigenspaces
  in two groups, expanding (`|λ| > 1`) and the rest. Use as open cone
  `{v | ‖v.rest‖ < ‖v.expanding‖}`. The expanding component grows uniformly
  exponentially; growth on the rest is at most polynomial. So a high
  enough power sends the closed cone (apart from zero) strictly into the open
  cone and expands norms by a factor greater than 2 there. These two properties
  persist under a small relative error (by compactness on unit vectors).

Thus the test only packages consequences of specific manuscript engine
outputs. It doesn't for instance require a measure estimate as an engine input.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter

set_option autoImplicit false

open Filter Topology

@[expose] public section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A robustly forward-expanding cone. We don't need to assume homogeneity. -/
def HasExpandingCone (A : X →L[ℝ] X) : Prop :=
  ∃ C : Set X, IsOpen C ∧ 0 ∉ C ∧ 0 ∈ closure C ∧
    ∃ ε > 0, ∀ v ∈ C, ∀ w : X, ‖w - A v‖ ≤ ε * ‖v‖ → w ∈ C ∧ 2 * ‖v‖ ≤ ‖w‖

/-- Finite Morse DAG plus expansion, for two-sided orbits in `s`. -/
structure Trapping (s : Set X) (F : X → X) : Prop where
  finite : {x ∈ s | F x = x}.Finite
  dag : ∃ rank : X → ℕ, ∀ z : ℤ → X,
    (∀ i, z i ∈ s) → (∀ i, F (z i) = z (i + 1)) →
      (∀ i, z i = z 0) ∨
      ∃ p ∈ s, ∃ q ∈ s, F p = p ∧ F q = q ∧
        Tendsto z atBot (𝓝 p) ∧ Tendsto z atTop (𝓝 q) ∧ rank p < rank q
  expanding : ∀ x ∈ s, F x = x → HasExpandingCone (fderiv ℝ F x)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter
