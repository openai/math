module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Region

/-!
# Escape weights for the gate argument

`Attracts` is the qualitative property of the limiting periodic gated annulus:
every two-sided infinite causal path (remaining in that annulus) gets asymptotically
close to the pin. There is no rate or uniformity assumption.

`Escape` says that there are periodic strict escape functions away from the pin
whose derivative along future causal vectors has an arbitrarily small upper
bound (per unit time) even near the pin.

## Interface with the manuscript

Here is why the qualitative hypothesis is available as an input from
the station constructions. This justification concerns the limiting
periodic metric in chamber units (including a periodic choice of
coordinates), not the actual solution on the ancient cylinder.
The pin here is taken parametrized by coordinate time.

* `time_pos`, `smul`, `bounded`, `closed`, `convex` are elementary:
  cone slices are ellipsoids (solid) on the closed region, compact
  modulo joint time translation by the station period, since the
  time is temporal. Outside this region only periodicity is required.
* For `Attracts`: a Lipschitz path as here has derivative a.e.;
  integration shows it is parametrized by the coordinate time up to
  translation. It is a future causal path (with the usual convention
  of testing tangents a.e.).
* In either construction we can use that (i) the pin is the only
  two-sided trapped null ray in the closed retained annulus and (ii)
  on slightly narrowing the cones no causal paths remain there for
  arbitrarily long. These are respectively Aj1.2 and its flight time
  paragraph in the closed horizon construction, Xa1.3's tangent pin
  geometry and Xg1.3 in the creased construction. Thus (i) applies
  to the station itself, (ii) to a sequence of auxiliary metrics. In
  particular by (ii) there is no strict timelike loop in the period
  quotient of the annulus: a strict (up to piece endpoints) piecewise
  smooth timelike loop would persist on slight narrowing.
* Indeed every infinite forward causal path remaining there must
  tend to the pin. Otherwise, translating arbitrarily late portions
  staying away at their midpoints back by integer periods and taking
  a subsequence (also taking the time modulo period convergent),
  one gets a two-sided limit causal path. Here we use bounded
  velocities and the standard limit curve theorem. The limit path is
  strictly inside, by the spacelike boundary signs. Its midpoint
  isn't on the pin. So the path isn't everywhere a null geodesic, by
  (i). There is therefore a segment whose endpoints can be connected
  by a strict timelike path in the interior, by the usual local
  push-up lemma (equivalently, the prompt curves in convex normal
  neighborhoods are null geodesics). This timelike connection persists
  for endpoints in small neighborhoods of these two points. But on
  the original path in the period quotient, such neighborhoods are
  visited arbitrarily late. A segment of the original path can thus
  be found between the neighborhoods in reverse order, in the open
  interior (again by the boundary signs). This gives a closed causal
  loop with a timelike portion in the open interior, hence a timelike
  loop by push-up, a contradiction.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate

set_option autoImplicit false

open Set Filter
open scoped Topology

/-- Every two-sided infinite causal path tends to the target (specified
by vanishing of `d`) as time tends to positive infinity. -/
def AttractsTo (R : Region) (causal : V 4 → V 4 → Prop) (d : V 4 → ℝ) : Prop :=
  ∀ (p : ℝ → V 4),
    (∃ K, LipschitzWith K p) →
    (∀ t, p t ∈ R.K) →
    (∀ t v, HasDerivAt p v t → v 0 = 1 ∧ causal (p t) v) →
    Tendsto (fun t => d (p t)) atTop (𝓝 0)

/-- Attraction to a moving point. -/
def Attracts (R : Region) (causal : V 4 → V 4 → Prop) (pin : ℝ → V 4) : Prop :=
  AttractsTo R causal (fun x => dist x (pin (x 0)))

/--
Qualitative escape hypothesis. Along with `attract` we specify the elementary
cone properties used here: spatial compactness means the speeds are uniformly
bounded; the normalized velocity sets are closed and convex.
-/
structure WeakEscape (R : Region) (causal : V 4 → V 4 → Prop) (d : V 4 → ℝ) : Prop where
  periodic : Function.Periodic causal R.step
  cont : Continuous d
  per : Function.Periodic d R.step
  time_pos (x : V 4) : x ∈ R.K → ∀ v : V 4, causal x v → v ≠ 0 → 0 < v 0
  smul (x : V 4) : x ∈ R.K → ∀ v : V 4, causal x v → ∀ b : ℝ, 0 < b → causal x (b • v)
  bounded : ∃ C : ℝ, ∀ x ∈ R.K, ∀ v : V 4, v 0 = 1 → causal x v → ‖v‖ ≤ C
  closed : IsClosed {p : V 4 × V 4 | p.1 ∈ R.K ∧ p.2 0 = 1 ∧ causal p.1 p.2}
  convex (x : V 4) : x ∈ R.K → Convex ℝ {v : V 4 | v 0 = 1 ∧ causal x v}
  attract : AttractsTo R causal d

/-- Periodic weights giving strict decay along causal paths away from a target. -/
def EscapeFor (R : Region) (causal : V 4 → V 4 → Prop) (d : V 4 → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ B : ℝ, ∃ f : V 4 → ℝ,
    Function.Periodic f R.step ∧ ContDiff ℝ 1 f ∧
    ∀ x ∈ R.K, ∀ v, causal x v →
      fderiv ℝ f x v ≤ (ε - B * d x) * v 0

/-- Periodic weights giving strict decay along causal paths away from `pin`. -/
def Escape (R : Region) (causal : V 4 → V 4 → Prop) (pin : ℝ → V 4) : Prop :=
  EscapeFor R causal (fun x => dist x (pin (x 0)))

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate
