module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius

/-!
# Extending the rectangle to the radiating ends: the core input

For the independent limits corollary.

The decked construction takes as input a core (an inner spacetime in
Cartesian coordinates on a punctured ball). We do it for a *family* of
cores consisting of the final rectangle together with regular resolutions.
This file defines the input, as far as designing the end is concerned.
It is separate from which probes will be used to distinguish emissions
and what happened at the puncture. This separation and grafting the end
once (no grafting within the rectangle induction) take advantage of
preserving a geometric, finite-annulus test for incompatibility of
radiation along the induction.

Sign convention: `false` past, `true` future. Thus a pair of labels
`p` gives one Hilbert cube coordinate `p false` for the past, and another
`p true` for the future.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Filter
open scoped ContDiff Topology Matrix.Norms.Elementwise

abbrev Label := ℕ → Set.Icc (-1 : ℝ) 1
abbrev Pair := Bool → Label

/-- The sign, past negative. -/
def sign (b : Bool) : ℝ := if b then 1 else -1

/-- A family of core metrics.

`X` will be compact metrizable. `regular` singles out cores with
smoothness through the puncture. `label` parametrizes the final
rectangle within the family. -/
structure Raw (X : Type) where
  g : X → V 4 → Mat 4 4
  regular : Set X
  label : Pair → X

variable {X : Type}

/-- Required degree for closeness on a fixed shell
(smoothness for individual cores meanwhile is through all orders). -/
def order : ℕ := 1000

/-- Shell closeness (to an anchor). -/
def Raw.Near (r : Raw X) (g₀ : V 4 → Mat 4 4) (s t ε : ℝ) : Prop :=
  ∀ x z, rad z ∈ Icc s t → ∀ j : ℕ, j ≤ order →
    dist (iteratedFDeriv ℝ j (r.g x) z) (iteratedFDeriv ℝ j g₀ z) < ε

/-- Properties on a punctured ball and continuity of the family.
No uniformity through puncture is required (even at regulars).
Except for density and continuity of the labeling,
these are the properties for making the end. -/
structure Raw.Ready [TopologicalSpace X] (r : Raw X) (T : ℝ) : Prop where
  pos : 0 < T
  dense : Dense r.regular
  continuous : Continuous r.label
  sliced : ∀ x z, rad z < T → (z ≠ 0 ∨ x ∈ r.regular) → Sliced (r.g x z)
  smooth : ∀ x z, rad z < T → (z ≠ 0 ∨ x ∈ r.regular) → ContDiffAt ℝ ∞ (r.g x) z
  ricci : ∀ x z, rad z < T → (z ≠ 0 ∨ x ∈ r.regular) → Coord.ricci (r.g x) z = 0
  tends : ∀ x z, rad z < T → z ≠ 0 → TendsCAt ∞ (𝓝 x) r.g (r.g x) z
  wing : ∀ (p q : Pair) (b : Bool), p b = q b →
    ∀ z : V 4, rad z < T → 0 < sign b * z 0 → r.g (r.label p) z = r.g (r.label q) z
  broad : ∀ p q (z : V 4), rad z < T → |z 0| < rad (sp z) →
    r.g (r.label p) z = r.g (r.label q) z

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G
