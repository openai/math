module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Door
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManKillingPatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet.Axis

/-!
# Two-sided quiet anchor

Reference problem for extending the rectangle to both quiet ends
(plugging as in PRS V.E). A variant of the outer
door (compare Za) where both legs continue to a pole.

Conventions of `Attach.Door`: past Cauchy data point **toward the
past**, coordinates on seams are the spatial Cartesian coordinates
themselves, no warp in the seam data. Quiet caps use the same orientation;
thus `Quiet.Past` is used for *both* complete legs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G

set_option autoImplicit false

@[expose] public section
noncomputable section

open Attach.Door Filter
open scoped ContDiff Topology Matrix.Norms.Elementwise

/-- `true` = future. Both legs oriented outward. -/
def wing (d : Legs) (b : Bool) : Data := if b then d.plus else d.minus

/-- Metric in seam coordinates (outward time s, physical Cartesian y). -/
def seam (P : Pattern) (b : Bool) (g : V 4 → Mat 4 4) :=
  if b then P.plusMetric g else P.minusMetric g

/-- Two quiet legs sharing the same static exterior and sewn along
the two seams of one physical punctured chamber. -/
structure TwinLeg (k : ℕ) (g : V 4 → Mat 4 4) (P : Pattern) (d : Legs) : Prop
    extends Common P d where
  good : P.Good
  upright : P.Upright g
  past (b : Bool) : ∃ c K v, Quiet.Past k d.m d.R (wing d b) c K v ∧ Quiet.AxisStar d.R c K v
  seam (b y) : rad y ≤ 2 * P.D → wing d b =ᶠ[𝓝 y] Coord.sliceData (seam P b g) 0

/-- High finite-regularity chamber and legs used as reference to construct
both quiet ends at once. `rim` supplies a ball witness against Killing fields for a subsequent
constraint repair. -/
structure Anchor (g : V 4 → Mat 4 4) : Prop where
  sliced (z) : z ≠ 0 → Sliced (g z)
  smooth (z) : z ≠ 0 → ContDiffAt ℝ order g z
  ricci (z) : z ≠ 0 → Coord.ricci g z = 0
  rim (a q : ℝ) (y : V 3) : 0 < a → |q| ≤ 0.001 → rad y = 0.125 →
    Coord.WBall (fun z => g (a • z)) (tx q y) 0.001
  leg : ∃ P d, TwinLeg order g P d

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G
