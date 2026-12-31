module

public import OAI.MathematicalPhysics.NewtonianGravity.One.LayoutSetup
public import OAI.MathematicalPhysics.NewtonianGravity.Recedes
import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Forecast

/-!
# Layout references along a run

Pose path and pose parameter come from matching and prediction, with
the path depending only on design, the parameter fixed on a run.
Given these, we have our layout. We shield the forecast dependency
by not exposing the definitions of the pose data.

Here we define accessors at each query. All velocities are
physical-forward. We also specify geometry contracts `Problem.Layouts`
and define straight crossing maps on this layout.
-/

public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.One.Problem

open Set Filter
open OAI.MathematicalPhysics.NewtonianGravity.Three (Knobs hierarchy)
open scoped RealInnerProductSpace

/-- Pose path: center and direction of the central layout's second row. -/
def poseRow (P : Problem) (k : Knobs) : SiteRow P.D.Ext × SiteRow P.D.Ext :=
  (P.atlas k).row

/-- The pose parameter for the layout. -/
def Run.poseVar {P : Problem} (x : P.Run) : ℝ := x.forecast.pose.2

@[expose] section

variable {P : Problem}

structure Posed (P : Problem) : Prop where
  frame : ∀ᶠ k in hierarchy, (P.blueprint k).frame (P.poseRow k).1 (P.poseRow k).2
  range : ∀ᶠ x in P.run, |x.poseVar| ≤ 1

/-- The layout (in common axes, with the pose already applied). -/
def Run.layout (x : P.Run) : Layout P.D.p P.D.d :=
  (P.blueprint x.k).play P.D.d P.sep x.song (P.poseRow x.k).1 (P.poseRow x.k).2 x.poseVar

namespace Query

variable (q : P.Query)

def site := q.x.layout.site q.i

def y := q.x.layout.y q.i

def leg := q.x.layout.leg (edge q.i)

def gain : Gain := q.song.step (edge q.i)

def time := q.x.layout.time (edge q.i)

def ω : ℝ := q.leg.winding P.sep P.κ 0 q.time q.y

/-- Relative velocity, traveler minus station, at either terminal. -/
def vel : Side → OAI.MathematicalPhysics.NewtonianGravity.V P.D.d
  | .future => q.leg.splitV P.sep q.time q.y
  | .past => q.prev.gain.2⁻¹ • q.prev.leg.endV q.prev.time q.prev.y

/-- Duration in own units (whole flight). -/
def ownTime : Side → ℝ
  | .future => q.time
  | .past => q.prev.time / q.prev.gain.time

/-- Winding (whole flight) in own units. -/
def ownWind : Side → ℝ
  | .future => q.ω
  | .past => q.prev.ω / q.prev.gain.ratio

/-- Sites at the terminal, counting the traveler as a separate site. -/
def startSites (s : Side) : Y (StationIx P.D.p) P.D.d :=
  Y.split P.sep q.site q.y 0 (q.vel s)

/-- Straight motion, from the given terminal. The argument is the
fraction of the reference flight duration. -/
def path (s : Side) (τ : ℝ) :=
  Y.free P.sep (s.time (q.ownTime s * τ)) (q.startSites s)

theorem vel_eq (s : Side) :
    q.vel s = q.x.layout.vel P.sep (q.song.step (edgeAt q.i s)) (edgeAt q.i s) s := by
  cases s <;> simp only [Layout.vel, edgeAt, src_edge] <;> rfl

/-!
## Geometry of the layout references: specification

Here `Problem.Layouts` gives the estimates along runs: the exact transfers,
coarse bounds, validity of the discrete hints in measurement geometry, and
clearance for the actual layouts (adapted to the poses). More analytic layout
results, for the shape chart and linear control, are not needed to state this
interface.
-/

/-- Opposite endpoint of either incident flight. -/
def across : Side → P.Query
  | .future => q.next
  | .past => q.prev

/-- A geometric lower bound small on scale 1, but large compared with
`L ^ (-η)`. -/
def relief : ℝ := (Real.sqrt q.u)⁻¹

/-- Identities and early-chosen coarse bounds for the layout. -/
structure Exact : Prop where
  src : q.leg.src = q.site
  dst : q.leg.dst = q.next.site
  step : q.leg.step P.sep q.gain q.time q.y = q.next.y
  gain_pos : q.gain.Pos
  time_pos : 0 < q.time
  angular : Y.angular q.y = 0
  /-- Straight path hits its target after converting units. -/
  path : Y.scale q.gain.1⁻¹ q.gain.2⁻¹ (q.path .future 1) =
    q.next.startSites .past
  target_hit (s) :
    Y.gap Y.traveler (q.path s 1) =
      Y.gap (Y.station (q.across s).site) (q.path s 1)
  distinct (s) : q.site ≠ (q.across s).site
  capped : ∀ s, ∀ g ∈ Gr.box P.D.d,
    Layout.Capped P.t P.m (P.layoutCap q.k) q.site (g.act q.y)
      (g.sigma • g.Q (q.vel s)) (g.timeFactor * q.ownTime s) (g.zeta * q.ownWind s)

/-- First-coordinate projections (robust under small changes of axes). -/
structure Cones (C : ℝ) (s : Side) (n : OAI.MathematicalPhysics.NewtonianGravity.V P.D.d) : Prop where
  speed : C⁻¹ ≤ |⟪n, q.vel s⟫|
  vel (i) : C⁻¹ ≤ |⟪n, Y.vel P.sep (q.startSites s) i⟫|
  vel_sub {i j} : i ≠ j →
    C⁻¹ ≤ |⟪n, Y.vel P.sep (q.startSites s) i - Y.vel P.sep (q.startSites s) j⟫|
  gap {i j} : Y.collapse q.site i ≠ Y.collapse q.site j →
    C⁻¹ ≤ |⟪n, Y.gap i (q.startSites s) - Y.gap j (q.startSites s)⟫|

/-- Clearance and pivot conditions. -/
structure Clear (C : ℝ) : Prop where
  one : 1 ≤ C
  cones (s) {n} : ‖n‖ = 1 → 1 / 2 ≤ ⟪n, axis P.D.d 0⟫ → q.Cones C s n
  apart (s) {i j} : Y.collapse q.site i ≠ Y.collapse q.site j →
    Y.collapse (q.across s).site i ≠ Y.collapse (q.across s).site j →
    ∀ τ, q.relief ≤ ‖Y.gap i (q.path s τ) - Y.gap j (q.path s τ)‖
  /-- Concentration along one line for this segment's reference flight
  (stated at departure). -/
  off : ∃ e : OAI.MathematicalPhysics.NewtonianGravity.V P.D.d, ‖e‖ = 1 ∧ ∀ i,
    ‖offLine e (Y.pos P.sep (q.startSites .future) i)‖ ≤ ((q.h : ℝ) ^ 25)⁻¹ ∧
    ‖offLine e (Y.vel P.sep (q.startSites .future) i)‖ ≤ ((q.h : ℝ) ^ 25)⁻¹
  origin (s i τ) : q.relief ≤ ‖Y.pos P.sep (q.path s τ) i‖
  target (s) {τ} : τ ≤ 2 / 3 →
    C⁻¹ ≤ ‖Y.gap Y.traveler (q.path s τ) -
      Y.gap (Y.station (q.across s).site) (q.path s τ)‖
  det : let v := q.vel .future; let v' := q.next.vel .past
    q.relief ≤ |⟪axis P.D.d 0, v⟫ * ⟪axis P.D.d 1, v'⟫ -
      ⟪axis P.D.d 0, v'⟫ * ⟪axis P.D.d 1, v⟫|
  rank : q.relief ≤ ‖wedge (Gauge.gapL 0 q.y) (Gauge.gapL 1 q.y)‖
  pivot (j) : C⁻¹ ≤ |⟪Y.gap (some j) q.y, Y.mom (some j) q.y⟫|

/-- Hint works for CF in aligned axes and scales bounded by `D`. -/
def Sensor (C D : ℝ) : Prop :=
  1 ≤ C ∧ (1 ≤ D →
    ∀ (cf : P.D.CF) (flip : Bool) (R : OAI.MathematicalPhysics.NewtonianGravity.V P.D.d →L[ℝ]
      OAI.MathematicalPhysics.NewtonianGravity.V P.D.d)
      (a b : ℝ),
    let sign : ℝ := if flip then -1 else 1
    IsRot R →
    (P.D.d = 3 → 1 / 2 ≤ ⟪axis P.D.d 1, R (axis P.D.d 2)⟫) →
    a ∈ Icc D⁻¹ D → b ∈ Icc D⁻¹ D →
    (∀ i, cf.X i = (sign * a) • R.adjoint (Y.relPos q.site q.y i)) →
    (∀ i, cf.T i = (sign * b) • R.adjoint
      (Y.relVel (Y.joined P.sep q.site) q.site q.y i)) →
    cf.Geometry C q.relief (P.hint q.k (P.poseRow q.k).1 flip q.song q.i))

end Query

/-- The geometry interface at the actual poses. -/
structure Layouts (P : Problem) : Prop where
  exact : ∀ᶠ q in P.queries, q.Exact
  clear : ∃ C : Knobs → ℝ, ∀ᶠ q in P.queries, q.Clear (C q.k)
  sensor (D : P.Outer → ℝ) : ∃ C : P.Outer → ℝ,
    ∀ᶠ q in P.queries, q.Sensor (C q.o) (D q.o)
  regular : ∃ K : Knobs → Leg P.D.p → Set (ℝ × Y P.D.Ext P.D.d),
    (∀ k l, IsCompact (K k l)) ∧
    (∀ k l, ∀ x ∈ K k l, l.Regular P.sep 0 x.1 x.2) ∧
    ∀ᶠ q in P.queries, ∀ g ∈ Gr.box P.D.d, (g.timeFactor * q.time, g.act q.y) ∈ K q.k q.leg

/-!
## Straight transfers at fixed winding

Zero exterior angular momentum and zero energy level. Cf. Paper I §§B, ZA, J.
Use the augmented (group, shape, winding) coordinates. An across-leg map at
fixed winding determines a quotient map: replace the winding by a quotient
control and suppress the group. `Query.M` is the derivative of this quotient map.
It will be used in constructing links; in particular, its determinant also gives the
determinant of a winding-slice Jacobian for the straight transfer.
We work with raw shape coordinates.
-/

namespace Query

set_option maxSynthPendingDepth 3

variable (q : P.Query)

local notation "G" => Gr P.D.d
local notation "X" => Shape P.D.p P.D.d

/-- Center for straight transfer in a group frame. -/
def crossCenter (g : G) : (G × X) × ℝ := ((g, 0), g.zeta * q.ω)

/-- Straight transfer at zero exterior angular momentum and zero energy level (winding
coordinate supplied in departure flight units, not output).
Works near each center; uses the corresponding duration branch. -/
def cross (x : (G × X) × ℝ) : G × X :=
  let y := makeY q.y x.1.2 x.1.1 0
  let t := q.leg.duration P.sep P.κ (x.1.1.timeFactor * q.time) y 0 x.2
  let y' := q.leg.step P.sep q.gain t y
  (readGr q.next.y y', readXi q.next.y y')

/-- Project to the quotient (shape and quotient control). Same convention
at either end of the flight, using the *same* winding. -/
def fiberProj (x : (G × X) × ℝ) : X × ℝ :=
  (x.1.2, x.2 / x.1.1.zeta - q.ω)

def fiberLift (z : G × X × ℝ) : (G × X) × ℝ :=
  ((z.1, z.2.1), z.1.zeta * (z.2.2 + q.ω))

/-- Transfer on the quotient, defined from the identity group element. -/
def fiberMove (u : X × ℝ) : X × ℝ :=
  let x := q.fiberLift (gb _, u)
  q.fiberProj (q.cross x, x.2)

/-- Linear transfer at the reference leg on the quotient. -/
def M : X × ℝ →L[ℝ] X × ℝ :=
  fderiv ℝ q.fiberMove 0

end Query
end
end OAI.MathematicalPhysics.NewtonianGravity.One.Problem
