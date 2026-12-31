module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Wake
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hall.RSiloHall
public import Mathlib.Analysis.Matrix.Normed

/-!
# Geometry as seen on a step

The annulus comes with bounds, position in the meridian chart,
vacuum in the quiet band, and inclination near axial.

`Echo` and `Early.Echo` are the counterparts to `Safe` (that
earlier API only concerns the basic structure and its regularity).
Bounds can involve an ordinary constant (`Cap`, chosen before
determining the schedule). In a late scenario we may not have d
infinitesimal; note that smallness relative to this constant could be
enforced by a further environment test.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ultra Stage
open scoped Matrix Matrix.Norms.Elementwise

namespace T.Glide

namespace Spine

variable [Request] [Design] [Block] [Zoom] (b : Spine K) (m : Magnitude)

/-- Spatial covector for testing aperture: spatial part of minus
the metric dual of the glider tangent. -/
def testCov (q : KV 4) : KV 3 :=
  Hall.spatialPart (-(b.gCart (b.chart q) *ᵥ (jac b.chart q *ᵥ b.vel q)))

/-- Near the ridge in scaled radius; moving near axially. -/
structure Signal : Prop where
  small : minor m ≤ 0.0001
  radius {X} : X ∈ b.tube → ∀ a : Hall K, a.s = m.s →
    |a.R X - 1/200| ≤ minor m
  nonzero {q} : q ∈ b.band → b.testCov q ≠ 0
  radial {q} : q ∈ b.band →
    |Hall.radial (b.chart q) (b.testCov q)| / m.s ≤ minor m
  inclination {q} : q ∈ b.band →
    |Hall.inclination (b.chart q) (b.testCov q) - 1| ≤ minor m
  -- Consequence: scanners here exclude meridional covectors
  scanner {a : Hall K} {X ξ} : a.s = m.s → X ∈ b.tube →
    Hall.length ξ = 1 → a.Cone 0.001 X ξ → 1/1000 ≤ |Hall.pPhi X ξ|

/-- The pp boost acting as a constant frame in annulus coordinates. -/
def boostFrame : KMat 4 4 :=
  diag2 (Matrix.of (vec2 (vec2 b.ut 0) (vec2 b.uz b.vz))) 1

def velConn (q : KV 4) : KMat 4 4 :=
  Matrix.of fun i j => ∑ k, EE.Spot.christ b.g q i k j * b.vel q k

/-- For propagator along the gliders. -/
structure Boosted (w : ℝ) : Prop where
  jac {q} : q ∈ b.band → Limited (b.boostFrame⁻¹ * jac b.vel q * b.boostFrame)
  conn {q} : q ∈ b.band → Limited (b.boostFrame⁻¹ * b.velConn q * b.boostFrame)
  frame : Price (-w) b.boostFrame
  frame_det : b.boostFrame.det ≠ 0
  frame_inv : Price (-w) b.boostFrame⁻¹

end Spine

/-- Convexity with a little room in axial momentum. -/
def Ann.Wider [Request] [Design] [Block] [Zoom] (b : Ann K) (m : Magnitude) : Prop :=
  ∀ u : KV 4, b.Near (b.atDepth (u 2)) → b.Pocket (u 3 / b.a) →
    ∀ v, pair (b.gPocket u) v v = 0 → |(b.gPocket u *ᵥ v) 1| ≤ m.pow (s 610) →
      v 2 = 0 → v 3 = 1 → |connection b.gPocket u v 2 - 1| ≤ 0.01

class Cap [Request] [Design] [Forecast] [Block] where
  pad : ℝ
  pad_pos : 0 < pad
  C : ℝ
  one_le : 1 ≤ C

variable [Request] [Design] [Forecast] [Block] [Ridge] [Loop]

abbrev Cap.limit [Cap] [Zoom] : K := K.real Cap.C

def Loop.inner (lane : Lane) (p : ℝ) : Set (Fin 2 → ℝ) :=
  Loop.box lane ∩
  {z | 1/4 + p < ‖z‖ ∧ ‖z‖ < 2 - p ∧
    (lane = .main → Loop.xmin + p < z 0 ∧ z 0 < Loop.xmax - p)}

section
variable [Cap] [Zoom]

/-- A padded version (smaller, still sufficient for the glider geometry). -/
def Belt.inner (a : Belt) : Set (KV 2) :=
  {z | ∃ x ∈ Loop.inner a.lane Cap.pad, Shadows z x}

def Belt.areaPad (a : Belt) : Set (KV 4) :=
  {X | ∃ z ∈ a.inner, ∃ t y, a.send t y z = X}

end

/-- Common guarantees for the final geometry. -/
structure Echoed [Cap] [Zoom] (a : Belt) (b : Ann K) (r : Hy (Ann ℝ)) (w : ℝ) : Prop where
  regular : b.Regular w
  flown : b.toSpine.Flown w
  half : Half.Ready b.toSpine
  short : a.lane = .main → Half.Short.Ready b
  pad : b.toSpine.tube ⊆ a.areaPad
  position : b.toSpine.Position a
  slim : b.toSpine.Slim a.mag Cap.limit
  coarse : b.Coarse (major a.mag)
  signal : b.toSpine.Signal a.mag
  boosted : b.toSpine.Boosted w
  wider : b.Wider a.mag
  quiet : b.quiet = Glide.quiet a.mag a.lane
  door : b.door = Glide.door a.mag a.lane
  off_main : a.lane = .main →
    Between Cap.limit (b.offR / unitOff a.mag) ∧ Between Cap.limit (b.offL / unitOff a.mag)
  off_disk : a.lane ≠ .main → b.offR = 0.004 ∧ b.offL = 0.004
  vacuum : b.toSpine.Vacuum (lambda a.mag)
  link : b.Link r
  pitch_raw : b.toSpine.PitchRaw w r.pitch
  metric_raw : RateZ r.gCart b.toSpine.tube (-w) w

class Early.Echo [Cap] [Early] : Prop where
  dawn : Echoed (.base .main) Early.annK Early.ann (annWidth .main)

end T.Glide

variable [Request] [Design] [Forecast] [Block] [Script]
open T.Glide

namespace Stage.Scenario

variable [Zoom] [Desk] [Desk.Compact] [Scenario]

abbrev belt : Belt := ⟨mag, lane⟩

open Classical in
def spineWidth : ℝ := if Desk.Late then 0 else annWidth lane

end Stage.Scenario

class T.Glide.Echo [T.Ridge] [Loop] [Cap] : Prop where
  holds [Zoom] [Desk] [Desk.Compact] [Scenario] :
    Echoed Scenario.belt Scenario.ann Scenario.point.env.ann Scenario.spineWidth

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
