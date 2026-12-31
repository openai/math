module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Office
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Link
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Shade

/-!
# Using the pocket environment for cap shots

Our launching interface into the metric and annulus tools. See
`Environment`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Geod Silo T.Glide
open ZoomCalc.Cart (size)
open scoped Matrix

variable [Request] [Design] [Forecast] [Block]

section
variable [Zoom]

namespace Park
variable (p : Park)

/-- Longitude. -/
def longitude (z : K) := z * p.b.pocketUnit / 3

/-- A longitude deck period, in pocket units. -/
def Deck (z : K) := Turn (p.longitude z)

/-- An arbitrary mouth neighborhood, through sea depths. -/
structure Near (a : Site K) : Prop where
  sea : p.Sea a.u
  z : |p.m.z pen a| ≤ 100

/-- Quality of chart through sea depths. -/
structure Coast (south : Bool) (u : K4) : Prop where
  band : p.b.pocket u ∈ p.b.band
  tube : p.m.chart south u ∈ p.b.tube
  time : |p.m.chart south u 0| = |u 0| * (p.b.pocketUnit * p.b.red)
  space : size (Fin.tail (p.m.chart south u)) ≤ 5
  level : p.b.level (p.m.chart south u) = u 2
  hol : HolAt (p.m.chart south) u
  hol_level : HolAt p.b.level (p.m.chart south u)
  level_rate (v) : difZ p.b.level (p.m.chart south u) (difZ (p.m.chart south) u v) = v 2
  unit : (T.Glide.jac (p.m.chart south) u).det ≠ 0
  J : size (T.Glide.jac (p.m.chart south) u) ≤ p.M 602
  inv : size ((T.Glide.jac (p.m.chart south) u)⁻¹) ≤ p.M 602

/-- Sealed coast and deck structure for the occupied mouths. -/
structure Coastline : Prop where
  unit : p.b.pocketUnit ∈ Set.Icc (p.ε 602) (p.M 602)
  red : p.b.red ∈ Set.Icc 1 2
  sea (south) {u} : p.Sea u → p.Coast south u
  lip (south) {u v} : p.Sea u → p.Sea v →
    size (p.m.chart south u - p.m.chart south v) ≤ p.M 602 * size (u-v)
  d_lip (south) {u v} : p.Sea u → p.Sea v →
    size (T.Glide.jac (p.m.chart south) u - T.Glide.jac (p.m.chart south) v) ≤ p.M 602 * size (u-v)
  onto (south) {u} : p.Sea u → ∀ {x}, size (x - p.m.chart south u) ≤ p.ε 605 →
    ∃ v, p.m.chart south v = x ∧ size (v-u) ≤ p.M 602 * size (x - p.m.chart south u)
  shift (south) {u} : p.Sea u → ∀ {z}, p.Deck z →
    p.m.chart south (u + Pi.single 1 z) = p.m.chart south u
  only {a b} : p.Near a → p.Near b → p.m.point a = p.m.point b →
    a.gate = b.gate ∧ a.south = b.south ∧ ∃ z, p.Deck z ∧ a.u = b.u + Pi.single 1 z

end Park

namespace Ride
variable {p : Park} {i : Seat} (r : Ride p i)

/-- Shooting with the ordinary estimates and margins. -/
structure Safe (e : ℝ) : Prop extends r.Sails where
  start {b} : e/100 ≤ b → p.m.Start b i r.t
  ready {a} : p.Box a → ∀ {b}, e ≤ b → ∃ w, r.f.train.Ready b w a
  tube {a} : p.Box a → disc e (r.f.Z a) ⊆ p.b.tube
  speed {a} : p.Box a → p.ε 603 ≤ |r.f.train.heading a 0| ∧
      size (r.f.train.heading a) ≤ p.M 602
  branch {a} : p.Box a →
    let q := p.b.pocket (p.start i a.1)
    ((q 1, q 3), turn i.south (r.f.Z a)) ∈ p.b.branches

end Ride

variable [Desk] [Calendar]

namespace Ground
variable (p : Ground)

/-- Background for all analysis through one year. -/
structure Weather (g : Brochure) (w : ℝ) : Prop where
  coast : p.park.Coastline
  level {x} : x ∈ p.hall.ann.tube → Shade (fare w) x p.hall.ann.level
  charts {e} : fare w ≤ e → p.park.m.Charts e
  idle (i) : (p.idle i).Safe (fare w)
  safe (i v) : (p.ride g i v).Safe (fare w)
  joint (i v) {a} : p.park.Box a → ∀ {e}, fare w ≤ e →
    Guide.Joint e (fun u => (p.ride g i u).f.train) v a
  sway (i v w) {x} : p.park.Sea x →
    ((p.ride g i v).jet x).Diff ((p.ride g i w).jet x) (p.park.ε 643 * |v-w|)

end Ground
end

/-- Working pocket structure and shooting domain. -/
class Environment [Aperture] [Vista] [Bell] [Rider] : Prop where
  weather [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Ground} {j b w} :
    p.OK → Event p.toProvince j b w → p.Weather b w

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim
