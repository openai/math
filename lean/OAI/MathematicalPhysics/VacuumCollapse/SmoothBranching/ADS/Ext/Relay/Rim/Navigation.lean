module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Heng
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Environment

/-!
# Location and heading of cap shots

Some pocket geography for the cap slots; in particular we keep
track of placement of the courses in the arena. We compare also
over years, with high accuracy needed to diagnose encounters by
their yaw. See `Navigation`, used alongside `Environment`.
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

/-- Pocket displacement for a time shift and rotation (Cartesian parameters). -/
def Park.slideBy (p : Park) (e : Bool) (t z : K) : K4 :=
  ![Wing.sign e * t / (p.b.pocketUnit * p.b.red),
    Wing.sign e * z * 3 / p.b.pocketUnit, 0, 0]

namespace Ground
variable (p : Ground)

/-- Arena placement. -/
structure Location (X : K4) : Prop where
  radius : p.hall.R X ∈ Set.Icc 0.004 0.006
  off : p.hall.off X ≤ -1
  axial : |X 3| ≤ 0.01
  chart : ∃ q ∈ p.hall.ann.band, p.hall.ann.chart q = X ∧
    ∃ i, |q 3 - p.hall.ann.center i| ≤ p.hall.ann.door / 4

variable [Desk] [Calendar]

/-- Navigating in a given year. -/
structure Bearings (g : Brochure) : Prop where
  regular : p.hall.ann.Regular (Calendar.dw * s 650)
  level_lifts : Lifts p.hall.ann.level
  s : p.park.ε 603 ≤ p.hall.s
  h : p.park.ε 603 ≤ p.hall.h
  door : p.park.ε 603 ≤ p.hall.ann.a * p.hall.ann.door
  location {a} : p.park.Near a → p.Location (p.park.m.point a)
  slide (e t z) {u : K4} : |u 2| ≤ 2 * p.park.ε 603 →
    p.park.m.chart e (u + p.park.slideBy e t z) =
      AxK.shiftT t (AxK.rot z (p.park.m.chart e u))
  slide_jac (e t z) {u : K4} : |u 2| ≤ 2 * p.park.ε 603 →
    T.Glide.jac (p.park.m.chart e) (u + p.park.slideBy e t z) =
      AxK.rotM z * T.Glide.jac (p.park.m.chart e) u
  deck_jet (i v) {u} : p.park.Sea u → ∀ {z}, p.park.Deck z →
    (p.ride g i v).jet (u + Pi.single 1 z) = (p.ride g i v).jet u
  ray (i v) {a} : p.park.Box a →
    let r := p.ride g i v
    let x := r.f.Z a
    let h := r.f.train.heading a
    Heng.Frame p.hall.s x (g.nom v x) ∧ Heng.Ray (g.nom v x) h ∧
      Heng.peg x (g.nom v x) h = 3 * p.hall.ann.red * r.ratio a ∧
      0 < Wing.sign i.south * h 0

/-- Cost for consecutive years. -/
structure Passage (y z : Brochure) : Prop where
  nom (v x) : size (y.nom v x - z.nom v x) ≤ y.slip.dial.Δ ^ 5
  jet (i v) {u} : p.park.Sea u →
    ((p.ride y i v).jet u).Diff ((p.ride z i v).jet u) (y.slip.dial.Δ ^ 5)

end Ground
end

/-- Pocket geography when the arena and nominations meet the event tests. -/
class Navigation [Aperture] [Vista] [Bell] [Rider] : Prop where
  bearings [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Ground} {j b w} :
    p.OK → Event p.toProvince j b w → p.Bearings b
  passage [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Ground} {y z w u} :
    p.OK → Event p.toProvince 0 y w → Event p.toProvince 1 z u → Change y z →
    p.Passage y z

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim
