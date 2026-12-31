module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Coupon.RangeLease
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Heel.RangeFoot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastTake
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Zinc.FacetZinc

/-!
# Actor requests: moving pose pins, facet coupling

What we ask of individual regions, or "actors" (`Stamped`).
`Seal` indexes motion tests as charged to the actors.

* Moving an active label in its pose box should allow pulling back
  poses, with various arc credits including guards and phase.
* Clearance and variation conditions (`Polished`): invisible
  unless in certain belts; slow drift in the charged pose boxes;
  reading off the true depth and its normal where visible. Plus
  a stability condition where we can ask for downwind poses.

The local pose box may depend on the facet reply: motion must
respect even a dynamically very small retreat width.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wax

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

section

section

open ZoomCalc Room Room.Zones Room.CapStage Zinc

/-- One scale and kind of pose. Each is earned only under
certain circumstances, for certain waves (see below). -/
inductive Seal
  | cap
  | opening
  | porch
  | floor
  | wide
  | roost
  | upper
  | lower
deriving DecidableEq

namespace Seal

/-- Data governing what we want on this kind of pose. -/
def panel : Seal → Option Panel
  | cap | opening | porch | floor => none
  | wide | roost => some .wide
  | upper => some .upper
  | lower => some .lower

def exposed (i : Seal) : Bool := i.panel.isSome

def crop : Seal → Crop
  | floor | lower => .lower
  | _ => .full

def chooses (i : Seal) (r : Role) : Bool :=
  match i with
  | cap | opening => r == .bridge || r == .mate || r == .wall
  | porch | upper => r == .bridge || r == .mate || r == .wall || r == .pole
  | floor => r == .wall
  | wide => r == .bridge || r == .wall
  | roost => r == .bridge
  | lower => r == .wall || r == .pole

/-- At an exposed active point the actor has a genuine aperture reply. -/
def query [Zoom] (i : Seal) (x : Pin) : Query where
  rank := if i == floor then 8 else 9
  high := true
  wide := i.panel == some .wide
  base := false
  x := x

end Seal

variable [Request] [Design] [Forecast] [Block] [Grain] [Peaks] [Zoom]
variable (i : Seal) (c : Coupon) (μ : K)

namespace Seal

def earned : Prop :=
  match i with
  | cap | opening | porch => c.Fresh
  | floor => c.Lower ∧ c.y.slip.age = 0
  | wide | upper => c.Upper μ
  | roost => c.Upper μ ∧ c.pair
  | lower => c.Lower

def T : ℝ :=
  match i with
  | cap => Wage.polar
  | opening => Wage.dome
  | porch => s 302
  | floor => Wage.basement
  | wide | roost => Wage.wide c.dw
  | upper => Wage.upper c.dw c.z.slip
  | lower => Wage.lower c.dw c.y.slip

def frame : Zones.Frame :=
  ⟨c.y.hall.s, i.T c⟩

def grid : Heel.Grid :=
  if i == roost then .wind (i.frame c) ⟨Wage.palm c.dw c.y.slip, μ⟩
  else .pace (i.frame c)

def cost (X : Token) : ℝ :=
  if i.panel == some .wide && (X.role == .mate || X.role == .pole) then
    c.dw * s 272
  else (i.grid c μ).T

end Seal

variable [PiecerAll] [Iron]

local notation "p" => K.real Grain.p
local notation "ep" => K.real Grain.ep

namespace Seal

/-- Conservative location requirement. Active slots at these addresses
are asked to support motion. We tie the exposed addresses to an anchor
of the *first* day, even for actors of the second day. -/
def charge (x : Pin) : Prop :=
  let q := i.query x
  let h := c.y.hall
  belt 0.385 x.2 ∧
  match i with
  | cap | porch => hood p 0.625 x.2
  | opening => hood p 0.625 x.2 ∨
      Peaks.peakK (ray x.2 3) - h.R x.2 ≤ h.d ^ s 264
  | floor => Anchor c q ∧ hood p 0.615 x.2
  | wide | upper => Anchor c q ∧ Top h q
  | roost => Anchor c q ∧ Top h q ∧ x.2 ∈ Panel.crown h
  | lower => Anchor c q ∧ ¬Top h q ∧ hood p 0.60 x.2

/-- The actor-specific pose box around the pin of an active label.
For exposed poses this uses the reply at that pin only. -/
def goal (X : Token) (d : Bool) (x : Pin) : Set Pin :=
  let f := reply c X (i.query x)
  {y | (i.grid c μ).near x y ∧
    (i.exposed → High 0 ((f.D d y - f.D d x) / (|f.D d x| + f.E d x)))}

end Seal

open DSL Stave

def charts (f : K → Half K) : Heel.Charts :=
  fun v => (f v).wing.chart

/-- Actor's input to the motion and angle solvers. We use one
`Skid` throughout a wing, per seal. It need not see its path's
target pin. -/
structure Ride (X : Token) (d : Bool) (r : Gear) (short : Bool)
    (f : K → Half K) (skid : Heel.Skid) : Prop where
  ticket {e : Heel.Step} : Bright ((f e.1).haze short e.2) →
    i.charge c (Heel.pin (charts f) e) →
    Heel.Ticket (i.grid c μ) skid (charts f) e
      (i.goal c μ X d (Heel.pin (charts f) e))
  arc {e : Heel.Step} : Bright ((f e.1).haze short e.2) →
    i.charge c (Heel.pin (charts f) e) →
    Heel.rides (i.grid c μ) skid e
      (fun b => Hazy r (fun t => f (b t).1) short (fun t => (b t).2))
  tile {e : Heel.Step} : Bright ((f e.1).haze short e.2) →
    i.charge c (Heel.pin (charts f) e) →
    Heel.rides (i.grid c μ) skid e
      (fun b => Arc (fun t => (f (b t).1).fringe.tile (b t).2.1))
  fast : ∃ δ : ℝ, 0 < δ ∧ ∀ e : Heel.Step,
    Bright ((f e.1).light e.2) → i.charge c (Heel.pin (charts f) e) →
    Price 0 ((f e.1).shot.rate e.2) ∧ K.real δ ≤ (f e.1).shot.rate e.2

variable (X : Token) (P : Panel)

def stamp (r : Role) (top : Bool) (y : Slip) (e : K) : Prop :=
  if r == .mate || r == .pole then
    ExactPrice (if top then y.fee.narrow else y.fee.pole) e
  else
    Low y.fee.wide e ∧ (top → Price y.fee.past e)

def glimpse (d : Bool) (x : Pin) : Glimpse K :=
  (sleeve c X d x.1).panel P

def eye (d : Bool) (x : Pin) : K := (glimpse c X P d x).eye x.2

/-- Even away from anchors, relevant parts of this sleeve must lie in a belt. -/
structure Lid : Prop where
  eye (P d x) : 0.3 ≤ eye c X P d x →
    |radius x.2 - 3| ≤ 0.27 ∧
    (P = .lower → hood p 0.35 x.2 ∧ 0.116 - 0.60 * ep ≤ c.y.hall.R x.2)
  pole : X.role = .pole → ∀ d x,
    -60 ≤ value c X d false x → hood p 0.67 x.2

def drate (D : Pin → K) (x : Pin) (v : Loc K) : K :=
  difZ (fun y => D (x.1,y)) x.2 v

/-- On a charged pose box for panel P, compatibility of the reply with
the glimpse; width stamps; angular estimates. -/
structure Gleam (x : Pin) (f : Reply) : Prop where
  crown : x.2 ∈ Panel.crown c.y.hall → X.role = .bridge
  stamps (d) : stamp X.role P.top (c.day d).slip (f.E d x)
  ride (d y) : (i.grid c μ).near x y →
    High (i.cost c μ X) (f.D d y - f.D d x) ∧
    High 0 ((f.E d y - f.E d x) / f.E d x) ∧
    High 0 (eye c X P d y - eye c X P d x)
  patch : f.tag = some P → ∀ d,
    Hol (f.D d) {y | (i.grid c μ).near x y} ∧
    Hol (f.E d) {y | (i.grid c μ).near x y}
  light : f.tag = some P → ∀ d, |f.D d x| ≤ c.y.hall.d ^ s 271 →
    eye c X P d x = 1
  depth (d y) : (i.grid c μ).near x y → 0.3 ≤ eye c X P d y →
    f.tag = some P ∧
    (glimpse c X P d y).depth y.2 = f.D d y ∧
    (glimpse c X P d y).retreat y.2 = f.E d y
  normal (d) : 0.3 ≤ eye c X P d x →
    ∀ j, (glimpse c X P d x).normal x.2 j =
        drate (f.D d) x (Pi.single j 1) / drate (f.D d) x (ray x.2) ∧
      |(glimpse c X P d x).normal x.2 j - ray x.2 j| ≤ 1 / 10^18
  dawn : P.top → c.y.slip.age = 0 → c.pair = false →
    ∀ y : Pin, y.1 = x.1 → High (s 295) (y.2 - x.2) →
    High (s 295) (c.y.hall.R y.2 - c.y.hall.R x.2) →
    High (s 295) (f.D false y - f.D false x) ∧
    High 0 ((f.E false y - f.E false x) / f.E false x)

/-- Extra downwind visibility condition. -/
def roostReady (d : Bool) (x : Pin) : Prop :=
  Seal.wide.charge c x ∧ Due c (Seal.wide.query x) X ∧ (Iron.get c X).flag d x ∧
    Peaks.peakK (ray x.2 3) - c.y.hall.R x.2 ≤ c.y.hall.d ^ s 271.7

structure Polished : Prop where
  lid : Lid c X
  gleam (i : Seal) : i.earned c μ → ∀ P, i.panel = some P →
    ∀ x, i.charge c x → Due c (i.query x) X →
      Gleam i c μ X P x (reply c X (i.query x))
  downwind : Seal.roost.earned c μ → X.role = .bridge →
    ∀ w, Zinc.Step c X w → w.swing →
    (∀ t ∈ Set.Icc 0 w.length, roostReady c X w.day (w.v, w.run t)) →
    w.run w.length ∈ Panel.crown c.y.hall → w.run 0 ∈ Panel.crown c.y.hall

end

open ZoomCalc Zinc
variable [Request] [Design] [Forecast] [Block] [Grain] [Peaks]
variable [PiecerAll] [Iron] [Aperture] [Silo.Vista] [Bell] [Rider]

/-- Actor requests for one role. -/
structure Issues [AlmanacTables] [Zoom] [Desk] [Calendar]
    (g : Ensemble) (r : Role) : Prop where
  polish {X : Token} : X.role = r → X.Valid → Polished g.coupon Calendar.slow X
  ride (i : Seal) (d : Bool) (a : Take) (t : Toll) :
    i.earned g.coupon Calendar.slow → i.chooses r →
    a.role = r → t.cap = 0 → a.At (g.day d) t → a.crop = i.crop →
    ∀ e, ∃ skid : Heel.Skid,
      Ride i g.coupon Calendar.slow (token a.role a.color e) d (a.gear t) a.short
        (a.half e) skid

abbrev Contract (r : Role) : Prop :=
  ∀ [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {g : Ensemble},
    p.OK → g.OK p → Issues g r

class BridgeStamp : Prop where
  issues : Contract .bridge

class MateStamp : Prop where
  issues : Contract .mate

class WallStamp : Prop where
  issues : Contract .wall

class PoleStamp : Prop where
  issues : Contract .pole

/-- Bundle of pose-pin credits. -/
class Stamped : Prop where
  issues {r : Role} : 6 ≤ r.rank → Contract r

theorem stamped [BridgeStamp] [MateStamp] [WallStamp] [PoleStamp] : Stamped where
  issues {r} h := by
    cases r with
    | rim | fly | arc => exact absurd h (by decide)
    | bridge => exact BridgeStamp.issues
    | mate => exact MateStamp.issues
    | wall => exact WallStamp.issues
    | pole => exact PoleStamp.issues

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Wax.stamped

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wax
