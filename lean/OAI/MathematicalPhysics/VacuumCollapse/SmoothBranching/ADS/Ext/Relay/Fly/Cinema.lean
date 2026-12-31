module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Flights

/-!
# Glider connectors: viewing coordinates

For the pencils of ADS rgeo near the gliders. We can view the nominal
pencils just as if they were stationary, for purposes of the geometry
of coverage etc. We get a single global change of positions (per
snapshot), sending the stationary arcs to actual ones. Think of
varying the very nearly identity map as playing a film.

This file is the interface. In particular we have

* exact identification on the arcs;
* a smooth, invertible, renderable map to actual positions;
* stationary coordinates (mouth sensors, projection);
* quantitative control and rigidity of the map.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Geod DSL T.Glide Ultra
open ZoomCalc.Cart (size)

/-- Positive margin sensors (for each leg), used around the marked level. -/
structure Sensor (A : Type) where
  edge : Leg → Vec4 A → A

/-- Map of positions. -/
structure LensMap (A : Type) where
  fwd : Vec4 A → Vec4 A
  rev : Vec4 A → Vec4 A

/-- Builder. -/
structure Camera where
  sensor [Zoom] : Hall K → Sensor K
  move [Zoom] : Hall K → Background K → LensMap K
  sensorRaw : Hall ℝ → Sensor ℝ
  moveRaw : ℝ → Hall ℝ → Background ℝ → LensMap ℝ

section
variable [Request] [Design] [Block] [Zoom] (h : Hall K)

/-! ## Stationary views -/

/-- Generous room for a view (relevant lifts). -/
def View.Span (v : View) : Prop :=
  |v.x| ≤ 2 * tip h ∧ 0 < v.margin h.ann

/-- Allowance for sensitivity to position. -/
def tax : K :=
  (h.d ^ s 616)⁻¹

/-- Sensor accuracy near the marked level; global Lipschitz. -/
structure Sensor.Good (s : Sensor K) : Prop where
  reads {v : View} : v.Span h → s.edge v.leg (v.cart h.ann) = v.margin h.ann
  finds {k x} : |h.level x| ≤ 2 * tip h → 0 < s.edge k x →
    ∃ v : View, v.Span h ∧ v.leg = k ∧ v.cart h.ann = x
  lip (k x y) : |s.edge k x - s.edge k y| ≤ tax h * size (x - y)

/-- Turning stationary shots into views. We prefer to write depth and
angle explicitly. -/
def Table.view (m : Model) (p : Table K) (e : Bool) (a : Coord K) : View :=
  let k := m.leg e
  let q := h.ann.unpocket (p.track h.ann e k.hinge a)
  ⟨k, ![q 0, q 1, level h.ann a.1, h.ann.a * (k.hinge + Wing.sign e * a.2)]⟩

section
variable (m : Model) (p : Table K) (e : Bool)
local notation "cast" => Table.view h m p e

/-- Time to the viewing angle. -/
def elapsed (v : View) : K :=
  (Wing.sign e : K) * (v.Y / h.ann.a - (m.leg e).hinge)

/-- Launch corresponding to a view. -/
def Table.entry (v : View) : Coord K :=
  let z := h.ann.a * (m.leg e).hinge
  let q := h.ann.pocket (v.bend h.ann z).q
  (![(Wing.sign e : K) * q 1 - p.shiftZ v.x, (Wing.sign e : K) * q 0 - p.shiftT v.x,
     -q 2], elapsed h m e v)

local notation "entry" => Table.entry h m p e

def relabel (e e' : Bool) (a : Coord K) : Coord K :=
  let r := (Wing.sign e : K) * Wing.sign e'
  (![r * a.1 0, r * a.1 1, a.1 2], r * a.2)

/-- Elementary circuit rules. -/
structure Circuit (dw : ℝ) : Prop where
  cast_entry {v} : View.Span h v → v.leg = m.leg e → cast (entry v) = v
  entry_cast {a} : (cast a).Span h → entry (cast a) = a
  bend {a} : (cast a).Span h → ∀ t,
    cast (a.1,t) = (cast a).bend h.ann (cast (a.1,t)).Y
  swap {e'} : m.leg e' = m.leg e → ∀ {a}, (cast a).Span h →
    p.view h m e' (relabel e e' a) = cast a
  deck {a b} : (cast a).Span h → (cast b).Span h →
    ((cast a).cart h.ann = (cast b).cart h.ann ↔
      a.1 2 = b.1 2 ∧ a.1 1 = b.1 1 ∧ a.2 = b.2 ∧ Turn (a.1 0 - b.1 0))
  lip {v v'} : View.Span h v → View.Span h v' → v.leg = m.leg e → v'.leg = m.leg e →
    size (entry v - entry v') ≤ tax h * size (v.q - v'.q)
  entry_hol {v} : View.Span h v → v.leg = m.leg e →
    Hol (fun q => entry ⟨m.leg e, q⟩) (disc (dw * s 625) v.q)

end

structure ViewRules : Prop where
  level {v} : View.Span h v → h.level (v.cart h.ann) = v.x
  uniq {u v} : View.Span h u → View.Span h v → u.cart h.ann = v.cart h.ann →
    u.leg = v.leg ∧ u.x = v.x ∧ u.Y = v.Y

/-! ## Film guarantees -/

variable (dw : ℝ)

/-- Nominal metric regularity with a cylinder of exact agreement. -/
structure Reel (w : ℝ) (g : Background K) : Prop extends Air h w g where
  fare : 100 * fare dw ≤ w
  center : ∃ r : K, 0 < r ∧ ∀ x, |h.level x| ≤ r → g x = h.ann.gCart x

/-- Viewing accuracy of a map. -/
structure Projects (g : Background K) (f : LensMap K) : Prop where
  left : Function.LeftInverse f.rev f.fwd
  right : Function.RightInverse f.rev f.fwd
  hol (x) : HolAt f.fwd x
  rev_hol (x) : HolAt f.rev x
  lip (x y) : size ((f.fwd x - x) - (f.fwd y - y)) ≤ h.d ^ s 630 * size (x - y)
  dif (x) {v} : size v ≤ 1 → size (difZ f.fwd x v - v) ≤ h.d ^ s 630
  near {x r} : |h.level x| < r → (∀ y, |h.level y| ≤ r → g y = h.ann.gCart y) → f.fwd x = x
  far {x} : 3 * tip h ≤ |h.level x| → f.fwd x = x
  shift (x) : size (f.fwd x - x) ≤ h.d ^ s 626 * |h.level x|
  level (x) : |h.level (f.fwd x) - h.level x| ≤ h.d ^ s 626 * |h.level x|

variable [Forecast] [T.Ridge] [Loop] [Cap] [FlightTheory]
def Table.of (m : Model) := FlightTheory.printer.tables h m

/-- Camera contract at one geometry. -/
structure Studio (c : Camera) : Prop where
  sensor : (c.sensor h).Good h
  sensor_link {r : Hy (Hall ℝ)} : Reads h.d r.d → h.ann.Link r.ann →
    ∀ k, Models ((c.sensor h).edge k) ((c.sensorRaw r).edge k)
  rules : ViewRules h
  circuit {w g} : Reel h dw w g → ∀ m e, Circuit h m (Table.of h m) e dw
  projects {w g} : Reel h dw w g → Projects h g (c.move h g)
  shadow {w g} : Reel h dw w g → ∀ m e a,
    let p := Table.of h m
    let v := p.view h m e a
    v.Good h → (c.move h g).fwd (v.cart h.ann) = (p.unit h e g).Z a
  compare {w g g' ε} : Reel h dw w g → Reel h dw w g' →
    Neighbor h g g' ε → ε ≤ h.d ^ s 645 →
    ∀ x, size ((c.move h g).fwd x - (c.move h g').fwd x) ≤ toll h * ε
  link {w g} : Reel h dw w g →
    ∀ {r : Hy (Hall ℝ)}, Reads h.d r.d → h.ann.Link r.ann →
      ∀ {g' : Hy (Background ℝ)}, Models g g' → ∀ {τ : Hy ℝ}, Fine w τ →
        let f := c.move h g
        let f' : Hy (LensMap ℝ) := c.moveRaw τ r g'
        Models f.fwd f'.fwd ∧ Models f.rev f'.rev
  joint {w} {g : K → Background K} :
    (∀ v, Reel h dw w (g v)) →
    (∀ x, FairZ w x (Function.uncurry g)) →
    ∀ x, HolAt (fun y : K × K4 => (c.move h (g y.1)).rev y.2) x

end

/-- A rendering camera. -/
class Cinema [Request] [Design] [Forecast] [Block] [T.Ridge] [Loop] [Cap]
    [FlightTheory] where
  camera : Camera
  threshold : ℝ
  pos : 0 < threshold
  plays : ∀ [Zoom] {h : Hall K} {dw : ℝ}, Station h dw threshold → Studio h dw camera

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly
