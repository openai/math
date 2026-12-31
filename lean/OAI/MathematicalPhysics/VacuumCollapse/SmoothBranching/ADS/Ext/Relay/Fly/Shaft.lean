module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Cellar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Wheel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastSparkCriteria

/-!
# Glider connectors: bare pencils

See ADS rgeo. This is the optical core of the A layer, before even
putting in the apertures. The interface here covers:

* builders at the raw and zoom levels;
* strips, surveys of a single pen;
* optical estimates;
* assembly contracts for this stage of the construction.

Notably we'll quantify *sharp* motions by plain Lipschitz estimates
on the Lens computations in stationary water. Even agreement with
the stationary metric over a very narrow collar suffices; we only
need each sample in a comparison to sit in its own collar.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc DSL Geod Stage Silo Stave Strip T.Glide
open ZoomCalc.Cart (size)
open scoped Matrix

/-! ## Speedometer -/

variable [Request] [Design] [Forecast] [Block]

section
variable [Zoom]

/-- On a post at depth c, units for tile-angle estimates. -/
def slack (b : Brochure) (c : K) : K := c * b.slip.dial.Δ ^ 4

/-- A loose bound on resolution costs for the optics itself. -/
def allowance (h : Hall K) : K := (h.d ^ s 610)⁻¹

/-- The readings in small groups; we use `size` throughout. -/
def calibration (f : Lens.Shot K) (a : Coord K) :=
  (f.gain a, f.tilt a, f.rate a, f.charge a)

def imprint (f : Lens.Shot K) (a : Coord K) :=
  (f.opt 0 a 0, f.ratio a, (f.core a).det)

def gram (f : Lens.Shot K) (a : Coord K) :=
  (f.screen 0 a, difZ (f.screen 0) a (0,1))

def pointers (f : Lens.Shot K) (a : Coord K) :=
  (f.gradient a, f.dir a, f.head 0 a)

def openings (f : Lens.Shot K) (a : Coord K) (σ : K) :=
  (f.separation a * σ ^ 2, f.norm a / σ ^ 2)

/-- Numeric tolerances on the shot at the center. -/
structure Resolution (f : Lens.Shot K) (a : Coord K) (σ B : K) : Prop where
  calibration : size (calibration f a) ≤ B
  imprint : size (imprint f a) ≤ B
  gram : size (gram f a) ≤ B
  pointers : size (pointers f a) ≤ B
  gain : Between B (f.gain a)
  time : Between B |f.time a|
  rate : Between B (f.rate a)
  charge : Between B (f.charge a)
  opt : Between B |f.opt 0 a 0|
  ratio : Between B (f.ratio a)
  core : Between B |(f.core a).det|
  screen : Between B (f.screen 0 a).det
  diagonal : Between B (f.screen 0 a 0 0)
  separation : Between B (f.separation a * σ ^ 2)
  norm : Between B (f.norm a / σ ^ 2)

/-- Comparison across two samples, in stationary water. -/
structure Tracks (f : Lens.Shot K) (a : Coord K) (g : Lens.Shot K) (c : Coord K)
    (σ R : K) : Prop where
  calibration : size (calibration f a - calibration g c) ≤ R
  imprint : size (imprint f a - imprint g c) ≤ R
  gram : size (gram f a - gram g c) ≤ R
  pointers : size (pointers f a - pointers g c) ≤ R
  openings : size (openings f a σ - openings g c σ) ≤ R

end

/-! ## The spindle -/

/-- Parameters persistent on a shape. In particular both chirp
settings are entirely independent of both labels and snapshots. -/
structure Knobs (A : Type) where
  port : A
  q : Mat2 A
  p : Mat2 A
  stitch : Matrix (Fin 3) (Fin 3) A

/-- Builder of bare pencils. -/
class Spindle [Request] [Design] [Forecast] [Block] where
  wheelRaw : Print → Wheel ℝ
  gainRaw : Print → Crop → Year.Color → ℝ → ℝ
  bareRaw : Print → Ledger ℝ → Crop → Year.Color → Bool → Half ℝ
  wheel [Zoom] : Hy Print → Wheel K
  speed [Zoom] : Hy Print → Crop → Year.Color → K → K
  knob [Zoom] : Hy Print → Year.Color → Knobs K
  bare [Zoom] : Hy Print → Ledger K → Crop → Year.Color → Bool → Half K

variable [Spindle]

section
variable [Zoom]

def wheel (b : Brochure) := Spindle.wheel b.print
def tape (b : Brochure) := (wheel b).tape
def knobs (b : Brochure) := Spindle.knob b.print

def spindleBare (a : Take) (e : Bool) (v : K) :=
  Spindle.bare a.b.print (a.b.ledger v) a.crop a.color e

def spindleGain (a : Take) := Spindle.speed a.b.print a.crop a.color
def spindleKnobs (a : Take) := knobs a.b a.color

def spindleGear (a : Take) (t : Toll) :=
  t.gear a.b.slip.year a.b.slip.leaflet a.cell (spindleKnobs a).port true

def spindleGuard (a : Take) (r : K) : K → K → Prop :=
  (tape a.b a.crop).Guard r (shade a.color)

/-- Working region including margins. -/
structure Engaged (a : Take) (p : Coord K) (c : K) : Prop where
  post : spindleGuard a 45 (level a.b.hall.ann p.1) c
  lap : |spindleGain a (level a.b.hall.ann p.1) * p.2| ≤ range a.b.hall (model a.color)

end

variable [T.Ridge] [Loop] [Cap] [FlightTheory]
section
variable [Zoom] (a : Take)

def spindleTable := Table.of a.b.hall (model a.color)

local notation "b" => a.b

local notation "H" => a.b.hall
local notation "W" => Fly.wheel a.b
local notation "T₀" => Fly.tape a.b a.crop
local notation "Δ" => a.b.slip.dial.Δ

def spindleGuide (e : Bool) (v : K) :=
  (spindleTable a).guide (H).ann ((b).nom v) e (spindleGain a)

/-- Formulas and geometry independent of the fee test. -/
structure Cut : Prop where
  shelves : (W).Shelves H (b).slip.dial
  phase : ((W).ink a.color).Ready T₀ (shade a.color) (Δ ^ 4) (slope (H).ann)
  periods {c} : (T₀).post (shade a.color) c → (T₀).duty (shade a.color) c →
    (W).Periodic a.color c a.tau a.ratio
  gain : spindleGain a = (W).gain (H).ann (spindleTable a) a.crop a.color
  speed {x c p} : spindleGuard a 45 x c → Low p c →
    Hol (spindleGain a) (disc (p + 16 * (b).slip.dialPrices.Δ) x)
  range (x) : spindleGain a x ∈ Set.Icc 0.99 1.01
  bare (e v) : (spindleBare a e v).bare = spindleBare a e v
  tau (e v) : (spindleBare a e v).tau = a.tau
  port (e v) : (spindleBare a e v).port = (spindleKnobs a).port
  guide (e v) : (spindleBare a e v).guide = spindleGuide a e v
  fringe (e v) : (spindleBare a e v).fringe = (W).fringe (H).ann a.crop a.color
  q (e v l) : (spindleBare a e v).q l = (spindleKnobs a).q
  p (e v l) : (spindleBare a e v).p l = (spindleKnobs a).p
  knit (e v l) : (spindleBare a e v).knit l = (spindleKnobs a).stitch *ᵥ l
  fine (e v) : (spindleBare a e v).fine = 0
  mesh (u) : (∀ i, Turn (u i)) → ∀ i, IntK (((spindleKnobs a).stitch *ᵥ u) i)
  ride {c} {z} : Engaged a z c → ∀ e v,
    (spindleBare a e v).win.pos z =
      ((spindleTable a).unit H e ((b).nom v)).Z (scaleTime H (spindleGain a) z)

/-- Rendering the ingredients for the half. -/
structure Opened : Prop where
  tapes : (W).Tapes (Spindle.wheelRaw (b).print)
  gain : Models (spindleGain a) (Spindle.gainRaw (b).print a.crop a.color)
  bare {v} {r : Hy (Ledger ℝ)} : ((b).ledger v).Link r → ∀ e,
    (spindleBare a e v).BareRender (Spindle.bareRaw (b).print r a.crop a.color e)

local notation "G" => spindleGear a

/-- Passing the individual half tests. -/
structure Spins (t : Toll) : Prop where
  width : UniformZ (bid (G t) / 10^10) (spindleGain a)
  platform (e) : Half.Platform (G t) (spindleBare a e)
  fit (e v) : (spindleBare a e v).BaseFit (G t)
  grid (e v l) : (spindleBare a e v).Grid (G t) l
  thread (e v l) : Half.Thread (G t) (spindleBare a e) v l
  seat (e v) {z c} : Engaged a z c → (spindleBare a e v).Seat (G t) z
  atSeat (e v) {z c} : Engaged a z c → Half.AtSeat (G t) (spindleBare a e) v z

/-! ## Optical estimates -/

def frequency (p : Coord K) := spindleGain a (level (H).ann p.1)

def ray (e : Bool) (v : K) (p : Coord K) :=
  ((spindleTable a).unit H e ((b).nom v)).ride (scaleTime H (spindleGain a) p)

local notation "f" => spindleBare a

/-- The speedometer for bare pencils. -/
structure Dialed : Prop where
  clock (e v) {z c} : Engaged a z c →
    Resolution (f e v).shot z (slack b c) (allowance H)
  head (e v) {z c} : Engaged a z c →
    (f e v).shot.head 0 z = frequency a z • Geod.vel ((b).nom v) (ray a e v z)
  gradient (e v) {z c} : Engaged a z c →
    size ((f e v).fringe.tilt z.1 • (f e v).shot.gradient z -
      frequency a z • (ray a e v z).2) ≤ allowance H * slack b c
  torque : ∃ r, 0 ≤ r ∧ r ≤ (b).slip.dialPrices.Δ ∧ ∀ e v, ∀ {z c}, Engaged a z c →
    ExactPrice r ((f e v).shot.rate z)
  sharp (e) {v v' z z' c} : Engaged a z c → Engaged a z' c →
    Still H ((b).nom v) z.1 → Still H ((b).nom v') z'.1 →
    Tracks (f e v).shot z (f e v').shot z' (slack b c)
      (allowance H * (size (z-z') + |frequency a z - frequency a z'|))
end

/-! ## Contract -/

variable [Aperture] [Vista] [Bell] [Rider]

section
variable [AlmanacTables] [Zoom] [Desk] [Calendar]

structure Loaded (a : Take) (s : Stagebill) : Prop where
  stage : a.b = s.b
  role : a.role = .fly
  color : a.color ∈ colors

structure Spun (a : Take) (s : Stagebill) : Prop where
  cut : Cut a
  render : Opened a
  spins {t} : Roomy t s.i a.b.slip s.w a.crop Role.fly.rank → Spins a t
  dialed : Dialed a
end

/-- Building bare pencils for the relay. -/
class Shuttle : Prop where
  pencils [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {s : Stagebill}
    {a : Take} :
    p.OK → s.OK p → Loaded a s → Spun a s

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly
