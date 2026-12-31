module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Frame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Shape
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DGeoDial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorJSysTable

/-!
# Material for the annular packets

Calendar, chords, phases. See ADS `dann` and F.D. Data and basic formulas.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide

/-! ## Fields and sheets -/

section
variable [Zoom]

structure FieldData where
  /-- Calendar stretch factor: calendar steps in units of stretch times δ². -/
  stretch : K
  /-- Another infinite number for masks in the optical stencil. -/
  hush : K
  lamp : Lamp
  lens : K → Glass

end

section
variable [Request] [Design] [Forecast]

set_option genInjectivity true in
inductive Purpose (m : Menu)
  | cut
  | star (d : Date m)
  | loom (d : Date m)
  deriving Fintype, DecidableEq

def Job.purpose {m : Menu} : Job m → Purpose m
  | .cut _ => .cut
  | .star d _ => .star d
  | .loom d => .loom d

variable [Zoom]

/-- Primitive setting. -/
structure Book where
  yr : Slip
  ann : Ann K
  w : ℝ
  mz : K
  lam : K

abbrev Book.page (b : Book) := b.yr.page
abbrev Book.f (b : Book) := b.yr.f
abbrev Book.d (b : Book) := b.f * db b.page
abbrev Book.i (b : Book) (k : ℕ) := b.f * Rung.interm b.page k
abbrev Book.dial (b : Book) := b.yr.nextDial
abbrev Book.δ (b : Book) := b.dial.δ

/-- Calendar cell table. Several jobs can be scheduled in the same cell.
Each has its own slot on the pulse clock; it is also assigned a local
number (lane) used to recognize its labels. -/
structure Sheet (m : Menu) where
  Cell : Tablet
  purpose : Cell → Purpose m
  y : Cell → K
  rho : Cell → K
  /-- Whether job scheduled. -/
  works : Cell → Job m → Prop
  lane : Cell → Job m → K
  pulse : Cell → Job m → K

/-- Calendar coordinate at pocket depth `x`. -/
def FieldData.day (a : FieldData) (b : Book) (x : K) : K :=
  Rung.steps b.page + 2 - x / (a.stretch * b.δ^2)

def FieldData.depth (a : FieldData) (b : Book) (day : K) : K :=
  (Rung.steps b.page + 2 - day) * (a.stretch * b.δ^2)

variable (m : Menu)

/-- Chord and digit-wise phase data. Phase in radians.

`pilot` is a leading weight obeying homogeneous momentum rules.
`level` gives the actual weight relative to a frequency assigned by date.
`curve` is the chirp expansion common to all the digits.
`shearA` and `shearX` are corrections for axial payments and rounding;
`extra` and `tick` give an additional constant and frequency on the clock cover. -/
structure Line where
  vZ : K
  vX : K
  pilot : K
  curve : ℕ → Glass.XS K
  level : Chit m K
  shearA : Chit m K
  shearX : Chit m K
  extra : Chit m K
  tick : Chit m K

/-- Meetings and lines in one cell. -/
structure Turf where
  x : Node m → K
  s : Node m → K
  sing : Ray m → Line m

/-- All data of the physical placement. -/
structure Atlas (b : Book) extends FieldData, Sheet b.page where
  roll : Cell → Turf b.page

variable {m}

def Line.cost (l : Line m) := (l.vZ ^ 2 + l.vX ^ 2)/2

def Line.momentum (l : Line m) : KV 4 :=
  ![1, -l.vZ, -l.vX, l.cost]

def Line.ruling (l : Line m) : KV 4 :=
  ![l.cost, l.vZ, l.vX, 1]

def Turf.bias (t : Turf m) (r : Ray m) : K :=
  t.x r.node - (t.sing r).vX * t.s r.node

namespace Atlas
variable {b : Book} (a : Atlas b)

abbrev line (c : a.Cell) := (a.roll c).sing
abbrev x (c : a.Cell) := (a.roll c).x
abbrev s (c : a.Cell) := (a.roll c).s
abbrev bias (c : a.Cell) := (a.roll c).bias
abbrev lensAt (c : a.Cell) := a.lens (a.y c)

/-- Calendar day of a physical point in pocket coordinates. -/
def day (p : KV 4) := a.toFieldData.day b (p 2)

/-- Depth at calendar day. -/
def depth := a.toFieldData.depth b

lemma depth_eq (r : K) :
    a.depth r = (Rung.steps b.page + 2 - r) * (a.stretch * b.δ^2) := rfl

/-- Penrose spatial intercept, with origin at the line. -/
def intercept (c : a.Cell) (r : Ray b.page) (q : KV 4) : K :=
  q 2 - (a.line c r).vX * q 3 - a.bias c r

end Atlas

end

/-! ## Phase formulas -/

section
variable [Request] [Design]

/-- Through this order we keep chirp terms. -/
abbrev height : ℕ := 10 * Rung.freq

end

section
variable [Request] [Design] [Forecast] [Zoom]

def FieldData.base (a : FieldData) := a.lamp.D⁻¹ ^ Rung.freq

def Book.boost (b : Book) (d : Date b.page) : K :=
  mon (-((↑(d : ℕ) : ℝ) + 1) * b.i 16)

variable {m : Menu}

namespace Line
variable (l : Line m)

def shearS : Chit m K :=
  fun i => - l.cost * l.shearA i - l.vX * l.shearX i

/-- Chirp polynomial; by convention the zeroth-order momentum is not included. -/
def chirp (τ : K) : Glass.XS K :=
  ∑ k ∈ Finset.range height, (τ ^ (k+1)) • l.curve (k+1)

open scoped Matrix

def pattern (τ : K) (q : KV 4) : K :=
  l.momentum ⬝ᵥ q + MvPolynomial.eval (Glass.xs q) (l.chirp τ)

/-- Digit-wise phase. Here `ω` is the packet's frequency unit; `u` is time on
the clock cover; `q` are corresponding Penrose coordinates. -/
def notes (τ ω u : K) (q : KV 4) : Chit m K :=
  fun i => l.extra i + l.tick i * u +
    ω * l.level i * l.pattern τ q +
    τ^13 * (l.shearA i * q 0 + l.shearX i * q 2 + l.shearS i * q 3)

end Line

namespace Atlas
variable {b : Book} (a : Atlas b)

/-- Frequency unit at one packet. -/
def freq (n : Node b.page) : K :=
  a.base * b.boost n.date

/-- Clock coordinate at which this pocket point is given to the phase unchanged.
The aperture convention uses ξ close to `pulse`. -/
def reference (c : a.Cell) (j : Job b.page) (p : KV 4) : K :=
  a.pulse c j + a.lamp.χ p - a.lamp.χ (Glass.center (a.y c))

def time (c : a.Cell) (j : Job b.page) (ξ : K) (p : KV 4) : K :=
  (a.reference c j p - ξ) / a.lamp.M

/-- Remove the time on the clock cover, and convert to Penrose coordinates. -/
def unroll (c : a.Cell) (j : Job b.page) (ξ : K) (p : KV 4) : KV 4 :=
  (a.lensAt c).back (slide (-a.time c j ξ p) 0 p)

/-- Digit-wise phase evaluated at clock coordinate ξ and pocket point p.
Use a lift of ξ close to the pulse of this job. -/
def notes (c : a.Cell) (r : Ray b.page) (ξ : K) (p : KV 4) :=
  (a.line c r).notes a.lamp.τ (a.freq r.node)
    (a.time c r.node.job ξ p) (a.unroll c r.node.job ξ p)

open scoped Matrix

/-- Phase of a leg. -/
def note (c : a.Cell) (r : Ray b.page) (x : Chit b.page K) (ξ : K) (p : KV 4) : K :=
  x ⬝ᵥ a.notes c r ξ p

/-- Simple common phase with axial frequency ℓ. -/
def bar (c : a.Cell) (j : Job b.page) (ℓ : K) (ξ : K) (p : KV 4) : K :=
  a.lamp.τ^13 * (a.lensAt c).tc.frequency b.ann ℓ * a.unroll c j ξ p 0

/-- Additive phase. Used for the hard key after normalizing it. -/
def theme (c : a.Cell) (y : Slate b.page K) (ξ : K) (p : KV 4) : K :=
  ∑ r, a.note c r (y r) ξ p

/-- Axial frequency in computational longitude, digit-wise. -/
def coins (c : a.Cell) (r : Ray b.page) : Chit b.page K :=
  let l := a.line c r
  fun i =>
    (a.freq r.node * l.level i * (1 - a.lamp.τ^3*l.vZ) / a.lamp.τ^13 + l.shearA i)
      / (a.lensAt c).tc.frequency b.ann 1

def coin (c : a.Cell) (r : Ray b.page) (x : Chit b.page K) : K :=
  x ⬝ᵥ a.coins c r

/-- Weight of a leg. -/
def weight (c : a.Cell) (r : Ray b.page) (x : Chit b.page K) : K :=
  x ⬝ᵥ (a.line c r).level

/-- Blade: model momentum of a packet combination, using common units. -/
def blade (c : a.Cell) (y : Slate b.page K) : KV 4 :=
  ∑ r, (b.boost r.node.date * a.weight c r (y r)) • (a.line c r).momentum

end Atlas
end

/-! ## Lifting on the cell table -/

section
variable [Request] [Design]

instance : Reps Dot Dot := .standard _
instance : StandardZ Dot := .ofStandard _
instance : DiscreteZ Dot := .standard
instance [Zoom] : Tabular Dot := .finite

variable [Forecast] (m : Menu)

instance : Reps (Purpose m) (Purpose m) := .standard _
instance : StandardZ (Purpose m) := .ofStandard _
instance : DiscreteZ (Purpose m) := .standard
instance [Zoom] : Tabular (Purpose m) := .finite

instance : Reps (Job m) (Job m) := .standard _
instance : StandardZ (Job m) := .ofStandard _
instance : DiscreteZ (Job m) := .standard
instance [Zoom] : Tabular (Job m) := .finite

instance : Reps (Node m) (Node m) := .standard _
instance : StandardZ (Node m) := .ofStandard _
instance : DiscreteZ (Node m) := .standard
instance [Zoom] : Tabular (Node m) := .finite

instance : Reps (Ray m) (Ray m) := .standard _
instance : StandardZ (Ray m) := .ofStandard _
instance : DiscreteZ (Ray m) := .standard
instance [Zoom] : Tabular (Ray m) := .finite

instance : Reps (Ask m) (Ask m) := .standard _
instance : StandardZ (Ask m) := .ofStandard _
instance : DiscreteZ (Ask m) := .standard
instance [Zoom] : Tabular (Ask m) := .finite

variable [Zoom] {m}

/-- Readability of the sheet data. -/
structure Sheet.Readable (a : Sheet m) : Prop where
  purpose : Lifts a.purpose
  y : Lifts a.y
  rho : Lifts a.rho
  works : Lifts a.works
  lane : Lifts a.lane
  pulse : Lifts a.pulse

structure Atlas.Readable {b : Book} (a : Atlas b) : Prop extends a.toSheet.Readable where
  x : Lifts a.x
  s : Lifts a.s
  vZ : Lifts fun c r => (a.line c r).vZ
  vX : Lifts fun c r => (a.line c r).vX
  pilot : Lifts fun c r => (a.line c r).pilot
  level : Lifts fun c r => (a.line c r).level
  shearA : Lifts fun c r => (a.line c r).shearA
  shearX : Lifts fun c r => (a.line c r).shearX
  extra : Lifts fun c r => (a.line c r).extra
  tick : Lifts fun c r => (a.line c r).tick
  curve (k v) : Lifts fun c r => ((a.line c r).curve k).coeff v

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place
