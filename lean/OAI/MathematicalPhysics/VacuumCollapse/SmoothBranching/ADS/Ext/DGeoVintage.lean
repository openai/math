module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Raster
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsTide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Widget
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloCounterToll
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Slip.RSiloSlipYear

/-!
# Ordinary short-chord packets: layout and wiring

In the annular part (ADS dann), use the three inner tiers L/O/H of the
ordinary spectrum. L also hosts packets at the shallow lip. Thus four rows
of short-chord packets. Each row steers its range of depths, with chord
length, radial scale, pitch, angle grid and switch settings selected
accordingly. Each packet has two wings; in the main arena these are paired
under reversal.

Here is vocabulary and geometry recipe for one year of such packets.
* Row settings and numbers.
* `Vintage`: year input.
* `Wiring`: assurance on how the color palette is populated. Gives dense
  angular grids (and terminal sectors), sparsely striped into ribbons, the
  wings of the staves actually backed by short-chord geometry (`Coil`),
  and some exact agreements between these wings (or their cropped versions).
  Also the rendering of these staves in year data.

See elsewhere for geometry of the footprints and for applications,
e.g. reach and crossing properties.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc T.Glide DSL

namespace D.Geo

/-! ## Row settings -/

namespace Row
variable {R : Type} [Field R]

/-- Pitch coefficient. -/
def k : Row → R
  | lip | low => 0
  | out => 2
  | high => 1

variable [Request] [Design]

/-- Depth taper thresholds. Crop affects only H. -/
def taper (r : Row) (d : Dial R) (crop : Bool) : Taper R :=
  if r.tier = 0 then ⟨-0.2 * r.diam d, -0.1 * r.diam d⟩
  else if r = high ∧ crop = true then ⟨0.5e-9 * d.W, 0.9e-9 * d.W⟩
  else ⟨1e-20 * d.Ldiam, 2e-20 * d.Ldiam⟩

variable [Forecast] [Zoom]

/-- Cost exponent of length. -/
def fee (r : Row) (s : Slip) : ℝ :=
  match r with
  | lip => s.dialPrices.a / 2
  | low | out => s.dialPrices.δ
  | high => s.dialPrices.W / 2

/-- Cost exponent of taper depth. -/
def cut (r : Row) (s : Slip) (crop : Bool) : ℝ :=
  if r = high ∧ crop = false then 2 * low.fee s else 2 * r.fee s

theorem cut_eq {r : Row} {crop} (h : r = high → crop = true) (s : Slip) :
    r.cut s crop = 2 * r.fee s :=
  ite_eq_right (fun ⟨e,f⟩ => Bool.noConfusion ((h e).symm.trans f))

end Row

/-- Depth-independent spacing factor; grid step between one and two times
this many length units. -/
def fineness : ℝ := ((2:ℝ) ^ (8192 : ℕ))⁻¹

end D.Geo

variable [Request] [Design] [Forecast] [Zoom]

namespace Slip
open D.Geo

/-- Width fee for the bare annulus. -/
abbrev annulusFee (s : Slip) : ℝ := s.x / (s.page.v 245 : ℝ)^100

/-- Basic two-year frequency bookkeeping (lagged, or startup).
Less than a full calendar cut. -/
structure Sequence (s : Slip) : Prop where
  page : s.oldPage.Next s.page
  old_pos : 0 < s.old
  rate : s.x = s.old * s.oldPage.ratio

/-- Pattern for one of the ordinary rows. -/
def pattern (s : Slip) (b : Ann K) (r : Row) : Pattern :=
  ⟨b, s.dial, r.ℓ s.dial, s.annulusFee, s.dialPrices.χ, s.dialPrices.Δ, s.dialPrices.pi,
   r.fee s⟩

end Slip

namespace D.Geo

/-! ## Year inputs -/

structure Vintage where
  hall : Hall K
  slip : Slip
  hallRaw : Hy (Hall ℝ)
  yearRaw : Hy (Almanac ℝ)

namespace Vintage

variable (v : Vintage)

abbrev lane := v.hall.lane
abbrev ann := v.hall.ann
abbrev dial := v.slip.dial
abbrev pattern (r : Row) := v.slip.pattern v.ann r
abbrev cells := Geo.cells v.lane

/-- Criterion to issue the ordinary packet geometry in the first three
tiers. Just the hall and slip; no nominal-field data yet. -/
structure Fresh : Prop where
  seq : v.slip.Sequence
  regular : v.ann.Regular v.slip.annulusFee
  orient : v.ann.orient = if v.lane = .main then -1 else 1
  mz_int : IntK v.hall.mz
  mz_pos : 0 < v.hall.mz
  mz : Price (-v.slip.annulusFee) v.hall.mz
  leaflet : v.slip.leaflet.Good v.slip.year
  ann : v.ann.Link v.hallRaw.ann
  lane : Ev (v.hallRaw.lane = v.lane)
  mz_reads : Reads v.hall.mz v.hallRaw.mz
  dial : Reads v.dial v.yearRaw.dial
  raw : v.slip.leaflet.Link v.yearRaw.leaflet

abbrev stave [Widget] := Widget.staveK v.hallRaw v.yearRaw

abbrev flags [Widget] := Widget.flagsK v.hallRaw v.yearRaw

def Has (r : Row) (i : Year.Cell × Bool) : Prop :=
  i.1 ∈ v.cells ∧ row i.1 = r

end Vintage

/-! ## Year wiring -/

/-- The stave is built plain, i.e. untiled. -/
def couple {R : Type} [Field R] (f : Bool → Wing R) : Stave R :=
  ⟨false, 1/10, ⟨0,0⟩, f⟩

/-- Geometric backing of the ordinary wings. -/
structure Layout (v : Vintage) where
  comb : Row → Comb
  ribbon : Year.Cell → Bool → Ribbon K
  spindle : Bool → Year.Cell → Bool → Spindle K
  chord : Year.Cell → Bool → K → Chord K

namespace Layout

variable {v : Vintage} (l : Layout v)

def thread (a : Year.Cell) (e : Bool) : Thread K where
  ribbon := l.ribbon a e
  k := (row a).k
  roof := false
  scale := v.ann.pocketUnit
  mz := v.hall.mz
  ratio := v.slip.leaflet.ratio a
  mesh := (v.slip.leaflet.mesh a)⁻¹

def coil (crop : Bool) (a : Year.Cell) (e : Bool) : Coil :=
  ⟨v.pattern (row a), l.thread a e, (row a).taper v.dial crop, e, l.spindle crop a e, l.chord a e⟩

end Layout

namespace Vintage

/-- Predicate on ribbon layouts, for each row. -/
structure Grid (v : Vintage) (r : Row) (g : Comb) (p : Year.Cell → Bool → Ribbon K) : Prop
    extends Comb.Good g (v.pattern r) r.rung where
  v_bounds : let a := K.real fineness * r.ℓ v.dial; g.v ∈ Set.Icc a (2 * a)
  display : r.Present v.ann → g.Displays (v.pattern r) (v.Has r) Prod.snd (fun i => p i.1 i.2)
  mirror {a} : a ∈ v.cells → row a = r →
    v.lane = .main → p a false = p a true
  single {a} : a ∈ v.cells → row a = r →
    v.lane ≠ .main → ∀ y, ¬ (p a true).Center y
  apart {a a'} : a ∈ v.cells → row a = r → a' ∈ v.cells → row a' = r →
    ∀ {y z}, (p a false).Shows v.ann false y → (p a' true).Shows v.ann true z →
      1000 * r.ℓ v.dial ≤ |y - z|
  side {a} : a ∈ v.cells → row a = r → ∀ e {y}, (p a e).Center y →
    (p a e).side y = if r = .lip then g.side v.ann y else 0

end Vintage

variable [Widget]

/-- A year wired to actual staves from a layout, and rendered. -/
structure Wiring (v : Vintage) extends Layout v where
  fresh : v.Fresh
  grid (r) : v.Grid r (comb r) ribbon
  tuned (crop) {a} : a ∈ v.cells → ∀ e, (toLayout.coil crop a e).Tuned
  flip (crop) {a} : a ∈ v.cells → v.lane = .main → ∀ e,
    (toLayout.coil crop a e).Partners (toLayout.coil crop a (!e))
  switch (crop crop') {a} : a ∈ v.cells → ∀ e,
    (toLayout.coil crop a e).Partners (toLayout.coil crop' a e)
  same (crop crop') {a} : a ∈ v.cells → row a ≠ .high → spindle crop a = spindle crop' a
  stave (crop) {a} : a ∈ v.cells →
    v.stave crop a = couple (fun e => (toLayout.coil crop a e).wing)
  renders (crop) {a} : a ∈ v.cells →
    (v.stave crop a).Renders (Widget.stave v.hallRaw v.yearRaw crop a)

/-! ## Beacons

One use of the dense grid in row L: choose wings with an angular partition,
so even in a neighborhood we have coverage through shallow depths and
with a clean switch setting. -/

namespace Coil

/-- Full coverage of x. Further, points sampled via nearby labels
stay in a slightly reduced aperture and not too deep. -/
structure Highlight (c : Coil) (x : Vec K) : Prop where
  lamp : Lamp c.wing x
  full {u} : 0 < c.wing.chart.light u → c.wing.chart.pos u = x →
    c.wing.chart.light u = 1 ∧ c.wing.canvas u = 1 ∧ c.wing.shine u.1 = 1 ∧
    c.wing.hinge u = 1 ∧ c.crest u.1 ∈ Set.Icc 1e-4 0.0017
  hinge {u} : 0 < c.wing.chart.light u → c.wing.chart.pos u = x →
    ∀ v ∈ disc (3 * c.fee) u, c.wing.hinge v = 1
  nearby {u v} : 0 < c.wing.chart.light u → c.wing.chart.pos u = x →
    0 < c.wing.chart.light v → High (3 * c.fee) (v.1 - u.1) →
    c.b.level (c.wing.chart.pos v) ≤ 0.002 * c.diam ∧
    c.d.Admit c.b 246 (c.wing.chart.pos v)

end Coil

structure Buoys {v : Vintage} (b : Wiring v) (f : Year.Cell → Bool → K → K) : Prop where
  uniform (a e) : UniformZ v.slip.dialPrices.δ (f a e)
  turn (a e y) {t} : Turn t → f a e (y + v.ann.a * t) = f a e y
  range (a e y) : f a e y ∈ Set.Icc 0 1
  sum {y} : v.dial.Ap v.ann 250 y → ∑ a ∈ v.cells, ∑ e, f a e y = 1
  support {a e y} : f a e y ≠ 0 → a ∈ v.cells ∧ row a = .low ∧ v.dial.Ap v.ann 246 y
  highlight {a e y} : f a e y ≠ 0 →
    ∀ q : Vec K, |q 2| ≤ 1e-4 * v.dial.Ldiam →
    |q 3 - y| ≤ 0.0011 * Row.low.ℓ v.dial →
    (b.coil false a e).Highlight (v.ann.pocketChart q)

class Beacons : Prop where
  buoys : ∀ [Request] [Design] [Forecast] [Widget] [Zoom] {v : Vintage} (b : Wiring v),
    ∃ f, Buoys b f

end D.Geo

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
