module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.PoleContract
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Inverse
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastLow

/-!
# Polar kits

We combine the launch construction and the waist pulse.
In each era we get a kit in each cap for constructing the
pen. The pulse placed in the kit supplies an aperture switch:
a blend of the elementary and merged switches.
We also record requirements for painting.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Stage Silo Set ZoomCalc.Cart DSL
open scoped Matrix

variable [Request] [Design] [Forecast]

/-- For one cap at one snapshot. -/
structure Kit (A : Type) where
  year : Almanac A
  fan : Fan A
  /-- On normalized coordinates. -/
  pulse : V4 A → A

def color : Year.Color := ⟨0, c_pos (by decide)⟩

def cell : Year.Cell := ⟨Role.pole.rank,color⟩

def slot : Bool → ℕ
  | false => 0
  | true => 1

class Yard where
  kitRaw : Print → Ledger ℝ → Bool → Kit ℝ
  kitK [Zoom] : Hy Print → Ledger K → Bool → Kit K

section
variable [Zoom]

def kit [Yard] (y : Brochure) (b : Bool) (v : K) :=
  Yard.kitK y.print (y.ledger v) b

structure Kit.Link (k : Kit K) (r : Hy (Kit ℝ)) : Prop where
  year : k.year.Link r.year
  bay : k.fan.bay.Link r.fan.bay
  g : ZoomCalc.Models k.fan.g r.fan.g
  charge : k.fan.charge.Link r.fan.charge
  pulse : ZoomCalc.Models k.pulse r.pulse

/-- Pulse in each normalized shot chord. -/
structure PulseShape (p : V4 K → K) : Prop where
  range (c) : p c ∈ Icc 0 1
  lower {c} : c 3 ≤ -0.01 → p c = 0
  upper {c} : 0.01 ≤ c 3 → p c = 1
  mono (l : Launch K) : Monotone fun s => p (withLast l s)

/-- A slightly smaller cabin, with fixed margins. -/
def berth : Set (V4 K) :=
  {c | |c 1| ≤ 0.93 ∧ |c 2| ≤ 1.9 ∧ |c 3| ≤ 1.9}

def inTime (g g' : Geod.Background K) (t : K) : Prop :=
  ∀ x, 2 ≤ |x 3| → g' (x + ![t,0,0,0]) = g x

/-- Time-translation compatibility through the berth, including the pulse. -/
structure Repeat (k k' : Kit K) (dt : K) : Prop where
  launch {c} : c ∈ berth →
    k'.fan.table (fireLabel c + ![dt,0,0]) = k.fan.table (fireLabel c)
  pos {c} : c ∈ berth →
    k'.fan.Z (c + ![dt,0,0,0]) = k.fan.Z c + ![dt,0,0,0]
  pulse {c} : c ∈ berth →
    k'.pulse (c + ![dt,0,0,0]) = k.pulse c

def Fan.track (F : Fan K) (c : V4 K) := (F.Z c, F.V c, F.extras c)

variable [Block] [Grain] [Yard]

structure Unpacked (y : Brochure) (b : Bool) (v : K) (β w : ℝ)
    (k : Kit K) : Prop where
  year : k.year = y.slip.toAlmanac
  bay : k.fan.bay = cape y.hall b
  g : k.fan.g = y.nom v
  shape : PulseShape k.pulse
  temper : Lode.Temper k.fan.bay β
  fires {c} : c ∈ cabin → Lode.Fires k.fan β w c (k.fan.bay.param gloss c)
  chamber : Chamber k.fan
  lip : SizeLip (1/k.fan.bay.p^105) k.fan.track berth
  link {l : Hy (Ledger ℝ)} : (y.ledger v).Link l →
    k.Link (Yard.kitRaw y.print l b)

structure OnBoard (y : Brochure) (b : Bool) (β w : ℝ) : Prop where
  pack (v) : Unpacked y b v β w (kit y b v)
  dry : Lode.Dry (fun v => (kit y b v).fan.charge) w
  track :
    LiftsOn (fun c : K × V4 K => (kit y b c.1).fan.track c.2) {c | c.2 ∈ berth}
  pulse : Lifts (fun c : K × V4 K => (kit y b c.1).pulse c.2)
  drift (v v') {c} : c ∈ berth →
    size ((kit y b v').fan.track c - (kit y b v).fan.track c)
      ≤ y.hall.d ^ s 610 * min 1 |v'-v|
  echo {v v' dt} : inTime (y.nom v) (y.nom v') (bitSign b * dt) →
    Repeat (kit y b v) (kit y b v') dt

structure DriftYear (y z : Brochure) (b : Bool) : Prop where
  size_le (v) {c} : c ∈ berth →
    size ((kit z b v).fan.track c - (kit y b v).fan.track c)
      ≤ y.hall.d ^ s 610
  price (v) {c} : c ∈ berth →
    Price (y.slip.x * y.slip.page.v 210)
      ((kit z b v).fan.track c - (kit y b v).fan.track c)

end

section
variable [Block] [Aperture] [Vista] [Bell] [AlmanacTables] [Zoom] [Desk] [Calendar]

def spin : ℝ := Calendar.dw * T.sVal

def base (a : Stagebill) : ℝ := spin + a.w

end

section
variable [Block] [Grain] [Yard]
variable [Aperture] [Vista] [Bell] [Rider]

/-- Passing kits to the pen constructor. -/
class Cellar : Prop where
  board [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {a : Stagebill} :
    p.OK → a.OK p → ∀ b, OnBoard a.b b spin (base a)
  year [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {e : Ensemble} :
    p.OK → e.OK p → ∀ b, DriftYear e.y.b e.z.b b

end

/-! ## The painting requirements

Useful when constructing sleeves and comparing pens.
-/

section
variable [Zoom]

namespace Kit
variable (k : Kit K)

/-- Radial depths tested against their respective widths. -/
def deep (n : K) (c : V4 K) : Prop :=
  n * k.year.width.narrow ≤ k.fan.bay.h * (0.5 - c 1) ∧
  n * k.year.width.pole ≤ k.fan.bay.h * (0.5 + c 1)

/-- Squared chord radius in normalized labels. -/
def reach (c : V4 K) := (c 2)^2 + (c 3)^2

def coord (c : V4 K) := k.fan.bay.param gloss c

def bright (c : V4 K) : Prop :=
  k.deep 47 c ∧ |c 2| ≤ 0.410 ∧ reach c ≤ 0.661^2

/-- Painting, reported at normalized coordinate `c`. -/
structure PaintAt (f : Half K) (c : V4 K) (a : Coord K) : Prop where
  pos : |c 1| ≤ 0.6 → |c 2| ≤ 0.8 → |c 3| ≤ 0.8 → f.win.pos a = k.fan.guide.Z a
  edge : 0 < f.light a ∨ 0 < f.flag a ∨ (∃ i, 0 < f.haze i a) ∨ (∃ i, 0 < f.mark i a) →
    k.deep 42 c ∧ |c 2| ≤ 0.422 ∧ reach c ≤ 0.665^2
  fill : k.bright c → f.light a = 1 ∧ f.shine a.1 = 1 ∧ f.canvas a = 1 ∧ f.flag a = 1
  taper : 0 < f.shine a.1 → reach c ≤ 0.661^2 → f.canvas a = 1
  plus : 0 < f.plus a → k.pulse c < 1
  minus : 0 < f.minus a → 0 < k.pulse c

structure Painted (f : Half K) : Prop where
  guide : f.guide = k.fan.guide
  fringe : f.fringe = k.fan.fringe
  q : f.q = fun _ => matQ
  p : f.p = fun _ => matP
  atCoord (c) : k.PaintAt f c (k.coord c)

/-- Independence of most paint from trajectory (used in recovering tips).
Window positions agree globally in case of fan agreement through the
subcabin, as in the startup year. -/
structure SamePaint (k' : Kit K) (f g : Half K) : Prop where
  light : f.light = g.light
  shine : f.shine = g.shine
  flag : f.flag = g.flag
  canvas : f.canvas = g.canvas
  knit : f.knit = g.knit
  fine : f.fine = g.fine
  hinge {c} : k.pulse c = k'.pulse c → f.hinge (k.coord c) = g.hinge (k.coord c)
  pos : (∀ c ∈ berth, k.fan.guide.Z (k.coord c) = k'.fan.guide.Z (k'.coord c)) →
    f.win.pos = g.win.pos
end Kit

variable [Yard] [PiecerAll]

def deckOf (y : Brochure) (v : K) : Deck K :=
  (Piecer.piece .pole).deckK y.print (y.ledger v) color

structure OnDeck (y : Brochure) : Prop where
  painted (v b c) : (kit y b v).Painted ((deckOf y v).half c b)
  band (v c) : (deckOf y v).band c = fun _ => 1/10^100

def OnDeckPair (y z : Brochure) : Prop :=
  ∀ v w b c c', (kit y b v).SamePaint (kit z b w)
    ((deckOf y v).half c b) ((deckOf z w).half c' b)

end

variable [Block] [Yard] [PiecerAll] [Aperture] [Vista] [Bell] [Rider]

class Paint : Prop where
  colors : (Piecer.piece .pole).colors = {color}
  single [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {a : Stagebill} :
    p.OK → a.OK p → OnDeck a.b
  pair [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {a r : Stagebill} :
    p.OK → a.OK p → r.OK p → a.b.toTicket = r.b.toTicket → OnDeckPair a.b r.b

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole
