module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Act.Verdict
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkKit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsTide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Annual
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Still

/-!
# Geometry checks for the pass planner

Beyond getting the era and its geometry approved for the wave packet
solver, we have to license a sequence of activations. Here's the
geometric contribution for this: besides the same ingredients we're
using for the geometry checks, there's incidence planning. See ADS
breact; in particular, the compatibility of the through-sets for the
*current* era with the motion on the *next* era is handled by enlarging
to a second, rounder footprint (`envelope`) which is stable under this
motion also, and doesn't cost much compared to using the first footprint.

`Cover` promises that in the actual geometry of an exterior WKB step
one can plan the activation, in the sense of `Act`, with further
display and quiet guarantees.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

section
open Ultra ZoomCalc Rotate DSL D.Geo

variable [Request] [Design] [Forecast] [Zoom]

/-! ## A coordinate function for the planners -/

abbrev mapWidth (b : Brochure) := b.slip.x * c 90

def lattice (b : Brochure) : Credit.Lattice :=
  ⟨b.slip.time.inherited, b.slip.time.slow, b.hall.mz⟩

def jac (ψ : K4 → K4) (x : K4) : KMat 4 4 :=
  Matrix.of fun i j => difZ ψ x (Pi.single j 1) i

/-- For making rapid, inexpensive oscillations. In disk lanes we
wind the spatial coordinates many times. -/
structure Wraps (b : Brochure) (ψ : K4 → K4) : Prop where
  width : UniformZ (mapWidth b) ψ
  fee (x u) : Price 0 u → Price (-mapWidth b) (difZ ψ x u)
  shift {t z : K} : IntK (b.hall.mz * z / (2 * K.pi)) →
    ∀ x, ψ ((Iso.az t z).pos x) = ψ x + ![t,0,0,0]
  regular (x) : b.hall.lane = .main ∨ 0 < b.hall.level x ∨
      x 1 ^ 2 + x 2 ^ 2 ∈ Set.Icc 1 25 →
    (jac ψ x).det ≠ 0 ∧ Price (-mapWidth b) (jac ψ x)⁻¹

/-! ## The scenery -/

variable [Block] [D.Geo.Widget] [Relay.Press] [T.Disk.Engine]
variable [Relay.Head] [Relay.Loom] [Pen.Press]

/-- One stave at all spectators, for activation. -/
def actor (b : Brochure) (q : Survey) (t : Toll) (a : Year.Cell) : Act.Actor where
  gear := (folio b q).gear t a
  stave := b.stave q a
  mast := masts b q false a
  glass v := (b.lobby q v).glass a
  roll v := ((b.lobby q v).snap b.slip.leaflet b.slip.page a).Roll

variable (y z : Brochure)

/-- Guest reading relation for very short motions in the pockets. -/
abbrev move (_ : K) (x y' : K4) : Prop :=
  Wisp y.hall.ann y.slip.dial y' x

def troupe (plan : Year.Rank → Incidence.Plan) : Act.Scene where
  hall := y.hall
  X := y.slip.X
  V := y.through
  W := z.through
  rim j := Act.patch (y.envelope j.val)
  plan := plan
  y := y.slip.year
  group := lattice y
  nom := y.nom
  active := all y .full
  ahead := all z .lite
  now := actor y .full (Toll.base y.slip.year)
  next := actor z .lite (Toll.base y.slip.year)

/-- Display guarantee (e.g., to request the bare vacuum test there). -/
def exhibit : Set K4 :=
  { x | y.hall.Scan y.slip.X 0.006 x ∨ |y.hall.level x| ≤ 1000 * y.slip.dial.Hdiam }

/-- Calm in a renewal strip from the next year. For this, it's important
that aperture tests fail also on the (narrower) current apertures. -/
def reserve : Set K4 :=
  { x | 0.2e-6 * z.slip.dial.W ≤ y.hall.level x ∧
    y.hall.level x ≤ 3 * z.slip.dial.Hdiam ∧
    ¬ z.slip.dial.Admit y.hall.ann 980 x }

/-- Gap in the through-set. -/
def gap : Set K4 :=
  { x | 0 < y.hall.level x ∧ y.hall.level x ≤ 2.2 * y.slip.dial.a ∧
    ¬ y.slip.dial.Admit y.hall.ann 130 x }

def noFlare (s : Stave K) (x : K4) : Prop :=
  ¬ (0 < s.sail.flag x ∨ ∃ e, Lamp (s.wing e) x)

/-- Criterion for checking calm entirely on the relay actors. -/
def noRelay (v : K) (x : K4) : Prop :=
  4 * y.slip.dial.Hdiam < |y.hall.level x| ∧
  (Relay.Loom.atlasK y.print (y.ledger v)).through 31 x ≤ -7.5 ∧
  ∀ a ∈ all y .full, 3 ≤ a.rank.val → noFlare (y.stave .full a v) x

structure Pledge (plan : Year.Rank → Incidence.Plan) : Prop where
  verdict : (troupe y z plan).Verdict
  coverage : (troupe y z plan).Open
  display : (troupe y z plan).Display (fun _ => exhibit y)
  safe : Act.SafeGuest (troupe y z plan).toGeography (move y)

structure QuietZones (U : K → Set K4) : Prop where
  outer (v x) : 4.5 ≤ Hall.radius x → x ∈ U v
  renewal : y.hall.lane = .main → ∀ v, reserve y z ⊆ U v
  no_relay : y.hall.lane = .main → ∀ v x, noRelay y v x → x ∈ U v

/-- Full activation geography package, including reserving certain
sets for calm. -/
structure Cape (U : K → Set K4) : Prop extends QuietZones y z U where
  group : (lattice y).Good (mapWidth y)
  wrap : ∃ ψ, Wraps y ψ
  plan : ∃ p, Pledge y z p ∧ ∀ v x, x ∈ U v → (troupe y z p).Quiet v x
  adit (v x) : y.hall.Scan y.slip.X 0.02 x → y.through 31 v x ≤ 0.97 →
    y.hall.lane = .main ∧
      (x ∈ gap y ∨ 2 * y.hall.d ^ s 630 ≤ y.hall.level x)
  waiver : y.hall.lane = .main → ∀ v x,
    0 ≤ y.hall.level x → y.hall.level x ≤ 0.39 * z.slip.dial.Hdiam →
    z.slip.dial.Admit y.hall.ann 390 x → 1 ≤ z.through 2 v x

end

open ZoomCalc Stage

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell]
variable [T.Glide.Early] [AlmanacTables] [Script]
variable [D.Geo.Widget] [Relay.Press] [T.Disk.Engine] [Relay.Head] [Relay.Loom] [Pen.Press]
variable [RSky.Lamp] [Cast] [NomNow] [NomNext]

class Cover [Still] : Prop where
  get [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Cape current ahead Still.calm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport
