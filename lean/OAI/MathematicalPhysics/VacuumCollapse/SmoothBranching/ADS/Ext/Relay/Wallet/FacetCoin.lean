module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.FacetKeel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsTide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RRoomCapStageChamber
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Pairs.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Facing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Coupon.StagecastCurrency
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloCounterLeaflet

/-!
# Relay geometry: zone and junction contracts

See ADS `rgeo`, `rattach`, `rell`. We package protections under ruling
motion. For instance a region defined by a low score should be secure:
if reaching it along a suitable lit ruling segment, the segment comes
from within that region. Also we want protection against interference
from waves outside a region. We include the chambers used by station
solves, and polar junction geometry.

* `alive`, `sways`, `snag`: warnings on one year, for staves at
  any crop.
* `Shore`: geographical layout, such as where zones can lie
  relative to each other and to footprint scores.
* `Sealed`: dossier including motions and changes of year.
* `PierSafe`: additional facts for a solo opening, at the
  polar waist.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra ZoomCalc Silo Room Room.Zones Room.CapStage Room.Polaris AxK

variable [Request] [Design] [Forecast] [Block] [Zoom]
  [Grain] [Peaks] [Press] [Loom] [Facia]

local notation "Loc" => KV 4
local notation "seed" => K.real Grain.p
local notation "scale" => K.real Grain.ep

abbrev stave (b : Brochure) (v : K) := Press.staveK b.print (b.ledger v)

def alive (b : Brochure) (v : K) (j : Year.Rank) (x : Loc) : Prop :=
  ∃ crop cell, cell ∈ Press.cells crop ∧ cell.rank = j ∧
    (0 < (stave b v crop cell).sail.flag x ∨
      ∃ e, D.Geo.Lamp ((stave b v crop cell).wing e) x)

def sways (b : Brochure) (v : K) (j : Year.Rank) (x y : Loc) : Prop :=
  ∃ crop cell, cell ∈ Press.cells crop ∧ cell.rank = j ∧
    ∃ e, D.Geo.Swoop ((stave b v crop cell).wing e) x y

def snag (b : Brochure) (v : K) (j : Year.Rank) (x : Loc) : Prop :=
  ∃ crop cell, cell ∈ Press.cells crop ∧ cell.rank = j ∧
    ∃ e a, let w := (stave b v crop cell).wing e
      0 < w.chart.light a ∧ 0 < w.shine a.1 ∧
      0 < w.canvas a ∧ w.canvas a ≤ 0.94 ∧ w.chart.pos a = x

def secure (b : Brochure) (v : K) (j : Year.Rank) (U : Set Loc) : Prop :=
  ∀ ⦃x y⦄, sways b v j x y → y ∈ U → x ∈ U

def expires (b : Brochure) (v : K) (j : Year.Rank) (U : Set Loc) : Prop :=
  ∀ ⦃x⦄, x ∈ U → ¬alive b v j x

def clear (b : Brochure) (v : K) (j : Year.Rank) (U : Set Loc) : Prop :=
  ∀ ⦃x⦄, x ∈ U → ¬snag b v j x

def zone (b : Brochure) (v : K) (P : Panel) (a : ℝ) : Set Loc :=
  {x | capped (P.read (b.atlas v) x) a}

/-- Region to protect up through the current rank of acquisition.
Score low (not well into the footprint); level excludes annulus. -/
def lee (b : Brochure) (v : K) (k : ℤ) (a : ℝ) : Set Loc :=
  {x | b.hall.d ^ s 630 ≤ b.hall.level x ∧ capped ((b.atlas v).through k x) a}

/-- Levels used in zones. -/
def bids := Set.Icc (-9 : ℝ) 10

/-- Rectangle for steering. -/
def patch (b : Brochure) : Set Loc :=
  {x | |b.hall.R x - 0.116| ≤ 0.221 * scale ∧
    cylrad x ≤ 0.662 * seed * srad x}

/-- Protected cap, slightly adjustable sizes; usually `belt` extent
about .38 and angular extent (.6 to .636 times seed). -/
def cap (w r : ℝ) : Set Loc := {x | belt w x ∧ CapStage.hood seed r x}

/-! ## Layout -/

local notation "Peak(" x ")" => Peaks.peakK (sdir x 2)

/-- The two main zones cover the useful region left clear by acquiring.
The upper zone is above (or very near) a high ridge.
For renewal we use an overlapping enlargement of the lower zone. -/
structure Shore (b : Brochure) (v : K) : Prop where
  split {a} : a ∈ bids →
    zone b v .upper a ∪ zone b v .lower a = lee b v 9 a
  apart : Disjoint (zone b v .upper 10) (zone b v .lower 10)
  nest {a} : a ∈ bids → zone b v .upper a ⊆ zone b v .wide a
  high (P) {x} : x ∈ zone b v P 10 → b.hall.d ^ s 630 < b.hall.level x
  wide {x} : x ∈ zone b v .wide 10 →
    0.113 ≤ b.hall.R x ∧ Peak(x) - b.hall.d ^ s 271.7 ≤ b.hall.R x ∧ b.hall.off x ≤ -1
  lower : zone b v .lower 10 ⊆ b.twin v 7
  wick : {x | srad x ≤ 2.881} ⊆ b.treat v (-9)
  renewal {a} : a ∈ bids →
    {x ∈ b.twin v a | b.hall.off x ≤ 0.2} ⊆ b.treat v a
  twin : b.twin v 10 ⊆ lee b v 8 17
  treat : b.treat v 10 ⊆ lee b v 8 17
  off {x} : x ∈ b.treat v 10 → b.hall.off x ≤ 0.8

  above : {x | 3.1995 ≤ srad x} ⊆ zone b v .upper (-10)
  below : {x | b.hall.R x ≤ 0.00045 ∨ -0.11 ≤ b.hall.off x} ⊆ zone b v .lower (-9)
  patch_zone (P) : Disjoint (zone b v P 10) (patch b)
  patch_treat : Disjoint (b.treat v 10) (patch b)

/-! ## Protections -/

/-- Protections across the motions of a year or pair of years.

`U` is defined on the current year; security and clearance also for
staves of the *next* year. -/
structure Guard (c : Coupon) (v : K) (j : Year.Rank) (U : Set Loc) : Prop where
  secure (d) : Wallet.secure (c.day d) v j U
  clear (d) : Wallet.clear (c.day d) v j U

/-- Restricted family of ranks on the wider zone. -/
def used (P : Panel) (j : Year.Rank) : Prop :=
  P = .wide → j = 6 ∨ j = 8

structure Patrol (c : Coupon) (v : K) : Prop where
  lee {a k} : a ∈ Set.Icc (-17.6) 17.6 → 4 ≤ k →
    ∀ d j, secure (c.day d) v j (Wallet.lee c.y v k a)
  lee_exp {k} : 4 ≤ k → ∀ j, (j.val : ℤ) ≤ k →
    expires c.y v j (Wallet.lee c.y v k (-8.1))
  zone {a} : a ∈ bids → ∀ P j, used P j → Guard c v j (Wallet.zone c.y v P a)
  zone_exp (P j) : used P j → expires c.y v j (Wallet.zone c.y v P (-9))
  wide_exp (d j) : j < 6 → expires (c.day d) v j (Wallet.zone c.y v .wide 10)
  twin {a} : a ∈ bids → ∀ j, j ≤ 8 → Guard c v j (c.y.twin v a)
  treat {a} : a ∈ bids → ∀ j, j ≤ 8 → Guard c v j (c.y.treat v a)

  twin_exp (j) : j ≤ 8 → expires c.y v j (c.y.twin v (-9))
  treat_exp (j) : j ≤ 8 → expires c.y v j (c.y.treat v (-9))
  located {j x} : alive c.y v j x →
    c.y.hall.R x ∈ Set.Icc 0.001 0.8 ∧ srad x ∈ Set.Icc 2.99 3.01
  promise : c.pair = true → ∀ P, P ≠ .wide →
    Wallet.zone c.z v P 10 ⊆ Wallet.zone c.y v P (-9)
  promise_wide : c.pair = true → ∀ {a}, a ∈ bids →
    Wallet.zone c.z v .wide a ⊆ Wallet.zone c.y v .wide a
  promise_twin : c.pair = true → c.z.twin v 10 ⊆ c.y.twin v (-9)
  promise_treat : c.pair = true → c.z.treat v 10 ⊆ c.y.treat v (-9)

/-- Polar caps enclose chamber solves or localize weather. -/
structure Harbor (c : Coupon) (v : K) (U : Set Loc) : Prop where
  secure (d j) {x y} : sways (c.day d) v j x y → y ∈ U →
    (c.y.slip.age = 0 ∨ y ∈ lee c.y v 9 10) → x ∈ U
  expires (d j) : j < 8 → Wallet.expires (c.day d) v j U
  high {x} : x ∈ U → c.y.hall.d ^ s 630 < c.y.hall.level x
  off {x} : x ∈ U → c.y.hall.off x ≤ -1

/-- Similarly for chambers that follow a high ridge as well as
covering the poles. -/
structure Cabin (c : Coupon) (v : K) (U : Set Loc) : Prop where
  secure (d j) : Wallet.secure (c.day d) v j U
  expires (d j) : j < 6 → Wallet.expires (c.day d) v j U
  high {x} : x ∈ U → c.y.hall.d ^ s 630 < c.y.hall.level x
  off {x} : x ∈ U → c.y.hall.off x ≤ -1

abbrev crown (b : Brochure) (z : Loc → K) :=
  (upperAt b.hall.s seed z).region

structure Roof (c : Coupon) (v : K) (z : Loc → K) : Prop where
  upper : Cabin c v (crown c.y z)
  loft : Cabin c v (loftAt seed z)
  height {x} : x ∈ crown c.y z →
    CapStage.hood seed 0.625 x ∨ Peak(x) - c.y.hall.d ^ s 264 ≤ c.y.hall.R x
  patch_polar : crown c.y z ∩ patch c.y ⊆ (polarAt c.y.hall.s seed).region
  sleeve {x} : |srad x - 3| ≤ 0.38 → -(6 * mon (s 268)) ≤ z x →
    x ∈ crown c.y z ∧ x ∉ patch c.y
  cold (j) : j ≤ 8 → Wallet.expires c.y v j {x | 0.9 * mon (s 268) ≤ z x}
  high {x} : x ∈ zone c.y v .wide 10 → |srad x - 3| ≤ 0.44 → 0 < z x

def pad (b : Brochure) (U : Set Loc) : Prop :=
  ∀ x ∈ U, disc (b.slip.x * c 99.9) x ⊆ U

/-- Changing crop inside a year. -/
abbrev turns (b : Brochure) (v : K) (S : Set Loc) : Prop :=
  ∀ C C' i, i ∈ Press.cells C → i ∈ Press.cells C' → i.rank ≤ 8 →
    Passport.Facing (b.slip.year.pen i 20000) (b.slip.leaflet.ratio i) S .ident false false
      (stave b v C i) (stave b v C' i)
      (Press.bandK b.print (b.ledger v) C i)
      (Press.bandK b.print (b.ledger v) C' i)

/-- Through a year or a transition: layout and motion facts. -/
structure Sealed (c : Coupon) : Prop where
  shore (v) : Shore c.y v
  patrol (v) : Patrol c v
  cap (v) {w r} : w ∈ Set.Icc 0.26 0.39 → r ∈ Set.Icc 0.6 0.636 →
    Harbor c v (Wallet.cap w r)
  roof (v) {z} : c.y.slip.age = 0 → IsTop c.y.hall z → Roof c v z
  lower (v) : c.y.slip.age = 0 →
    ∀ x ∈ (CapStage.lower c.y.hall.s seed (c.y.twin v 7.2)).region,
      disc (T.sVal + s 289) x ⊆ c.y.twin v 7.2
  lee_pad (v) {k a} : 4 ≤ k → a ∈ Set.Icc (-17.6) 17.6 → pad c.y (lee c.y v k a)
  turns (v d) {a} : a ∈ bids → Wallet.turns (c.day d) v (c.y.treat v a)

/-! ## Polar junction -/

/-- Region on the cold side of the crossing. -/
def refuge (b : Brochure) (P : Pier) (v : K) (a t : ℝ) : Set Loc :=
  lee b v 8 a ∩ (P.slabᶜ ∪ P.cold t)

/-- More geometry for a pier in an opening. The latitude boundary
lies safely behind the walls away from the waist; on the slab outside
the footprint we can cut further to the cold side using `P.beta`.
Includes a polar steering stave. -/
structure PierSafe (b : Brochure) (P : Pier) : Prop where
  s_eq : P.s = b.hall.s
  T_eq : P.T = s 302
  grains : P.p = seed ∧ P.ep = scale
  delta : P.δ = mon (s 301)
  region : P.lines.region = (polarAt b.hall.s seed).region
  hall : P.HallOK (s 301)
  depth : P.DepthOK (s 301)
  line : P.LineOK (s 301)
  vega : ∃ (V : Pairs.Vega P) (i : Year.Color), i.val = 0 ∧ V.Good (b.nom 0) (s 274) (s 365) ∧
    ⟨9, i⟩ ∈ Press.cells .full ∧
    ∀ v, V.Ready (stave b v .full ⟨9, i⟩)
  tip (v) : ∀ x ∈ Pairs.tip P, 19 ≤ (b.atlas v).through 8 x
  slab {x} : x ∈ P.slab → b.hall.R x ∈ Set.Icc 0.114 0.17 ∧ cylrad x ≤ 0.15
  protected_waist (v) : ∀ x ∈ lee b v 9 10,
    x ∈ P.slab → P.δ ≤ |P.R x - P.j|
  public_lee (v) {a} : a ∈ Set.Icc 16 17 → P.slab ∩ lee b v 8 a = P.hall a

  patch_slab (v) : lee b v 8 17 ∩ patch b ⊆ P.slab
  patch_warm : Disjoint (P.hall 17 ∩ P.cold 0.39) (patch b)
  cleared (v j) : clear b v j (P.hall 17)
  refuge_safe (v) {a t} : a ∈ Set.Icc 16 17 → t ∈ Set.Icc 0.33 0.39 →
    pad b (refuge b P v a t) ∧
    (∀ j, secure b v j (refuge b P v a t)) ∧
    expires b v 9 (refuge b P v a t)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet
