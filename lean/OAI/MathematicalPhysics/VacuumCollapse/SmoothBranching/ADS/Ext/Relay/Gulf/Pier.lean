module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.BinderTicket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsTide

/-!
# Footprints at the mouth of the relay

See ADS rgeo. In the footprint induction spatial reach is measured
cumulatively, through rank, and is joint between the short-chord rows
and the relay proper. The latter has two kinds of packets working
very close to the mouth of the active zone:

* cap packets across an aperture within the short-chord pocket;
* packets along long arcs, sweeping the regions between such apertures.

This file formulates particularly the propagation properties (aka
protection against erosion) of the **combined** reach, in two versions
needed for activation: the actual footprints, and slightly enlarged
footprints which fill in scallops.

* `score` etc.: relay reach. `Afloat`: combined reach.
* `Layout` and `Plan`: layout facts, and a way to pay locally for certain
  obstructions to clearance.
* `Pier`: protection and durability in a pair of years. Capped
  fees in this API are unimportant at infinity; we say we meet a
  real threshold if up to infinitesimal loss (`AtLeast`).

The API is directly about relay staves and about mixing the reach
scores, not requiring a binder of actuators.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Gulf

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Silo D.Geo DSL

variable [Request] [Design] [Forecast] [Block] [Zoom]

/-- Fired area (before any shifts for posing). -/
def Flare (p : Stave K) (x : K4) : Prop :=
  0 < p.sail.flag x ∨ ∃ e, Lamp (p.wing e) x

variable [Press]

def Vessel (q : Crop) (i : Year.Cell) : Prop :=
  i ∈ Press.cells q ∧ 3 ≤ i.rank.val

/-- A relay stave at spectator `v`. -/
abbrev vessel (t : Brochure) (q : Crop) (i : Year.Cell) (v : K) : Stave K :=
  Press.staveK t.print (t.ledger v) q i

/-- Collar unit: much larger than any of the short-chord rows. -/
abbrev collar (t : Brochure) : K := t.hall.d ^ s 630

/-- Layout by rank; e.g. only rank 4 can reach quite as deep as the
lip, and only rank 3 besides it can reach into the collar at all
(and then it must be well within an aperture). The last parameter
lets us express this even for another year's dial. -/
structure Sites (t : Brochure) (j : ℤ) (x : K4) (d : D.Dial K) : Prop where
  lower : 0.8 * t.slip.dial.a ≤ t.hall.level x
  floor : t.hall.floor x ≤ 0
  deep : j ≠ 4 → 0.36 * t.slip.dial.Hdiam ≤ t.hall.level x
  pocket : j = 3 → d.Admit t.hall.ann 1e9 x
  high : 5 ≤ j → 4 * collar t ≤ t.hall.level x

def Layout (t : Brochure) (d : D.Dial K) : Prop :=
  ∀ ⦃q i⦄, Vessel q i → ∀ ⦃v x⦄, Flare (vessel t q i v) x → Sites t i.rank.val x d

variable [Loom]

/-- The relay-only score. -/
abbrev score (t : Brochure) (j : ℤ) (v : K) : K4 → K :=
  (Loom.atlasK t.print (t.ledger v)).through j

/-- Combined reach through rank `j`, threshold `a`. `shell = true`:
envelope version of the short-chord footprints. -/
def Afloat (t : Brochure) (f : Sounding) (shell : Bool) (j : ℤ) (a : ℝ) (v : K) (x : K4) : Prop :=
  Reached f shell j a x ∨ 3 ≤ j ∧ AtLeast (score t j v x) a

/-- Way to pay for reach: using a relay score, or by a short-chord
interior criterion. -/
def Salvage (t : Brochure) (j : ℤ) (a : ℝ) (v : K) (x : K4) : Prop :=
  AtLeast (score t j v x) a ∨
  (0 ≤ t.hall.level x ∧ t.hall.level x ≤ 0.9 * t.slip.dial.Hdiam ∧
    t.slip.dial.Admit t.hall.ann 430 x)

/-- Thresholds worked at (above and below activation levels). -/
abbrev rates : Set ℝ := Set.Icc (-10) 10

/-- Collar payoffs in one year, assuming the short-chord rows
contribute with scores satisfying the scallop laws. -/
structure Land (t : Brochure) (f : Sounding) : Prop where
  salvage {j a v x} : 2 ≤ j → a ∈ rates → Salvage t j a v x → Afloat t f false j a v x
  fill {j v x} : 4 ≤ j →
    t.hall.level x ∈ Set.Icc (2.1 * t.slip.dial.a) (2 * collar t) →
    Afloat t f false j 10 v x

/-- Needs the indicated amount of clearance in the zone to be used.
Here this can just be stipulated for the separate survey of next
year's footprints. -/
abbrev Shoal (t : Brochure) (x : K4) : Prop :=
  0.1e-6 * t.slip.dial.W ≤ t.hall.level x

/-- End-taper reaches a short-chord row or an earlier rank. For the
cropped packets we only ask for this with enough clearance. -/
def Clean (t : Brochure) (q : Crop) : Prop :=
  ∀ ⦃i⦄, Vessel q i → ∀ v e,
    let w := (vessel t q i v).wing e
    ∀ b, 0 < w.chart.light b → 0 < w.shine b.1 → 0 < w.canvas b → w.canvas b ≤ 0.94 →
      (q = .lite → Shoal t (w.chart.pos b)) →
      Salvage t ((i.rank.val : ℤ)-1) 10 v (w.chart.pos b)

/-- Static reach facts for one year. -/
structure Plan (t : Brochure) : Prop where
  mono {i j} : 3 ≤ i → i ≤ j → ∀ v x, score t i v x ≤ score t j v x
  site {j v x} : AtLeast (score t j v x) (-10) →
    0.8 * t.slip.dial.a ≤ t.hall.level x ∧ t.hall.floor x ≤ 0
  belt {j v x} : 4 ≤ j →
    t.hall.level x ∈ Set.Icc (0.75 * t.slip.dial.Hdiam) (2 * collar t) →
    19 ≤ score t j v x
  land {f} : Foam t.hall.ann t.slip.dial f → Land t f

/-- A movement on the scale of the short-chord rows. Strengthen
`Surf` with a Cartesian price near the outer depth edge, as the cap
scores there may be sharp. -/
structure Skim (y : Brochure) (f : Sounding) (x x' : K4) : Prop
    extends Surf y.hall.ann y.slip.dial f x x' where
  close : 0.9 * y.slip.dial.Hdiam ≤ y.hall.level x →
    Price (2 * y.slip.dialPrices.Δ) (x' - x)

/-- Erosion protection of the year's combined footprints in
direction of propagation. -/
structure Breakwater (y z : Brochure) (f : Sounding) : Prop where
  surf {x x' shell j a v} : a ∈ rates → Skim y f x x' →
    Afloat y f shell j a v x → Afloat y f shell j a v x'
  now {i j e x x' shell a v} : Vessel .full i → (i.rank.val : ℤ) ≤ j → a ∈ rates →
    Swoop ((vessel y .full i v).wing e) x x' →
    Afloat y f shell j a v x → Afloat y f shell j a v x'
  next {i j e x x' a v} : Vessel .lite i → a ∈ rates →
    Swoop ((vessel z .lite i v).wing e) x x' →
    Afloat y f true j a v x → Afloat y f true j a v x'

def Blur (t : Brochure) (fee : ℝ) (zone : Set K4) : Prop :=
  ∀ ⦃v x v' x'⦄, (v',x') ∈ disc fee (v,x) → x ∈ zone → x' ∈ zone →
    ∀ ⦃j a⦄, a ∈ rates →
      AtLeast (score t j v x) a → AtLeast (score t j v' x') a

/-- Combining activators of a year with those (cropped) of the next. -/
structure Pier (y z : Brochure) : Prop where
  clean : Clean y .full
  clean_next : Clean z .lite
  blur : Blur y (y.slip.x * c 100) Set.univ
  blur_next : Blur z (y.slip.x * c 100) {x | Shoal z x}
  breakwater {f} : Foam y.hall.ann y.slip.dial f → Breakwater y z f

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Gulf
