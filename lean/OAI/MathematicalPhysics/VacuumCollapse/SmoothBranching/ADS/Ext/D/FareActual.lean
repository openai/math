module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareShimmer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Clip.Setting
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio.Calls
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio.RescueCard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Slip.DGeoMeasure

/-!
# The purse used in the station

Within a compact step, the year in the active chamber is the **next**
year. We are using some of that year's packets, while nearby, others
of that year await their activation.

The active/blank cabinets include the short-chord cells of rank zero
(but not lip), and the active one also includes A. Our rescue sites
are in these short-chord cells. Each marker slot is leased a set
("tent") for program use; the lease includes a coverage promise
on who might sample it. This is to ensure no leakage to unexpected
locations of the station by trajectory/sampling effects.

We have a partition through narrow apertures by subsets these
sets contain; this will allow appropriately prepared demands to
be split and handled. See `Clip.Shelter`.

`WalletTheory`: in this setting the tools of the file `Fare.Wallet`,
`Fare.Shimmer` etc apply.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Silo Stage

attribute [local instance] Scenario.calendar

variable [Request] [Design] [Forecast] [Block]
variable [Relay.Press] [T.Disk.Engine] [Aperture] [Vista] [Bell] [AlmanacTables]
variable [Geo.Widget] [Relay.Head] [RSky.Lamp] [Pen.Press] [Pen.Chief]
variable [Script] [Cast] [NomNext]

local notation "HL" => ahead.hall
local notation "ANN" => ahead.hall.ann
local notation "YS" => (Calendar.slip 0)
local notation "ZS" => ahead.slip

namespace Clip

variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

/-- Locations ready for staging, in one cell and wing:

* In the aperture, bounded depth.
* Coverage with good switch setting.
* No leakage. If sampled when some root is in U (even with
  a label displacement), that set U must meet a depth and
  aperture restriction. -/
structure Stageable (a : Year.Cell) (e : Bool) (x : K4) : Prop where
  aperture : (ZS).dial.Admit ANN 500 x
  level : |(HL).level x| ≤ 2e-7 * (ZS).dial.Ldiam
  hard (v : Sky) :
    Studio.Rescue.Hard ((((cabinet true).lobby v).stave a).wing e) x
  attic (v : Sky) (U : Set K4) :
    let s := ((cabinet true).lobby v).stave a
    x ∈ Rotate.Samples (3 * (ZS).dialPrices.δ) (Rotate.offsets s) U (s.wing e) →
    ∃ y ∈ U, (HL).level y ≤ 0.003 * (ZS).dial.Ldiam ∧ (ZS).dial.Admit ANN 245 y

def StageableAll (a : Year.Cell) (e : Bool) (x : K4) : Prop :=
  ∀ w : Sky, Stageable a e (w.turn.pos x)

/-- The purse of this step. -/
def purse : Purse where
  h := HL
  y := YS
  z := ZS
  active := (cabinet true).studio
  blank := (cabinet false).studio
  tent _ := fun (s : (cabinet true).Slot) => {x | StageableAll s.cell s.wing x}
  graph d w := w.read (cabinet true).look d 0

section

variable {a : Year.Cell} {e : Bool} {x : K4} {v : Sky} {s : (cabinet true).Slot}

omit [Pen.Press] [Pen.Chief] in
theorem StageableAll.self (h : StageableAll a e x) : Stageable a e x := by
  simpa only [Sky.turn_zero, Rotate.Iso.pos_ident] using h 0

omit [Pen.Press] [Pen.Chief] in
theorem StageableAll.turn (h : StageableAll a e x) (v : Sky) :
    StageableAll a e (v.turn.pos x) := by
  intro w
  rw [← Rotate.Iso.pos_trans, ← Sky.turn_add]
  exact h _

theorem mem_tent :
    x ∈ purse.tent v s ↔ StageableAll s.cell s.wing x := Iff.rfl

theorem stageable (h : x ∈ purse.tent v s) : Stageable s.cell s.wing x :=
  (mem_tent.mp h).self

end

/-- A partition for staging rescue demands in the short-chord aperture. -/
structure Shelter (f : Year.Cell → Bool → K → K) : Prop where
  uniform (a e) : UniformZ (ZS).dialPrices.δ (f a e)
  turn (a e y) {t} : Turn t → f a e (y + (ANN).a * t) = f a e y
  range (a e y) : f a e y ∈ Set.Icc 0 1
  sum {y} : (ZS).dial.Ap ANN 250 y → ∑ a ∈ (cabinet false).cells, ∑ e, f a e y = 1
  support {a e y} : f a e y ≠ 0 →
    a ∈ (cabinet false).cells ∧ (ZS).dial.Ap ANN 246 y
  highlight {a e y} : f a e y ≠ 0 →
    ∀ q ∈ (ANN).pocketBand, |q 3 - y| ≤ 0.0011 * Geo.Row.low.ℓ (ZS).dial →
      (ZS).dial.Admit ANN 500 ((ANN).pocketChart q) →
      |(HL).level ((ANN).pocketChart q)| ≤ 2e-7 * (ZS).dial.Ldiam →
      StageableAll a e ((ANN).pocketChart q)

end Clip

open Clip

class WalletTheory : Prop where
  valid [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : purse.Valid
  shines [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    purse.Shines (cabinet true).look
  erasure [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    purse.Erasure (cabinet true).look
  deckWide [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    doorWide (ZS).year purse.deck
  shelter [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : ∃ f, Shelter f
  attic_pen [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]
      {a e x} : Stageable a e x → ∀ v : Sky, ∀ U : Set K4,
    let s := ((cabinet true).lobby v).stave a
    x ∈ Rotate.Samples ((ZS).year.pen a 20000) (Rotate.offsets s) U (s.wing e) →
    ∃ y ∈ U, (HL).level y ≤ 0.003 * (ZS).dial.Ldiam ∧ (ZS).dial.Admit ANN 245 y
  center [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (i) :
    (ZS).dial.Ap ANN 1000 ((ANN).a * (ANN).center i)
  seq [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : (ZS).Sequence
  delta [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    (ZS).dialPrices.δ = (ZS).x * db (YS).page
  χ [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    (ZS).dialPrices.χ = (ZS).x / (YS).page.v 244.95
  Δ [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    (ZS).dialPrices.Δ = (ZS).x / (YS).page.v 244.8
  regular [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    (ANN).Regular (ZS).dialPrices.χ
  period [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (active) {a c} :
    Beat c (YS).time (HL).mz a → (cabinet active).studio.Repeats a
  periodView [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (active) {a c} :
    Beat c (YS).time (HL).mz a → (cabinet active).look.Repeats (ZS).year a
  rotatesView [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (active) :
    (cabinet active).look.Rotates (ZS).year

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D
