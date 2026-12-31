module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastCard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Hammock.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Lens.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.FacetLow

/-!
# Assembling relay pencils: data

See ADS breact, rgeo (families and their strip geometry).

`Half` records what we will actually construct for one
orientation: geodesic data, calibration, and aperture paints among
other things. All at one snapshot. In turn two halves make a
`Stave` (using `Lens` and `Hammock`). They also make a
`Mast`, some synthetic data used in proofs; there's a variant
with shorter markers.

In a layer there are finitely many colors; for each of them one
stave (possibly different for different crops). We also attach
sleeves for building footprints and zone scores, according to
a slotting of the halves; the sleeves do **not** depend on crop.

`Piecer` for a layer builds all this, in raw and zoomed form.
`PiecerAll`: for all seven layers.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open DSL Ultra ZoomCalc

/-! ## A wing -/

/-- Data for one wing, at a snapshot. See `Lens.Shot`,
`Hammock.Window`, `Geod.Guide`, `Geod.Fringe`. -/
structure Blank (A : Type) where
  win : Hammock.Window A
  guide : Geod.Guide A
  fringe : Geod.Fringe A
  tau : A
  port : A
  ink : Coord A → A
  light : Coord A → A
  shine : Launch A → A
  canvas : Coord A → A
  hinge : Coord A → A
  plus : Coord A → A
  minus : Coord A → A
  flag : Coord A → A
  knit : Launch A → Launch A
  fine : Launch A → A
  q : Launch A → Matrix (Fin 2) (Fin 2) A
  p : Launch A → Matrix (Fin 2) (Fin 2) A
  /-- Paint for mast. -/
  mark : Bool → Coord A → A
  /-- A margin of visibility, used e.g. in comparing
  phases at crossings. -/
  haze : Bool → Coord A → A

structure Half (A : Type) extends Blank A where
  /-- Actual patch function, so we can work also in a
  changed frame without moving flights. -/
  hit : A → Coord A → Fin 4 → A

/-- Use patches from the geodesic data. -/
def Blank.fly [Zoom] (f : Blank K) : Half K :=
  ⟨f, f.fringe.hit f.guide⟩

/-- Raw rendering; use wavelength for geodesic rendering. -/
def Blank.flyRaw (f : Blank ℝ) : Half ℝ :=
  ⟨f, Geod.Raw.hit f.tau f.fringe f.guide⟩

namespace Half

def makeShot {A : Type} [Field A] (f : Half A) (m : Hammock.Mechanism A) : Lens.Shot A where
  chart := m.chart f.win f.light
  hit := f.hit
  u := f.fringe.u
  g := f.guide.g
  tile := f.fringe.tile
  tau := f.tau
  port := f.port
  ink := f.ink
  shine := f.shine
  canvas := f.canvas
  hinge := f.hinge
  plus := f.plus
  minus := f.minus
  knit := f.knit
  fine := f.fine
  q := f.q
  p := f.p

def shotRaw (f : Half ℝ) : Lens.Shot ℝ :=
  f.makeShot Hammock.renderer

def shot [Zoom] (f : Half K) : Lens.Shot K :=
  f.makeShot Hammock.hammock.toMechanism

def wingRaw (f : Half ℝ) : Wing ℝ := Lens.raw.wing f.shotRaw

def wing [Zoom] (f : Half K) : Wing K := Lens.lens.wing f.shot

/-! ## Two halves to a stave -/

section
variable {A : Type} [Field A]

def warm (f : Bool → Half A) : Hammock.Warm A where
  window i := (f i).win
  phase i l := Wing.sign i * ((f i).fringe.tile l / (f i).tau)

def makeStave (tiled : Bool) (f : Bool → Half A) (m : Hammock.Mechanism A)
    (w : Half A → Wing A) : Stave A where
  tiled := tiled
  port := (f false).port
  sail := if tiled then m.sail (warm f) (fun i => (f i).flag) else ⟨0,0⟩
  wing i := w (f i)

end

def staveRaw (tiled : Bool) (f : Bool → Half ℝ) : Stave ℝ :=
  makeStave tiled f Hammock.renderer wingRaw

def stave [Zoom] (tiled : Bool) (f : Bool → Half K) : Stave K :=
  makeStave tiled f Hammock.hammock.toMechanism wing

def mast [Zoom] (tiled short : Bool) (f : Bool → Half K) : Mast :=
  if tiled then Hammock.hammock.mast (warm f) (fun i => (f i).mark short)
  else ⟨0,0⟩

end Half

/-! ## Builders -/

def Role.tiled (r : Role) : Bool := r != .rim

structure Deck (A : Type) where
  half : Crop → Bool → Half A
  band : Crop → (Fin 4 → A) → A

variable [Request] [Design] [Forecast]

/-- Piece of the relay associated to one role. -/
structure Piecework where
  colors : Finset Year.Color
  slots : Finset ℕ
  slot : Year.Color → Bool → ℕ
  deckRaw : Print → Ledger ℝ → Year.Color → Deck ℝ
  deckK [Zoom] : Hy Print → Ledger K → Year.Color → Deck K
  sleeveRaw : Print → Ledger ℝ → ℕ → Sleeve ℝ
  sleeveK [Zoom] : Hy Print → Ledger K → ℕ → Sleeve K

class Piecer (r : Role) where
  piece : Piecework

class PiecerAll where
  cast (r : Role) : Piecer r

attribute [instance_reducible] PiecerAll.cast
attribute [instance] PiecerAll.cast

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay
