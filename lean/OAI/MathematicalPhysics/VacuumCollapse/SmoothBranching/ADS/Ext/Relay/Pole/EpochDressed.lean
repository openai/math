module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Yard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastTake
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Weft.RimWeft

/-!
# Fitting out the polar pencils

To the winding cap shots (`Fan`), add a hinge signal, called
`pulse`. Here it's a function supplied in each cap. Other
inputs: the width scales and mesh data for the year. From those,
we build the actual pen. Two halves—for the two caps, `false`
is north. One color; same deck for all crops.

In particular, we put in the nested trimming shoulders. Each
launch for the affine-ray chart gets a circular cutoff in impact
and a chord cutoff in flight time, plus two **moving** cutoffs
in height. Measure the depth in units of the local erasure width,
so we can trim the boundary for light, canvas, etc. by suitable
numbers of widths.

`Yard` carries the inputs; `Dressed` means our constructions are
the ones in use in the relay.

Compare ADS rgeo (polar layer and waist).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc DSL Silo

variable [Request] [Design] [Forecast]

/-- Depth in units of an aperture width, one for each layer seam. -/
def lip {A : Type} [Field A] (B : Bay A) (v : Almanac A)
    (z : A) (upper : Bool) : A :=
  if upper then B.h * (0.5 - z) / v.width.narrow
  else B.h * (0.5 + z) / v.width.pole

/-! ## Painting on ray labels

Each coat is built up of a depth factor on each seam and two
fixed cutoffs, in transverse impact and in chord radius. We may
classify the bright and plateau regions by these depth, impact,
and chord coordinates.
-/

namespace Paint

section

variable {A : Type} [Field A]

/-- Cut down to `x ≤ y`. -/
def fall (o : Tools A) (y x : A) : A :=
  o.rise (100000 * (y - x))

/-- In normalized coordinates, omitting the time label. -/
def trim (o : Tools A) (B : Bay A) (v : Almanac A) (d j : A)
    (z i : A) : A :=
  o.rise (2 * (lip B v z true - d)) *
    o.rise (2 * (lip B v z false - d)) * fall o (j^2) (i^2)

/-- Add chord cutoff. -/
def trimPlus (o : Tools A) (B : Bay A) (v : Almanac A) (d j e : A)
    (b : V4 A) : A :=
  trim o B v d j (b 1) (b 2) * fall o (e^2) ((b 2)^2 + (b 3)^2)

/-- A coat of paint on actual coordinates. -/
def coat (o : Tools A) (B : Bay A) (v : Almanac A) (d j e : A) (a : Coord A) : A :=
  trimPlus o B v d j e (B.normCoord o a)

/-- On launch labels only. -/
def gleam (B : Bay A) (v : Almanac A) (o : Tools A) (l : Launch A) : A :=
  trim o B v 46.5 0.411 (B.normLabel l 1) (B.normLabel l 2)

/-- To keep the position fields in the cabin. -/
def clip (o : Tools A) (x : A) : A :=
  x * fall o (0.9^2) (x^2)

def fence (o : Tools A) (b : V4 A) : V4 A :=
  ![b 0, clip o (b 1), clip o (b 2), clip o (b 3)]

def clamp (o : Tools A) (B : Bay A) (a : Coord A) : Coord A :=
  B.param o (fence o (B.normCoord o a))

end

end Paint

/-! ## Geometry and mesh -/

namespace Kit
open Paint

section

variable {A : Type} [Field A] (k : Kit A)

def tau : A := k.year.leaflet.tau cell

def clock (o : Tools A) (a : Coord A) : A :=
  k.pulse (k.fan.bay.normCoord o a)

/-- Coordinates for a periodic mesh. -/
def net (circle : A) (v : Almanac A) : Weft.Knitting A where
  frame := Matrix.diagonal ![circle⁻¹, 1, 1]
  mask := ![circle * v.leaflet.ratio cell, 0, 0]
  mesh := v.leaflet.mesh cell

def pennant (o : Tools A) : Coord A → A :=
  coat o k.fan.bay k.year 42 0.422 0.665

/-- Build a blank with given rendering `Z` of the trajectory. -/
def blank (o : Tools A) (Z : Coord A → V4 A)
    (m : Weft.Pattern A) : Blank A where
  win :=
    { pos := Z ∘ clamp o k.fan.bay
      tag := fun _ => coat o k.fan.bay k.year 41 0.424 0.666
      origin := 0
      tau := k.tau }
  guide := k.fan.guideAt o
  fringe := k.fan.fringe
  tau := k.tau
  port := 1 / 10^8
  ink := coat o k.fan.bay k.year 40 0.426 0.667
  light := coat o k.fan.bay k.year 44.5 0.415 0.663
  shine := gleam k.fan.bay k.year o
  canvas := coat o k.fan.bay k.year 45.5 0.413 0.662
  hinge a := o.rise (3 * k.clock o a - 1)
  plus a := o.rise (3 - 3 * k.clock o a)
  minus a := o.rise (3 * k.clock o a)
  flag := k.pennant o
  knit := m.knit
  fine := m.fine
  q _ := matQ
  p _ := matP
  mark _ := coat o k.fan.bay k.year 43.5 0.418 0.664
  haze _ := k.pennant o

end

def weave (p : Print) : Weft.Knitting ℝ :=
  net (2*Real.pi) p.year

def raw (k : Kit ℝ) (p : Print) : Half ℝ :=
  (k.blank plain (Geod.Raw.Z k.tau k.fan.raw) (weave p).weft).flyRaw

def half [Zoom] (k : Kit K) (p : Hy Print) : Half K :=
  (k.blank gloss k.fan.guide.Z (Weft.woven (weave p))).fly

end Kit

/-! ## Deck -/

def deckRaw [Yard] (p : Print) (l : Ledger ℝ) : Deck ℝ where
  half _ e := (Yard.kitRaw p l e).raw p
  band _ _ := 1 / 10^100

def deckK [Yard] [Zoom] (p : Hy Print) (l : Ledger K) : Deck K where
  half _ e := (Yard.kitK p l e).half p
  band _ _ := 1 / 10^100

class Dressed [Yard] [PiecerAll] : Prop where
  colors : (Piecer.piece .pole).colors = {color}
  raw : (Piecer.piece .pole).deckRaw = fun p l _ => deckRaw p l
  zoom [Zoom] : (Piecer.piece .pole).deckK = fun p l _ => deckK p l

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole
