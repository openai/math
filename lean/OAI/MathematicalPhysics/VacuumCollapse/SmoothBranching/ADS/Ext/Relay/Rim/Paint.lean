module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Course
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Hammock.API

/-!
# Painting the caps

Data for the pencils at a cap. Again we spell this both symbolically and
for the renderer, with a common prescription.
See ADS rgeo (caps and scoring).

The launch depths used by a pencil go up roughly to `L²`, with a small
height adjustment to keep a corner on the target (in the *static* geometry).
The lower edge can stay above zero by an absolute fraction of that depth:
where this would deprive us of a position, a neighboring slot covers instead.
This lets us launch and hinge far from the lower end of the slot's footprint.
Ray lengths to footprint endpoints are managed by an actual depth cutoff.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open DSL Ultra ZoomCalc Geod T.Glide

/-- Painting kit adds the hammock mechanism. -/
structure Palette (A : Type) extends Kit A where
  loom : Hammock.Mechanism A

/-- One congruence's data. -/
structure Pane (A : Type) where
  m : Stone A
  k : Palette A
  i : Seat
  /-- Pitch increment -/
  t : A
  /-- Nominee -/
  g : Background A
  /-- Scratch scale for reading -/
  tau : A

/-- Cropped aperture piece. -/
structure Piece (A : Type) extends Pane A where
  /-- Static height -/
  h : A
  /-- Shoulder retreat -/
  gap : A
  /-- Depth scale for taper -/
  tide : A

variable {A : Type} [Field A]

namespace Pane
variable (p : Pane A)

/-- Normalized launch depth. -/
def M (l : Launch A) : A := l 2 / p.m.L^2

/-- Normalized affine time. -/
def σ (a : Coord A) : A := a.2 / p.m.L

/-- Smooth compression to within 100 by 10, identical through 90 by 9. -/
def fit (a : Coord A) : Coord A :=
  (p.m.crop p.k.toKit 90 100 a.1,
    p.k.band 9 10 (p.σ a) * a.2)

/-- Rectangular coats. -/
def rect (m n s t : A) (a : Coord A) : A :=
  p.k.band m n (p.M a.1) * p.k.band s t (p.σ a)

/-- Longitude restriction. Use two sleeves covering [-π,π]. -/
def tag (j : Branch) (a : Coord A) : A :=
  let c : A := if j = 0 then 1.5 else -1.5
  p.rect 70 80 7 8 a * p.k.band 2 2.5 (a.1 1 * p.m.b.pocketUnit / 3 - c)

/-- Coat to read the depth coordinate around the aperture. -/
def readout (a : Coord A) : A :=
  p.rect 40 50 4 5 a * ((p.M a.1 + 50) / 100)

def ink (a : Coord A) : A :=
  p.rect 83 85 8.3 8.5 a

def hinge (a : Coord A) : A :=
  p.k.rise (-1) 1 (p.σ a / p.m.L)

def plus (a : Coord A) : A :=
  p.k.rise 2 1 (p.σ a / p.m.L)

def minus (a : Coord A) : A :=
  p.k.rise 2 1 (-(p.σ a / p.m.L))

/-! Torque matrices. -/

def gauge : Matrix (Fin 2) (Fin 2) A :=
  !![p.m.b.pocketUnit^2, 0; 0, 0]

def tick : Matrix (Fin 2) (Fin 2) A :=
  !![0, 0; 0, p.m.b.pocketUnit^2 / p.m.H]

variable [D.Geo.Roots A]

def guide : Guide A :=
  p.m.guide p.k.toKit p.i p.t p.g

/-- Extended scalar: compress depth outside the working rectangle. -/
def fringe : Fringe A where
  tile _ := 0
  base l := p.m.phase p.k.toKit p.i p.t (p.fit (l,0)).1
  tilt _ := 0
  focus _ := 0
  bias _ := 0

/-- Position on the whole ruling cylinder. -/
def pos (a : Coord A) : Vec4 A :=
  p.k.run p.guide (p.fit a)

def win : Hammock.Window A where
  pos := p.pos
  tag := p.tag
  origin := 0
  tau := p.tau

/-- Sensor deep into the working window. -/
def halo : Vec4 A → A :=
  p.k.loom.push p.win (p.rect 2 3 2 3)

/-- Spacetime reading of M. -/
def spool (x : Vec4 A) : A :=
  100 * p.k.loom.push p.win p.readout x - 50

end Pane

namespace Stone

/-- On static geometry, launch height at which the upper
slot edge, extrapolated from the scores, should go through
the prescribed corner. The middle slot uses 1; the others read
the corner with their static spool. Even for southern slots this
is computed in the north. -/
def height [D.Geo.Roots A] (m : Stone A) (k : Palette A) (tau : A) (i : Seat) : A :=
  match i.band with
  | .mid => 1
  | _ =>
    let p : Pane A := ⟨m, k, {i with south := false}, 0, m.b.gCart, tau⟩
    p.spool (m.point (m.corner k.toKit i.gate (decide (i.band = .right))))

end Stone

namespace Piece
variable (p : Piece A)

/-- Shoulder score as a function of normalized launch depth. -/
def U (M : A) : A := (p.h - M) / p.gap - 50

/-- Markers on the label space whose product with the tide
and time cutoffs gives an aperture. -/
def base (m n r s : A) (l : Launch A) : A :=
  let M := p.M l
  p.k.rise m n M * p.k.rise r s (p.U M)

def shine : Launch A → A :=
  p.base 0.001 0.002 (-2) (-1)

def ratio (x : Vec4 A) : A :=
  p.m.b.level x / p.tide

variable [D.Geo.Roots A]

def coat (m n r s y z : A) (a : Coord A) : A :=
  p.base m n r s a.1 * p.k.band 2 3 (p.σ a) * p.k.rise y z (p.ratio (p.pos a))

def canvas : Hammock.Paint A :=
  p.coat 0.0007 0.0009 (-4) (-3) 0.405 0.415

def light : Hammock.Paint A :=
  p.coat 0.0005 0.0006 (-6) (-5) 0.39 0.4

def haze : Hammock.Paint A :=
  p.coat 0.0003 0.0004 (-8) (-7) 0.37 0.38

variable [LinearOrder A]

/-- Score on arbitrary spacetime points.
An external clipping (e.g. ±100) is understood.

The halo term effectively restricts to a working rectangle.
The lower m cutoff makes all surviving scores accessible
via slots launched at normalized depths bounded below. -/
def score (x : Vec4 A) : A :=
  let M := p.spool x
  min (p.U M) (min (1e6 * (M - 0.003)) (min
    (1e3 * (p.halo x - 0.5)) (1e4 * (p.ratio x - 0.46))))

end Piece

def paint [Zoom] : Palette K where
  toKit := pen
  loom := Hammock.hammock.toMechanism

def colors (tau : ℝ) : Palette ℝ where
  toKit := raw tau
  loom := Hammock.renderer

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim
