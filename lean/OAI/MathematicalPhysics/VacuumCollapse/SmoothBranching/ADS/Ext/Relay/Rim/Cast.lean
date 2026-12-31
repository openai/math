module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Issue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Show

/-!
# Cap builders

With the pieces and parameters already designed, here we simply package
as a builder on raw/zoomed data. See ADS rgeo for the geometry.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open DSL Ultra ZoomCalc T.Glide Weft

section
variable {A : Type} [Field A] [D.Geo.Roots A]

def Piece.blank (p : Piece A) (w : Pattern A) : Blank A where
  win := p.win
  guide := p.guide
  fringe := p.fringe
  tau := p.tau
  port := 1 / 10^6
  ink := p.ink
  light := p.light
  shine := p.shine
  canvas := p.canvas
  hinge := p.hinge
  plus := p.plus
  minus := p.minus
  flag := 0
  knit := w.knit
  fine := w.fine
  q _ := p.gauge
  p _ := p.tick
  mark := 0
  haze _ := p.haze

variable [LinearOrder A]

def Piece.value (p : Piece A) (x : Geod.Vec4 A) : A :=
  min 30 (max (-70) (p.score x))

def Piece.sleeve (p : Piece A) : Sleeve A where
  val _ := p.value
  apron := p.value
  panel _ := .blank

end

variable [Request] [Design] [Forecast]

namespace Issue

def rawPiece (u : Issue ℝ) (i : Seat) : Crop → Cloth ℝ → Piece ℝ :=
  u.piece (u.swatch i) i

def rawPattern (u : Issue ℝ) (i : Seat) : Pattern ℝ :=
  (u.spoolRaw i).weft

def rawHalf (u : Issue ℝ) (i : Seat) (c : Crop) (g : Cloth ℝ) : Half ℝ :=
  ((u.rawPiece i c g).blank (u.rawPattern i)).flyRaw

def rawDeck (u : Issue ℝ) (f : Year.Color) (g : Cloth ℝ) : Deck ℝ where
  half c e := u.rawHalf (Seat.ofColor f e) c g
  band _ _ := u.flood

end Issue

namespace Annual
variable [Zoom] (a : Annual)

def piece (i : Seat) : Crop → Cloth K → Piece K :=
  a.u.piece paint i

def half (i : Seat) (c : Crop) (g : Cloth K) : Half K :=
  ((a.piece i c g).blank (a.pattern i)).fly

def deck (f : Year.Color) (g : Cloth K) : Deck K where
  half c e := a.half (Seat.ofColor f e) c g
  band _ _ := a.u.flood

end Annual

variable [Block]

def issue (p : Print) : Issue ℝ :=
  .fromHall p.hall p.year.leaflet p.year.dial

-- Choose a dial by reading the raw parameters (fallback zeros).

private local instance [Zoom] : Zero (D.Dial K) := ⟨⟨0,0,0,0,0,0⟩⟩

@[no_expose] def annual [Zoom] (p : Hy Print) : Annual :=
  let c := shadowCard p
  .read (.fromHall c.hall c.year.leaflet (readExt p.year.dial)) (issue p)

theorem annual_eq [Zoom] {p : Hy Print} {c : Card K} {d : D.Dial K}
    (h : shadowCard p = c) (hd : Reads d p.year.dial) :
    annual p = Annual.read (.fromHall c.hall c.year.leaflet d) (issue p) := by
  rw [annual, h, readExt_eq hd]

def recipe : Piecework where
  colors := Seat.colors
  slots := Seat.slots
  slot f e := (Seat.ofColor f e).slot
  deckRaw p l f := (issue p).rawDeck f l.nom
  deckK p l f := (annual p).deck f l.nom
  sleeveRaw p l n := ((issue p).rawPiece (Seat.ofSlot n) .full l.nom).sleeve
  sleeveK p l n := ((annual p).piece (Seat.ofSlot n) .full l.nom).sleeve

class Cast [Show] : Prop where
  eq : Show.piece = recipe

@[no_expose, instance_reducible] def casting : Show := ⟨recipe⟩

theorem casting_ok : @Cast _ _ _ _ casting := @Cast.mk _ _ _ _ casting rfl

theorem cast_piece [Show] [Cast] [PiecerAll] [Fit] : Piecer.piece .rim = recipe :=
  Fit.eq.trans Cast.eq

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Relay.Rim.casting
  SmoothBranching.ADS.Ext.Relay.Rim.casting_ok

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim
