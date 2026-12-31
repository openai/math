module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Open
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Brief
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Clearance.Shelf
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Seats
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Booking
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Books
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Seat.Voucher
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Booking
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Aura
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Droit
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Mixer

/-!
# From mixer to plaza station

Vocabulary on the windrose: front x, back y.
Vocabulary on the stationed deals: front Y, back X.
For instance, `Geometry.coveX` is a cove at the back.

Here we only state the criterion: `Reaches` stations a dancer,
its two punchable slots, and the geometry needed for its wages.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Height

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Supply Gig Plaza
open Windrose Regional

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
  (W : Hanger g) (D : Daylight g.setup) (R : Wall.Reservoir)

structure Geometry (H : Station W.toPalace mainU) (b : Spark g) : Prop where
  office : H.Open D R
  coveY : Moray.Cove H.g H.K H.t H.G H.θ.pair.x
  coveX : Moray.Cove H.g H.K H.t H.F H.θ.pair.y
  basis : H.p.CoversPanel H.F
  kappa : H.κ = gain b
  degree : H.m = g.clock.totalDim / 2

section

variable (m : Windrose.Mixer g W.T.K)
variable (ℓ : lot m.b m.a m.w)
variable (hq : m.v.clear.p ∉ g.S₀)
variable (sd : g.setup.Strong m.v.clear.p)
variable (s : Clearance.Shelf g (W.scope m.v.clear hq))
variable (i : W.Rgov.Pad mainU)

abbrev ground :=
  g.plainLag (W.scope m.v.clear hq) 0 m.w.color

abbrev invoice :=
  m.pass.book W.toPallas hq mainU m.ramp (ground W m hq)

abbrev seat :=
  W.rSeat m.county m.ramp {i.card} i.data

abbrev box :=
  W.levelVisit m.v.clear hq sd ⟨m.v, []⟩ m.w.xy.shape m.w.color

variable (α : (seat W m i).Dancer)

@[instance_reducible]
def locate : Station W.toPalace mainU :=
  let k := m.w.color '' (m.w.xy.shape : Set Col)
  { P := (box W m hq sd).stay
    g := g.arcRise (W.scope m.v.clear hq)
    site := {
      t := ground W m hq
      θ := (invoice W m hq).tune ℓ.sign m.hue
      K := k
      salon := s.salon
      a := s.pantry.rate D k / 2 }
    i := i
    r := α }

end

/-- Era appointment geometry at the mixer.
The punch condition uses the mixer tier (it agrees with the threshold
at the plaza). For opening this appointment, only a voucher paying
at the high threshold is needed. -/
def Reaches : Prop :=
  ∀ m ℓ hq sd s i α,
    let H := locate W D m ℓ hq sd s i α
    m.a.Valid m.b →
    Nonempty m.w.Collimation →
    Mast W.Rgov m.v m.w i →
    s.Prepared R →
    s.salon.flare.Sparks →
    m.pass.Books W.toPallas hq mainU m.ramp (ground W m hq) D m.county ℓ.sign m.hue →
    (seat W m i).Voucher (invoice W m hq).toMood ℓ.sign m.hue 1 m.pass.hi m.pass.hi α →
    Pair.Illum.Punch (f := H.star) H.θ.pair mainU H.recd H.recipe (tier m.b m.w m.t.card).Wide →
    Geometry W D R H m.b

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Height
