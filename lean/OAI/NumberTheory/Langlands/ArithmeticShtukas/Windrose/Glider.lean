module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Nacelle
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Aura
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Seat.Voucher
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Books

/-!
# Glider: a horizontal broker

The horizontal broker accredits profile rations and can even serve at
any specified booking over the campaign. Reservations at the primary
sensor campaign will count as issued.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Couture Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
  {W : Hanger g}

set_option backward.isDefEq.lazyProjDelta false

namespace Glider

open Supply Aero Gig Regional Anchor

variable (W) (L : Daylight g.setup)
variable (b : Spark g) {q p : Aero.Pole g W.T.K} (a : Pilot q p)

/-- Voucher at any visible sign in this campaign. -/
abbrev marked {w : Coord g} (l : lot b a w) (z : Coord g)
    (pass : Pass g W.T.K MainIdx) (e : List (Visit g W.T.K))
    (d : Deck mainU) (m : W.windrose.Logs)
    (hq : pass.v.d.p ∉ g.S₀) (t : AlleyTerrain (W.scope pass.v.d hq)) :
    W.windrose.Portion m (Plaque g.setup) → Prop :=
  (W.rSeat (region a.v e) (z.xy.ramp MainIdx) d m).Voucher
    (pass.book W.toPallas hq mainU (z.xy.ramp MainIdx) t).toMood
    l.sign (pigment a.v z) 1 pass.hi pass.hi

def broker : W.windrose.Broker b a (Plaque g.setup) where
  pr := slotPrice g L W.scope
  area := Anchor.area
  «seal» w P r :=
    ∃ l : lot b a w, ∃ hq t,
      P.pass.Books W.toPallas hq mainU (w.xy.ramp MainIdx) t L
        (region a.v P.extra) l.sign (pigment a.v w) ∧
      marked W b a l w P.pass P.extra {P.i.card} P.i.data hq t r

def Serves : Prop :=
  ∀ b q p (a : Pilot q p), a.Valid b →
    (broker W L b a).Accredits ∧
    ∀ w (P : Profile W.windrose.gov) (h : Profile.Ready P (broker W L b a).pr b a w) hq t,
      P.pass.Books W.toPallas hq mainU (w.xy.ramp MainIdx) t L
        (region a.v P.extra) h.land.sign (pigment a.v w) →
      ∃ r, (broker W L b a).Issued w P r ∧
        marked W b a h.land w P.pass P.extra {P.i.card} P.i.data hq t r

end Glider
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose
