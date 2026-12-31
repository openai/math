module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Ivory
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Bureau
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.OpenYear
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Seat.Password
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Seat.Beat
public import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Vera
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Big

/-!
# Ingredients for the horizontal Ivory Law
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open LatticeModifications

open ArithmeticIntersections Arith FundamentalCurve GlobalLanglandsGroup
open _root_.Filter Supply Stereo Cuisine Tide Emission Anchor
open Regional Gig

variable {F : Type} [Field F] [NumberField F]
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
  {g : Config F}
  {W : Hanger g} {L : Daylight g.setup}

structure Invites (L : Daylight g.setup)
    {I J : Type} {U : UFrame I} {V : UFrame J} {X : WireSys W.bg.N}
    (P : Seat W.toPalace X U) (z : Booking W.toPallas (fun _ => X) U V)
    (s : Sign) (fc : Col → g.clock.Color) (j : ℚ) : Prop where
  backs : P.Backs z.office
  patron : P.Patron z.office L (z.tune s fc) j (rate g.clock s fc j)

/-- Inputs at Era. -/
structure Crew (W : Hanger g) (L : Daylight g.setup) : Prop where
  big : g.ValidBig
  secant : W.T.SecantLaws
  bureau : Bureau W.toPalace L
  songs : Songs W
  house : Playhouse g.setup W.bg W.good
  treaty : Notary.Treaty L W.good
  year : W.YearReady
  vera (q : Donor W.T.K) (hq) : Almanac.Vera (W.o q hq) (W.scope q hq)
  seat {I : Type} {U : UFrame I} {c x} {d : Deck U} {m s j} :
    RRoom W c x d m s j → (W.rSeat c x d m).Seated
  r {I : Type} {U : UFrame I} {c x} {d : Deck U} {m} {p : Pass g W.T.K I} {hq t s fc j} :
    RRoom W c x d m s j →
    p.Books W.toPallas hq U x t L c s fc →
    Invites L (W.rSeat c x d m) (p.book W.toPallas hq U x t) s fc j
  g {I J : Type} {U : UFrame I} {V : UFrame J}
    {S r x} {d : Deck U} {m} {a : Glade g W.T.K} {hq} {b : U.Branch V} {k t s fc j} :
    GRoom W S r x d m s j →
    a.Books W.toPallas S r hq x b k t L s fc →
    Invites L (W.gSeat S r x d m) (a.book W.toPallas S r (W.τ r) hq x b k t) s fc j

end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV
