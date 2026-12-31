module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Logbook
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Fare
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Seat.Beat

/-!
# Taking delivery of a year-aperture activation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry
open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Couture _root_.Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
  {W : Hanger g}
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply Emission Cuisine Tide Regional Mountain

namespace Preamble
variable (α : Preamble W)
  {X : WireSys W.bg.N} (P : Gig.Seat W.toPalace X U)
  (z : Gig.Booking W.toPallas (fun _ => X) U V)

abbrev song (d) := z.tune (α.flag d) α.b.colors

structure Treat (L : Daylight g.setup) (d)
    (r : ℚ → Recipe U (P.years.lamp P.m) (Anchor.Plaque g.setup)) : Prop where
  q : z.office.q = 1
  backs : P.Backs z.office
  red : (α.song z d).Red V z.T z.t 1 1
  patron (j) : 0 < j → P.Patron z.office L (α.song z d) j (α.rate d j)
  claim (j) : 0 < j → Choreo.Claim (P.career (α.pair d).face) P.buttons g.dimensions
    ((α.song z d).strait j) ((α.song z d).high j) (α.rate d j)
    (z.bill (α.flag d) α.b.colors j) (z.meeting (α.flag d) α.b.colors j) (r j)

abbrev sea (q : Aero.Pole g W.T.K) (I : Type) :=
  Wave g α.s α.q q.d I

abbrev invite (L : Daylight g.setup) (U : UFrame I) (q) (w : α.sea q I)
    (t : AlleyTerrain (W.scope q.d q.good)) :=
  (α.secondary (slotPrice g L W.scope) w).book W.toPallas q.good U (w.glow.pal α.b) t

end Preamble

namespace Ephemeris
variable {α : Preamble W}

structure Exposed (e : Ephemeris α) (L : Daylight g.setup) : Prop where
  r {I : Type} {U : UFrame I} {N} {x : α.Glow I} {p : α.RPack U} :
    α.Lit N x p → ∃ t, ∀ d,
      α.Treat (α.venue x p) (α.booking U x t) L d (e.rRoll d x p)
  hall {I : Type} {U : UFrame I} {b : Hop α U} :
    b.OK → ∃ t, ∀ d,
      α.Treat α.hallVenue (α.invitation b t) L d (e.gRoll d)
  sea {I : Type} {U : UFrame I} {q} {w : α.sea q I} {p : α.RPack U} :
    w.OK U → α.Lit 0 w.glow p → ∃ t, ∀ d,
      α.Treat (α.venue w.glow p) (α.invite L U q w t) L d (e.rRoll d w.glow p)

end Ephemeris
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry
