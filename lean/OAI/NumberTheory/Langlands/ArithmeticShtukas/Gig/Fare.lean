module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Seat.Password
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Fair
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Big
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Outlet
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Rate
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Agora.Depot
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Tune.Forecast

/-!
# Actual and posted rates

At a fair visit the actual fee equals root rate times annual scale
(two active slots).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
open ArithmeticIntersections Arith LatticeModifications Supply Clearance Latitude Regional WireSys Choreo

variable {F : Type} [Field F] [NumberField F]
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {g : Config F} {I J : Type} {U : UFrame I} {V : UFrame J}

variable {W : Pallas g} {X : I → WireSys W.bg.N}

namespace Signal
variable {D : Daylight g.setup}
  {d : Deck U} {f : Face} {sched : I → Schedule g.clock}
  {s : Sign} {fc : Col → g.clock.Color}

variable {z : Signal W} {b : U.Branch V} {T : J → z.Track}

lemma Fair.rate (h : z.Fair D d f sched s fc b T)
    (j : ℚ) (x : PIT.Qty) :
    z.bill s fc j x = g.clock.vol z.δ ^ 2 * Gig.rate g.clock s fc j x := by
  rw [← rate_shift]
  calc
    _ = Gig.rate g.clock s z.t.colors j x := by
      change ((z.tune s fc).dial j).price z.t x = _
      have vel : (z.tune s fc).w = g.clock.speed (z.t.colors s.left) := by
        rw [h.paints _ (h.sky.sub (z.tune s fc).left_mem)]
        rfl
      rw [Tune.price_eq_fee,vel]
      rfl
    _ = _ := rate_color fun _ i => h.paints _ (h.sky.sub i)

end Signal
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig

/-! # Booking office alignment -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
open ArithmeticIntersections Arith LatticeModifications Supply Clearance Latitude Regional WireSys Choreo

variable {F : Type} [Field F] [NumberField F]
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {g : Config F} {I J : Type} {U : UFrame I} {V : UFrame J}

variable (W : Agora g) {X : WireSys W.bg.N} {P : Seat W.toPalace X U}
  {z : Booking W.toPallas (fun _ => X) U V}
  {D : Daylight g.setup}
  {s : Sign} {fc : Col → g.clock.Color}

lemma Booking.credential
    (h : z.Calm D P.deck P.f P.sched s fc)
    (c : P.deck.Covers s.pair.face) :
    P.Credential z.office D (z.tune s fc) :=
  ⟨h.toBreeze,c⟩

lemma Booking.normal
    (h : z.Calm D P.deck P.f P.sched s fc) (j : ℚ) :
    z.office.Normal (z.tune s fc) j (rate g.clock s fc j) :=
  h.rate j

lemma Booking.patron [g.ValidBig]
    (h : z.Calm D P.deck P.f P.sched s fc)
    (c : P.deck.Covers s.pair.face) {j} (pos : 0 < j) :
    P.Patron z.office D (z.tune s fc) j (rate g.clock s fc j) :=
  ⟨g.strong _ z.hq,Booking.credential W h c,pos,h.rate j⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig

/-! # Funding calm eras -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
open ArithmeticIntersections Arith LatticeModifications Supply Clearance Latitude Regional WireSys Choreo

variable {F : Type} [Field F] [NumberField F]
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {g : Config F} {I J : Type} {U : UFrame I} {V : UFrame J}

variable {W : Pallas g} {X : I → WireSys W.bg.N}

open Stereo Oasis Theme
variable {D : Daylight g.setup}
  {d : Deck U} {f : Face} {sched : I → Schedule g.clock}
  {s : Sign} {fc : Col → g.clock.Color}

variable [VelocityKit.{0}] [Serre.Available.{0}]
  {G : Foundry W.bg g.setup} {L : G.Shop}
  {Y : I → WireSys W.bg.N}
  {A : (W.bg.theme g.setup Y).Patch}
  {K : Career L U Y}

lemma Mood.Calm.funds [g.ValidBig]
    {z : Mood W X} (h : z.Calm D d f sched s fc)
    (a : Agency W.toAtrium D)
    (u : d.Under f) (c : d.Covers s.pair.face)
    (fuel : A.Fueled U (W.bg.fuel g.setup) sched)
    (ok : A.OK d K.m) (face : K.f = s.pair.face)
    {j} (pos : 0 < j) :
    K.Funded (z.meeting s fc j) D d.epoch z.n (z.dial s fc j).High
      (z.bill s fc j) :=
  a.fund (g.strong _ z.hq) (h.checkout pos) u c fuel ok face

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
