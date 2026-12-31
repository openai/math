module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Heat
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Exposed
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Gala
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Seat.Broadcast
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Episode.Enrollment
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Big
public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.Hallway.Done.Adjust
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Draw

/-!
# Single deployment

Draw last; horizontal appointment at Era aperture. A common deployment,
hence a common voucher journey, for both orientations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry

set_option autoImplicit false

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup _root_.Filter _root_.Topology
open Supply Emission Mountain Latitude Cache Probe Clearance

variable {F : Type} [Field F] [NumberField F] {g : Config F}
    [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
    [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
    {W : Hanger g} {I J : Type} {U : UFrame I} {V : UFrame J}
    {α : Preamble W}

structure Hearth (α : Preamble W) (L : Daylight g.setup)
    (U : UFrame I) (V : UFrame J) where
  gala : Gig.Gala W.toPalace L
  X : WireSys W.bg.N
  P : Gig.Seat W.toPalace X U
  z : Gig.Booking W.toPallas (fun _ => X) U V
  c : Multiplier

namespace Hearth

variable [g.ValidBig] {L : Daylight g.setup} (h : Hearth α L U V)

abbrev office := h.z.office.extend (Draw.after V)
abbrev span := Draw.width (fun _ : J => h.c)
abbrev ep := h.P.ep h.office h.span
abbrev song (d) := α.song h.z d
abbrev dial (d) := (h.song d).player (o := h.z.o) 1 1
abbrev journey := h.P.journey h.office h.span

abbrev crew := Crew.mk h.P.years h.P.buttons (fun _ => W.routes)
abbrev pack := Pack.mk (S := (W.bg.script g.setup h.X).theme I) h.P.deck h.P.m

abbrev hut := Gig.hut W.toPalace h.z.l
  (h.gala.pol (g.strong _ h.z.hq) h.z.q.eval)
abbrev streets : h.ep.Streets h.hut :=
  fun _ => W.highway _ _
abbrev camp := h.ep.crew h.hut h.streets

abbrev Rol := Roll g.setup h.P.years U h.P.m
abbrev Treatment (d) (r : h.Rol) :=
  α.Treat h.P h.z L d r

abbrev order (r : h.Rol) (d : Bool) : Bids (Worth.Mask g.setup) h.crew U h.pack.m :=
  Mountain.Roll.bids r (h.song d).w

abbrev Booked (d) (r : h.Rol) :=
  h.ep.Enrollment L h.hut (h.song d) h.crew h.journey ⊤ h.P.A h.pack r

variable {h} {d : Bool} {r : h.Rol} (m : h.Treatment d r)
include m

omit [g.ValidBig] in
lemma hosts : h.P.Hosts h.office h.span :=
  m.backs.hosts (.of_forall (Draw.tendsto V _))

omit [g.ValidBig] in
lemma red : (h.song d).Red (Draw.frame V) h.ep.T h.ep.t 1 1 := by
  obtain ⟨e,n,ae⟩ := m.red.copies
  exact ⟨m.red.left, m.red.right, ⟨e, n, (Draw.after V).tendsto.eventually ae⟩, m.red.rational⟩

omit [g.ValidBig] in
lemma ok (shape : ∀ a ∈ h.P.deck, a.shape = h.ep.f) : h.pack.Ok ⊤ h.P.A h.ep.f := by
  have seated := m.backs.seated
  exact ⟨⟨seated.under.valid, seated.under.valid.tempo, shape, seated.under.nonempty⟩, seated.ok⟩

lemma adjusts [W.toPalace.Installed] :
    h.journey.Adjusts h.crew.streets h.streets :=
  (hosts m).performance.done.adjusts_poster

end Hearth

variable {L : Daylight g.setup}

/-- Secondary deployment. -/
structure Shore (α : Preamble W) (L : Daylight g.setup) (U : UFrame I) where
  gala : Gig.Gala W.toPalace L
  q : Aero.Pole g W.T.K
  w : α.sea q I
  t : Regional.AlleyTerrain (W.scope q.d q.good)
  i : W.Rgov.Pad U
  c : Multiplier

namespace Shore

variable (s : Shore α L U)

abbrev hearth : Hearth α L U U :=
  ⟨s.gala,_,α.venue s.w.glow (α.seat s.i),α.invite L U s.q s.w s.t,s.c⟩

abbrev l := W.scope s.q.d s.q.good
abbrev ridge := spur s.i

variable (e : Ephemeris α)

abbrev roll (d : Bool) : s.hearth.Rol :=
  e.rRoll d s.w.glow (α.seat s.i)

abbrev bids (d) :=
  e.rBids d s.w.glow (α.seat s.i)

structure Lit : Prop where
  ok : s.w.OK U
  seated : Seated α.b 0 s.w.glow s.i
  treat (d) : s.hearth.Treatment d (s.roll e d)

variable [g.ValidBig]

/-- Deployment route, common to both orientations. -/
abbrev voyage :=
  Voyage.sendOff (d := s.hearth.camp) (c := α.rCrew I)
    s.hearth.journey (s.hearth.ep.patch s.hearth.hut)
    (Choreo.Episode.diagonal (Draw.frame U)) s.hearth.ep.f s.ridge (s.hearth.ep.stop s.hearth.hut)

end Shore

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry
