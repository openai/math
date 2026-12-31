module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Hearth
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Applause
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.TravelKit.Travel
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Townhall.Desk
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Signal
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Episode.Travelogue

/-!
# Activation through deployment

First for arbitrary horizontal deployment; then for primary warmth,
and for secondary rides. `Fire` will come from the calendar.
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

variable [TravelKit] [g.ValidBig] {L : Daylight g.setup} {C : Census}
  {p : Townhall W.toAgora C} {dealer : Iris.Dealer g.setup}

abbrev Hearth.row (h : Hearth α L U V) (p : Townhall W.toAgora C) (d : Bool) :=
  h.ep.order (u := h.hut) L (p.slot h.z.q h.z.hq) (h.song d) h.streets

structure Fire (α : Preamble W) (L : Daylight g.setup) (p : Townhall W.toAgora C)
    (dealer : Iris.Dealer g.setup) : Prop where
  gala : Gig.Gala W.toPalace L
  applause {I J : Type} {U : UFrame I} {V : UFrame J} (h : Hearth α L U V) :
    Choreo.Applause L h.hut (p.slot h.z.q h.z.hq) dealer
  enroll {I J : Type} {U : UFrame I} {V : UFrame J} (h : Hearth α L U V) (d) (r) :
    h.Treatment d r → h.Booked d r

variable (flame : Fire α L p dealer) [W.toPalace.Installed]


namespace Fire

include flame

private lemma burn (h : Hearth α L U V) (d) (r) (m : h.Treatment d r)
    (ok : h.pack.Ok ⊤ h.P.A h.ep.f) :
    (h.dial d).Afloat g.setup h.crew U h.pack.m (h.order r d)
        ((h.song d).card.meter (h.song d).D) ∧
    ∀ bid, Contract dealer h.z.q.p (h.song d).D bid →
      (h.dial d).Smoke h.crew U h.pack.m (h.order r d) (h.song d).D bid := by
  have app := flame.applause h
  have red := Hearth.red m
  have E := flame.enroll h d r m
  obtain ⟨k, fits⟩ := E.era.route ok
  have pair := E.parcel app red h.streets (Hearth.adjusts m) fits
  exact ⟨pair.1,fun _ => app.smoke E.onAir red pair.2⟩


variable {e : Ephemeris α}

/-- Primary deployments. -/
lemma warm (ex : e.Exposed L) : e.Warm dealer where
  r {I} {U} {x} {p} _ lit d := by
    obtain ⟨t,m⟩ := ex.r lit
    let h : Hearth α L U U :=
      ⟨flame.gala, _, α.venue x p, α.booking U x t, ⟨1,one_pos⟩⟩
    have paid := flame.burn h d (e.rRoll d x p) (m d) lit.ok
    exact ⟨paid.1, paid.2⟩
  hall sunny d := by
    obtain ⟨I,U,b,ok⟩ := sunny
    obtain ⟨t,m⟩ := ex.hall ok
    let h : Hearth α L mainU U :=
      ⟨flame.gala, _, α.hallVenue, α.invitation b t, ⟨1,one_pos⟩⟩
    have ht : h.Treatment d (e.gRoll d) := m d
    have shape : ∀ a ∈ h.P.deck, a.shape = h.ep.f := by
      intro a ha
      rw [Finset.mem_singleton.mp ha]
      rfl
    have paid := flame.burn h d (e.gRoll d) ht (Hearth.ok ht shape)
    exact ⟨paid.1, paid.2⟩

/-- Explicit journey in the secondary case. -/
lemma ride (s : Shore α L U) (lit : s.Lit e) (d : Bool) :
    (α.dial d).Ride g.setup s.voyage (s.bids e d)
      (s.hearth.row p d) := by
  have m := lit.treat d
  have ok : (s.ridge.pack s.hearth.ep.f).Ok ⊤ s.hearth.P.A s.hearth.ep.f :=
    (Preamble.lit lit.seated).ok
  exact ((flame.enroll s.hearth d _ m).sendOff (flame.applause s.hearth) (Hearth.red m)
    s.hearth.streets (Hearth.adjusts m) ok).2

end Fire

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry
