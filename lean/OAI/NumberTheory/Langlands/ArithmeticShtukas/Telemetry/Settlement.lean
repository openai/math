module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Tender
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Fire
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.BadgerSale
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Episode.Wardrobe.Invite
import OAI.NumberTheory.Langlands.Clime
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Gala.Booking
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sash.Sale.Warranty

/-!
# Horizontal warmth and wage activation
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry

set_option autoImplicit false

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup _root_.Filter _root_.Topology
open Supply Emission Mountain Latitude Cache Probe Clearance

variable {F : Type} [Field F] [NumberField F] {g : Config F}
    [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
    [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
    {W : Hanger g} {I J : Type} {U : UFrame I} {V : UFrame J}
    {α : Preamble W}

variable {L : Daylight g.setup} [g.ValidBig]

private lemma Hearth.booked (h : Hearth α L U V) (d) (r) (claim : h.Treatment d r) :
    h.Booked d r :=
  h.gala.enroll (hosts claim) (g.strong _ h.z.hq) claim.q (fun _ => W.routes)
    (fun j hj => ⟨_, (claim.patron j hj).extend _, claim.claim j hj⟩)

open scoped Flume Shuttles
variable [HaveLocale] [Flume] [Shuttles]
  [∀ R : Wall.Roster, Wall.WTProgram R]
  {C : Census} {p : Townhall W.toAgora C}
variable [MoneyKit] [W.toPalace.Installed]

open Badger in
/-- Deployment activation from annual sales and terminal authority. -/
theorem settle
    {e : Ephemeris α}
    {dealer : Iris.Dealer g.setup}
    (ex : e.Exposed L)
    (gala : Gig.Gala W.toPalace L)
    (B : BoxOffice.Board)
    (applause : ∀ {I J : Type} {U : UFrame I} {V : UFrame J}
      (h : Hearth α L U V), Choreo.Applause L h.hut (p.slot h.z.q h.z.hq) dealer)
    (auth : ∀ d hd, (p.warranty d hd).tape.CargoAuth (W.fleet d.p) B)
    (sale : ∀ d hd, ∃ T, Lantern T ∧ (p.sash d hd).Sale (p.slot d hd) B T) :
    e.Warm dealer ∧ e.Wage p := by
  have flame : Fire α L p dealer := ⟨gala, @applause, Hearth.booked⟩
  refine ⟨flame.warm ex, Tender.wage (r := g.perAnnum α.D.σ) ?_ gala ex⟩
  intro I U s lit A V nb hc clear d
  obtain ⟨T, lantern, pay⟩ := sale s.q.d s.q.good
  have ward : s.hearth.ep.Wardrobe L (u := s.hearth.hut) (p.slot s.q.d s.q.good)
      (s.hearth.song d) 1 1 B s.hearth.streets A V (g.perAnnum α.D.σ)
      (s.scan p d) (s.scan p (!d)) :=
    pay.wardrobe ((lit.dawn d).mono fun _ => lantern.exact) hc clear
  have m := lit.treat d
  have air := (flame.enroll _ _ _ m).onAir
  have trade := ward.invite (flame.applause _) (auth _ _) air (Hearth.red m) (flame.ride s lit d)
  exact trade.outlook

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry
