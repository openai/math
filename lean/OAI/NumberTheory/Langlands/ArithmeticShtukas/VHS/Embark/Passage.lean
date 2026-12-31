module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS.Embark
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Episode.Travelogue
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Townhall.Desk

/-!
# Journey through a billed itinerary
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
open Supply Latitude Mountain Clearance
open Tempest

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]


  {W : Hanger g} {S : Finset Nat.Primes} {h : Stage g.d.N} {hs : h.size < g.d.N}
  {I : Type} {U : UFrame I}

open Vice Cumulus Choreo

namespace Embark

variable (q : Embark W S h hs U)


abbrev team := (q.ep.crew q.hut :) q.streets

abbrev sheet {c : Census} (y : Townhall W.toAgora c) :=
  (q.ep.order (u := q.hut) q.D (y.slot q.d q.hd) q.tune :) q.streets

abbrev voyage :=
  Voyage.sendOff (c := q.crew) (d := q.team) q.lift.jump
    (q.ep.patch q.hut) (Episode.diagonal q.V) q.ep.f q.i (q.ep.stop q.hut)

variable [TravelKit]

abbrev Recital {c : Census} (y : Townhall W.toAgora c) (d : Iris.Dealer g.setup) :=
  Applause q.D q.hut (y.slot q.d q.hd) d

variable {c : Census} {y : Townhall W.toAgora c} {d : Iris.Dealer g.setup}

variable {q}

theorem SetSail.depart [TicketKit] (s : q.SetSail) (app : q.Recital y d) :
    q.xyTemp.Afloat g.setup q.crew U q.i.data q.grants (q.P.t.meter q.P.D) ∧
      q.xyTemp.Ride g.setup q.voyage q.grants (q.sheet y) :=
  (s.enroll (fun air pos => (app.encore air pos).toTroupe)).sendOff app s.red q.streets s.adjusts s.ok

end Embark
end OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS
