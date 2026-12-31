module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Logbook
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Thermo.Anchor
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Smoke
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Thermo.Buoy
public import OAI.NumberTheory.Langlands.Meter
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Latitude.Contract.Bid

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry

set_option autoImplicit false

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup _root_.Filter _root_.Topology
open Supply Emission Mountain Latitude Cache Probe Clearance

variable {F : Type} [Field F] [NumberField F] {g : Config F}
    [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
    [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
    {W : Hanger g} {I : Type} {U : UFrame I}
    {α : Preamble W}

namespace Preamble

abbrev meter (α : Preamble W) := α.card.meter α.D

omit [VelocityKit] [Reamp] in
theorem motor (α : Preamble W) (d : Bool) : (α.dial d).Motor g.setup α.w :=
  ⟨α.dial_ready d, α.w_pos⟩

variable [MintLaw] [DG.RoofLaw] [PricingAPI] {T : Theme I}

structure Hot (α : Preamble W) (dealer : Iris.Dealer g.setup) (d : Bool)
    (c : Crew W.bg.N.op T) (U : UFrame I) (m : T.Records)
    (b : Bids (Worth.Mask g.setup) c U m) : Prop where
  afloat : (α.dial d).Afloat g.setup c U m b α.meter
  smoke (bid) : Contract dealer α.q.p α.D bid → (α.dial d).Smoke c U m b α.D bid

end Preamble

namespace Ephemeris

abbrev rBids (e : Ephemeris α) (d : Bool) (x : α.Glow I) (p : α.RPack U) :
    Bids (Worth.Mask g.setup) (α.rCrew I) U p.m :=
  Mountain.Roll.bids (e.rRoll d x p) α.w

abbrev gBids (e : Ephemeris α) (d : Bool) :
    Bids (Worth.Mask g.setup) α.gCrew mainU α.hall.data :=
  Mountain.Roll.bids (e.gRoll d) α.w

variable {L : Daylight g.setup} {e : Ephemeris α}

lemma Accepted.anchor (h : e.Accepted L) {x : α.Glow I} {p : α.RPack U} {N}
    (lit : α.Lit N x p) (d : Bool) :
    (α.dial d).Anchor (S := g.setup) (α.rCrew I).years U (α.rCrew I).p p.m (e.rRoll d x p) :=
  ⟨h.rooted.ready lit d, h.active lit d⟩

lemma Accepted.anchorHall (h : e.Accepted L) (sun : α.Sunny) (d : Bool) :
    (α.dial d).Anchor (S := g.setup) α.gCrew.years mainU α.gCrew.p α.hall.data (e.gRoll d) :=
  ⟨h.rooted.readyHall d, h.activeHall sun d⟩

variable [MintLaw] [DG.RoofLaw] [PricingAPI]

/-- Authority through primary appointments (at both orientations). -/
structure Warm (e : Ephemeris α) (dealer : Iris.Dealer g.setup) : Prop where
  r {I : Type} {U : UFrame I} {x : α.Glow I} {p : α.RPack U} {N} :
    α.Lit N x p → ∀ d,
    α.Hot dealer d (α.rCrew I) U p.m (e.rBids d x p)
  hall :
    α.Sunny → ∀ d,
    α.Hot dealer d α.gCrew mainU α.hall.data (e.gBids d)

end Ephemeris

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry
