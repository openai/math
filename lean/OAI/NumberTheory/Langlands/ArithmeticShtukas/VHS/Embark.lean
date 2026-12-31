module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.YawlPremiere
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS.Onboard
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Episode.Enrollment
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS.Pot

/-!
# Appointment enrollment under era wages

Take the exact booking itinerary used for billing the era
fold (`Service.Bonus`). A particular crossing is parameterized
by an orientation, widths, era donor and station, and
uses one and the same voyage across prices.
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


structure Embark (W : Hanger g) (S : Finset Nat.Primes)
    (h : Stage g.d.N) (hs : h.size < g.d.N) {I : Type} (U : UFrame I) where
  c : Cumulus W S h hs
  P : Pact W S (h.next hs)
  D : Daylight g.setup
  b : Spark g
  d : Donor W.T.K
  hd : d.p ∉ g.S₀
  ha : d.p ∉ S
  pol : (W.act d hd).Polished
  i : Node (W.G S (h.next hs)) U
  ι : Bool
  w : I → Multiplier
  ν : I → Multiplier

namespace Embark
variable (q : Embark W S h hs U)

abbrev V := frame q.d.p (px h hs) U q.c.U q.ν
abbrev course := path q.d.p (px h hs) U q.c.U q.ν
abbrev lift :=
  q.c.hoist q.d q.hd q.ha (logbook q.ν)
    (path q.d.p (px h hs) U q.c.U q.ν) q.w (width q.w q.ν)
abbrev ep := q.lift.ep q.b

abbrev hut := Gig.hut W.toPalace (e := q.d.eval) (W.scope q.d q.hd) q.pol

abbrev streets : q.ep.Streets q.hut := fun _ => W.highway q.d.p q.d.eval
abbrev crew := shift q.c q.w
abbrev grants := q.P.grant q.c q.b q.ι q.i q.w
abbrev xyTemp := q.P.temp q.b q.ι
abbrev tune := q.P.toGear.tune q.b W.toPallas q.hd q.ι
abbrev plot := patch (I := I) q.b (W.G S (h.next hs))
abbrev pack := Ridge.pack q.i q.ep.f

abbrev roll : Mountain.Roll g.setup q.crew.years U q.i.data :=
  (q.P.issue U q.c.d.vert q.w).recipe q.i.data q.ι

structure SetSail : Prop where
  light : q.c.Light
  premiere : q.P.Premiere q.b q.D q.c
  pay : q.P.toGear.Pays q.b W.toPallas q.D q.hd
  stem : Stem q.b _ q.i
  valid : Rush.tempo.Valid

namespace SetSail

variable {q} (s : q.SetSail)
include s

lemma ok : q.pack.Ok ⊤ q.plot q.ep.f := s.stem

lemma here : Here q.b (W.G S (h.next hs)) q.pack.deck q.i.data :=
  s.stem

lemma landed : letI := q.c.can; q.lift.Landed q.ha :=
  s.light.direct _ _ _ (timing ..)

lemma adjusts : q.lift.jump.Adjusts q.crew.streets q.streets :=
  letI := q.c.can
  s.landed.adjusts _

lemma air : q.ep.OnAir q.D q.tune :=
  letI := q.c.can
  s.pay.onAir _ (projects s.landed.toGuided) s.valid

lemma red : q.tune.Red q.V q.ep.T q.ep.t q.xyTemp.X.ray q.xyTemp.Y.ray :=
  s.pay.red _

-- `(… :)` below to settle implicit arguments, speeding unification at `jump`.
lemma era : (q.ep.Era q.hut q.crew (b := Rush.staged q.course) :)
     q.lift.jump ⊤ q.plot q.tune :=
  letI := q.c.can
  Episode.era s.air
    (s.landed.finale s.pay.zone.short q.b.sub_union)
    rfl rfl rfl

theorem enroll [TicketKit] (scala : Scala q.D q.hut) :
    (q.ep.Enrollment q.D q.hut q.tune q.crew (b := Rush.staged q.course) :)
      q.lift.jump ⊤ q.plot q.pack q.roll where
  onAir := s.air
  era := s.era
  whole _ pos := (scala s.air pos).primary rfl
  ready := (s.premiere.floats.current U .vert q.w).ready s.here q.ι
  active _ pos := (s.premiere.floats.current U .vert q.w).active s.here q.ι pos
  enter _ pos _ op air _ low :=
    letI := q.c.can
    ⟨enclosed s.landed.toGuided _ _,
      s.premiere.book .vert s.here s.pay s.landed q.pol q.ι _ pos _ _ op air _ low⟩

end SetSail
end Embark
end OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS
