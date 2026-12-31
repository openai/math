module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Night
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Preamble.Program
import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Blueprint.Transmit

/-!
# Booking assignments at the outset

Two independent reservations at primary bookings, one contact
and one unary. Both are through the same bookings; both prescriptions
stay put even in the hall with arbitrary qualified outgoing flight.
Thus we can also use the reservations together. Get quote and clarity.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry
open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Couture _root_.Filter _root_.Topology
open Supply Regional Cuisine Tide Emission

private lemma reserve {β : Type*} [Nonempty β] {P : Prop} {Q : β → Prop}
    (h : P → ∃ b, Q b) : ∃ b, P → Q b := by
  by_cases p : P
  · obtain ⟨b, hb⟩ := h p
    exact ⟨b, fun _ => hb⟩
  · exact ⟨Classical.ofNonempty, fun hp => (p hp).elim⟩

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
  {W : Hanger g} {α : Preamble W} {L : Daylight g.setup}
  {I J : Type} {U : UFrame I} {V : UFrame J}

open UV

namespace Ephemeris
variable {e : Ephemeris α}

structure Opened (e : Ephemeris α) (L : Daylight g.setup) : Prop where
  rooted : α.Rooted L
  seeded : e.Seeded
  plan (d j) : e.plan d j = α.program L d j
  r {I : Type} {U : UFrame I} {x : α.Glow I} {p : α.RPack U} {N} :
    α.Lit N x p → ∀ d j, 0 < j →
      α.Paper (α.venue x p) (α.nearRun x) d j (e.r d j x p).toStripPair
  hall {I : Type} {U : UFrame I} {b : Hop α U} {t} :
    b.OK → α.Cloud U b.x t → ∀ d j, 0 < j →
      α.Paper α.hallVenue (α.invitation b t).run d j (e.hall d j).toStripPair

lemma Opened.addresses (h : e.Opened L) : e.Addresses where
  r lit d j pos := h.rooted.lamps (h.r lit d j pos)
  hall sun d j pos := by
    obtain ⟨I, U, b, ok⟩ := sun
    obtain ⟨t, sky⟩ := h.rooted.sky (ok.bright 0).good
    exact h.rooted.lamps (h.hall ok sky d j pos)

lemma Opened.quoted [StandardLaw] (h : e.Opened L) (iv : Ivory W L) : e.Quoted where
  reserves d j _ := by
    rw [h.plan]
    exact h.rooted.reserves iv d j
  r lit d j pos := by
    rw [h.plan]
    obtain ⟨t, sky⟩ := h.rooted.sky lit.good
    exact h.rooted.quote (h.rooted.concert iv lit sky d pos)
      (h.seeded.r lit sky d j pos) (h.r lit d j pos)
      (Preamble.Cloud.paint sky d) (Preamble.Cloud.lid sky lit.late d)
  hall sun d j pos D := by
    rw [h.plan]
    obtain ⟨I, U, b, ok⟩ := sun
    obtain ⟨t, sky⟩ := h.rooted.sky (ok.bright 0).good
    obtain ⟨n, hn⟩ := (α.depth_limit.eventually (eventually_ge_atTop D)).exists
    exact (h.rooted.quote (h.rooted.concert_hall iv ok sky d pos)
      (h.seeded.hall ok sky d j pos) (h.hall ok sky d j pos)
      (Preamble.Cloud.paint sky d) (Preamble.Cloud.lid sky (ok.bright n).late d)).le hn

lemma Quoted.clear (q : e.Quoted) : e.Clear where
  r bright d j pos := by
    have t := q.r (bright 0) d j pos
    refine Blueprint.translucent (q.reserves d j pos) t.base t.fee fun D _ => ?_
    obtain ⟨n, hn⟩ := q.until D
    exact (hn (bright n) d j pos).quota
  hall sun d j pos := by
    have t := q.hall sun d j pos
    exact Blueprint.translucent (q.reserves d j pos) (t 0).base (t 0).fee fun D _ => (t D).quota

end Ephemeris

namespace Preamble.Rooted

variable (rt : α.Rooted L) (a : AmberLaw W L) (iv : Ivory W L)
include rt a iv

private lemma near (x : α.Glow I) (p : α.RPack U) (d j) :
    ∃ b : Payload α U ((W.Rgov.years I).lamp p.m), α.Lit 0 x p ∧ 0 < j →
      α.Paper (α.venue x p) (α.nearRun x) d j b.toStripPair ∧
        ∀ t, α.Cloud U x t → α.Voucher (α.venue x p) (α.booking U x t).toMood d j b.k := by
  refine reserve ?_
  rintro ⟨lit, pos⟩
  obtain ⟨k, vk⟩ := dancing rt a lit d pos
  obtain ⟨t, sky⟩ := rt.sky lit.good
  obtain ⟨Q, paper⟩ := (rt.concert iv lit sky d pos).exists_bundle
  exact ⟨⟨Q, k⟩, paper, vk⟩

variable [StandardLaw]

private lemma far (d j) :
    ∃ c : Payload α mainU ((α.G.years _).lamp α.hall.data), α.Sunny ∧ 0 < j →
      ∀ {I : Type} {U : UFrame I} {b : Hop α U} {t}, b.OK → α.Cloud U b.x t →
        α.Paper α.hallVenue (α.invitation b t).run d j c.toStripPair ∧
          α.Voucher α.hallVenue (α.invitation b t).toMood d j c.k := by
  refine reserve ?_
  rintro ⟨sun, pos⟩
  obtain ⟨k, vk⟩ := dancing_hall rt a sun d pos
  obtain ⟨Q, paper⟩ := rt.paper_hall iv sun d pos
  exact ⟨⟨Q, k⟩, fun ok sky => ⟨paper ok sky, vk ok sky⟩⟩

lemma opens : ∃ e : Ephemeris α, e.Opened L := by
  refine ⟨⟨α.program L, fun d j _ _ x p => (rt.near a iv x p d j).choose,
    fun d j => (rt.far a iv d j).choose⟩, rt, ⟨?_, ?_⟩, fun _ _ => rfl, ?_, ?_⟩
  · intro I U N x p t lit sky d j pos
    exact ((rt.near a iv x p d j).choose_spec ⟨lit.mono N.zero_le, pos⟩).2 t sky
  · intro I U b t ok sky d j pos
    exact ((rt.far a iv d j).choose_spec ⟨ok.sunny, pos⟩ ok sky).2
  · intro I U x p N lit d j pos
    exact ((rt.near a iv x p d j).choose_spec ⟨lit.mono N.zero_le, pos⟩).1
  · intro I U b t ok sky d j pos
    exact ((rt.far a iv d j).choose_spec ⟨ok.sunny, pos⟩ ok sky).1

end Preamble.Rooted

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry
