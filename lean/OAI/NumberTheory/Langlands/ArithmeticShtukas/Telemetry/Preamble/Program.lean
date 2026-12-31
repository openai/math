module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Preamble.ClearSky
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Reservations
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Ivory
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Spinner

/-!
# One program, through all angles of reach

Put program at a dial common across primary appointments.
For each booking qualify for Ivory; use the same paper through
changes of angle at the hall. For quote combine at a booking
with the contact voucher; depth match against lids buys quota.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry
open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Couture _root_.Filter _root_.Topology
open Supply Regional Cuisine Tide Emission

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
  {W : Hanger g} {α : Preamble W} {L : Daylight g.setup}
  {I J : Type} {U : UFrame I} {V : UFrame J} {N : ℕ} {d : Bool} {j : ℚ}

open UV

namespace Preamble

variable (α)

omit [VelocityKit] [Reamp] in
abbrev melody (d : Bool) : Choreo.Tune α.l (g.slot α.l) :=
  ⟨(α.pair d), (α.flag d).left, (α.flag d).right, Regional.cradle g α.l,
    g.clock.speed (g.clock.shift 0 (α.b.colors (α.flag d).left)), α.D, α.card, α.card.g⟩

omit [VelocityKit] [Reamp] in
abbrev key (d) (j : ℚ) := (α.melody d).dial j

abbrev outpost := W.o α.q α.pole.good

abbrev program (L : Daylight g.setup) (d) (j : ℚ) :=
  UV.circular α.outpost L (W.act α.q α.pole.good).ask
    (α.key d j) α.base α.b.colors (g.lids α.q.p)

variable {α}

lemma Rooted.pitch (rt : α.Rooted L) (d j) :
    α.origin j = UV.origin (α.key d j) α.base := by
  change UV.Origin.mk α.cradle α.ρ j (α.origin j).w = _
  rw [rate_w α d, rt.cradle_eq, rt.ρ_eq]
  rfl

lemma Rooted.reserves (rt : α.Rooted L) (iv : Ivory W L) (d j) :
    (α.program L d j).Good (α.origin j) (α.strait d j) := by
  rw [rt.pitch d j]
  exact iv.catalog α.q α.pole.good (α.key d j) α.base α.b.colors (g.lids α.q.p)
    (Sunup.base_pos _) (g.slotNest_shines α.l)

open Anchor

abbrev TapeRun (α : Preamble W) (X : WireSys W.bg.N) (I : Type) :=
  Mission.Run (fun _ : I => X) α.outpost α.l (fun _ => g.slot α.l)

section

variable {X : WireSys W.bg.N}
  (α : Preamble W)
  (P : Gig.Seat W.toPalace X U)
  (r : α.TapeRun X I)

abbrev Paper (d j)
    (b : StripPair α.l U (P.years.lamp P.m)) :=
  Bundle (α.key d j) α.base (P.career (α.pair d).face) r b

abbrev Concert (L : Daylight g.setup) (t : α.Sky)
    (z : Gig.Mood W.toPallas (fun _ : I => X)) (d j) :=
  UV.Display L (W.act α.q α.pole.good).ask (α.key d j) α.base
    (P.career (α.pair d).face) r t (α.rate d j) (α.Voucher P z d j)

variable {α P r}
  {b : Payload α U (P.years.lamp P.m)}

lemma Rooted.pages (rt : α.Rooted L)
    (h : α.Paper P r d j b.toStripPair) :
    (α.origin j).Pages (P.career (α.pair d).face) r (α.strait d j) b.x b.y := by
  rw [rt.pitch d j]
  exact h

lemma Rooted.lamps (rt : α.Rooted L)
    (h : α.Paper P r d j b.toStripPair) :
    Payload.LampsOn d j P.years P.m b :=
  ⟨fun hf => ((rt.pages h).left _ hf).lamp, fun hf => ((rt.pages h).right _ hf).lamp⟩

lemma Rooted.quote (rt : α.Rooted L)
    {z : Gig.Mood W.toPallas (fun _ : I => X)} {t : α.Sky}
    (showing : α.Concert P r L t z d j)
    (credit : α.Voucher P z d j b.k) (h : α.Paper P r d j b.toStripPair)
    {D : ℝ} (paint : ∀ c ∈ (α.pair d).face, t.colors c = α.b.colors c)
    (sync : TagSynch D (t.venue.tag (α.pair d).x) (g.lids α.q.p)) :
    b.Quote P.m d j (α.program L d j) D := by
  have lamps := rt.lamps h
  have fee : α.fee d j = fun q => Almanac.budget (α.rate d j q) :=
    funext fun _ => funext fun _ => mul_comm _ _
  refine ⟨⟨?_, fun hf => ?_, fun hf => ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [fee]
    exact credit.good
  · obtain ⟨_, good, _⟩ := (lamps.left hf).live
    exact ⟨_, good⟩
  · obtain ⟨_, good, _⟩ := (lamps.right hf).live
    exact ⟨_, good⟩
  · rw [rt.pitch d j]
    exact showing.base h credit
  · rw [rt.pitch d j]
    exact showing.left h
  · rw [rt.pitch d j]
    exact showing.right h
  · rw [rt.pitch d j, fee]
    exact showing.quota h credit α.b.colors (g.lids α.q.p) D paint sync

end

abbrev nearRun (α : Preamble W) (x : α.Glow I) :
    α.TapeRun W.rsys I :=
  Gig.radio (fun _ => W.visitEmb _ α.pole.good) (α.near x)

namespace Rooted

variable (rt : α.Rooted L) (iv : Ivory W L)
include rt iv

lemma concert {x : α.Glow I} {p : α.RPack U}
    (lit : α.Lit N x p) {t} (sky : α.Cloud U x t) (d) (pos : 0 < j) :
    α.Concert (α.venue x p) (α.nearRun x) L t (α.booking U x t).toMood d j :=
  iv.r (lit.room d pos) (rt.books lit.good sky d) rfl (Sunup.base_pos _)
    (.of_forall fun _ => fresh_color x _ _) (Cloud.shallow sky lit.good d).symm

variable [StandardLaw]

lemma concert_hall {b : Hop α U}
    (ok : b.OK) {t} (sky : α.Cloud U b.x t) (d) (pos : 0 < j) :
    α.Concert α.hallVenue (α.invitation b t).run L t (α.invitation b t).toMood d j :=
  iv.g (hall_room rt.gu d pos) (rt.invites ok sky d) (Sunup.base_pos _)
    (.of_forall fun _ => rfl) (Cloud.shallow sky (ok.bright 0).good d).symm

lemma paper_hall (sun : α.Sunny) (d) (pos : 0 < j) :
    ∃ Q, ∀ {J : Type} {V : UFrame J} {b : Hop α V} {t}, b.OK → α.Cloud V b.x t →
      α.Paper α.hallVenue (α.invitation b t).run d j Q := by
  obtain ⟨I, U, b, ok⟩ := sun
  obtain ⟨t, sky⟩ := rt.sky (ok.bright 0).good
  obtain ⟨Q, paper⟩ := (rt.concert_hall iv ok sky d pos).exists_bundle
  exact ⟨Q, fun ok' sky' =>
    iv.switch (hall_room rt.gu d pos) (rt.invites ok sky d) (rt.invites ok' sky' d)
      (Sunup.base_pos _) (.of_forall fun _ => rfl)
      (Cloud.shallow sky (ok.bright 0).good d).symm
      (Cloud.shallow sky' (ok'.bright 0).good d).symm paper⟩

end Rooted
end Preamble

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry
