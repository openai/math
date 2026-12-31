module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Starlight
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Seal
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Booking
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Books
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Room
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Ready

/-!
# Rooting the year

Intermediate readings at an Era station. In addition to the geometry,
we ask to be able to take limits in eligible A-regions and to prime
activation at all the stations and the whole palette. This is just
an interface.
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


open Supply Emission Regional

namespace Preamble
variable (α : Preamble W)

structure Rooted (L : Daylight g.setup) : Prop where
  cradle_eq : α.cradle = Regional.cradle g α.l
  ρ_eq : α.ρ = α.base
  adequate : α.Adequate (slotPrice g L W.scope)
  ru : α.RU
  gu : α.GU
  sealed : W.Seal
  sky {I : Type} {U : UFrame I} {x : α.Glow I} :
    x.Good U α.b → ∃ t, α.Cloud U x t
  ready {I : Type} {U : UFrame I} {N} {x : α.Glow I} {p : α.RPack U} :
    α.Lit N x p → ∀ d,
      Cuisine.Tide.Ready U (W.Rgov.coupon _) g.dimensions (α.pair d) p.m
  readyHall (d) : Cuisine.Tide.Ready mainU (α.G.coupon _) g.dimensions
    (α.pair d) α.hall.data

omit [VelocityKit] [Reamp] in
private lemma under {S : Theme I} {p : Mountain.Pack S U} {A : S.Patch}
    (ok : p.Ok ⊤ A α.b.union) :
    p.deck.Under α.b.union :=
  ⟨ok.valid, ok.nonempty,fun _ m => (ok.shape _ m).symm ▸ α.b.union_nonempty,
    fun _ m => (ok.shape _ m).le⟩

omit [VelocityKit] [Reamp] in
private lemma covers {S : Theme I} {p : Mountain.Pack S U} {A : S.Patch}
    (ok : p.Ok ⊤ A α.b.union) (d) :
    p.deck.Covers (α.pair d).face := fun _ m =>
  ((α.pair_face d).trans (ok.shape _ m).symm).le

abbrev venue (x : α.Glow I) (p : α.RPack U) :=
  W.rSeat x.land (x.pal α.b) p.deck p.m

abbrev hallVenue :=
  W.gSeat g.S₀ α.s (α.b.both _) α.hallPack.deck α.hall.data

abbrev booking (U : UFrame I) (x : α.Glow I) (t : α.Sky) :=
  (α.primary x).book W.toPallas α.pole.good U (x.pal α.b) t

abbrev invitation (b : Hop α U) (t : α.Sky) :=
  α.glade.book W.toPallas g.S₀ α.s (W.τ α.s) α.pole.good (α.b.both _) b.f b.x.k t

variable {α} {L : Daylight g.setup} {N} {x : α.Glow I} {p : α.RPack U}

lemma Lit.room (h : α.Lit N x p) (d) {j : ℚ} (pos : 0 < j) :
    RRoom W x.land (x.pal α.b) p.deck p.m (α.flag d) j :=
  ⟨h.good.eligible,under α h.ok,h.ok.works,covers α h.ok d,pos⟩

lemma hall_ok [StandardLaw] (up : α.GU) :
    α.hallPack.Ok ⊤ (α.G.gPatch (α.b.both _)) α.b.union :=
  spur_apt (foyer_apt up α.short)

lemma hall_room [StandardLaw] (up : α.GU) (d) {j : ℚ} (pos : 0 < j) :
    GRoom W g.S₀ α.s (α.b.both _) α.hallPack.deck α.hall.data (α.flag d) j :=
  let ok := hall_ok up
  ⟨subset_rfl,Sked.variegated α.short,under α ok,ok.works,covers α ok d,pos⟩

namespace Rooted
variable (h : α.Rooted L) {t : α.Sky}
include h

lemma books (good : x.Good U α.b) (c : α.Cloud U x t) (d) :
    (α.primary x).Books W.toPallas α.pole.good U (x.pal α.b) t L
      x.land (α.flag d) α.b.colors :=
  ⟨α.hot_flag d (α.primary_hot h.adequate good),c.1,c.2⟩

lemma invites {b : Hop α U} (ok : b.OK) (c : α.Cloud U b.x t) (d) :
    α.glade.Books W.toPallas g.S₀ α.s α.pole.good (α.b.both _) b.f b.x.k t L
      (α.flag d) α.b.colors :=
  ⟨α.glade_flag d h.adequate,ok.landfall.fresh,c.1,by rw [ok.probe]; exact c.2⟩

lemma licensed {b : Hop α U} (ok : b.OK) : W.Licensed g.S₀ α.s b.f b.h :=
  h.sealed.fly subset_rfl (ok.illumination.fly α.pole.good)

end Rooted
end Preamble
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry
