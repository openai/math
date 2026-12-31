module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Reservations
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Amber

/-!
# Twin fleet bookings

Use the primary bookings, at the ephemeris tariff itself.
In particular a single issuance at the hall can be used on every hop.
Then use those bookings also to move (through matching vouchers) —
even if different climates are reached in the rows of a sample.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry
open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Couture _root_.Filter _root_.Topology
open Supply Regional Cuisine Tide Emission

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
  {W : Hanger g} {α : Preamble W} {L : Daylight g.setup}
  {I J : Type} {U : UFrame I} {V : UFrame J} {N : ℕ} {d : Bool} {j : ℚ}

namespace Preamble

variable (rt : α.Rooted L) (a : AmberLaw W L)
include rt a

lemma dancing {x : α.Glow I} {p : α.RPack U} (lit : α.Lit N x p) (d) (pos : 0 < j) :
    ∃ k, ∀ t, α.Cloud U x t → α.Voucher (α.venue x p) (α.booking U x t).toMood d j k := by
  obtain ⟨t, sky⟩ := rt.sky lit.good
  have books := rt.books lit.good sky d
  have room := lit.room d pos
  obtain ⟨k, credit⟩ := (a.rvenue room books).buy
  exact ⟨k, fun _ sky' => a.rtransfer room books (rt.books lit.good sky' d)
    credit le_rfl le_rfl le_rfl⟩

lemma dancing_hall [StandardLaw] (sun : α.Sunny) (d) (pos : 0 < j) :
    ∃ k, ∀ {J : Type} {V : UFrame J} {b : Hop α V} {t}, b.OK → α.Cloud V b.x t →
      α.Voucher α.hallVenue (α.invitation b t).toMood d j k := by
  obtain ⟨I, U, b, ok⟩ := sun
  obtain ⟨t, sky⟩ := rt.sky (ok.bright 0).good
  have books := rt.invites ok sky d
  have room := hall_room rt.gu d pos
  obtain ⟨k, credit⟩ := (a.gvenue room books).buy
  exact ⟨k, fun ok' sky' => a.gtransfer room books (rt.invites ok' sky' d)
    credit le_rfl le_rfl le_rfl⟩

end Preamble

namespace Ephemeris.Seeded

variable {e : Ephemeris α} (h : e.Seeded)
  (rt : α.Rooted L) (a : AmberLaw W L)
include h rt a

lemma rise {x : α.Glow I} {p q : α.RPack U}
    (lit : α.Lit N x p) (lit' : α.Lit N x q) (i : α.Inc x p q)
    (d) (pos : 0 < j) :
    RiseCross (W.Rgov.years _) (α.pair d).face p.m q.m (α.strait d j).Wide
      (e.r d j x p).k (e.r d j x q).k := by
  obtain ⟨t, sky⟩ := rt.sky lit.good
  have books := rt.books lit.good sky d
  have f := @a.rrise
  exact @f I U x.land (x.pal α.b) p.deck p.m (α.flag d) j α.b.colors (α.primary x) α.pole.good t
    x.land (x.pal α.b) q.deck q.m (α.flag d) α.b.colors t α.card.g α.card.g
    (e.r d j x p).k (e.r d j x q).k
    books books .refl (.refl _)
    (Preamble.Lit.rise α lit rt.ru i _) (h.r lit sky d j pos) (h.r lit' sky d j pos)

lemma fly {b : Hop α U} (ok : b.OK) (d) (pos : 0 < j)
    (plug : (b.shift.calendar.harbor (α.pair d).face α.hall.data b.pad.data).Plugged) :
    Cross plug (α.strait d j).Wide (e.hall d j).k (e.atSeat d j b.x b.pad).k := by
  obtain ⟨t, sky⟩ := rt.sky (ok.bright 0).good
  have ne : (α.pair d).face.Nonempty := by
    rw [α.pair_face]
    exact α.b.union_nonempty
  have f := @a.fly
  exact @f _ I mainU U g.S₀ α.s _ α.hallPack.deck α.hall.data (α.flag d) j α.b.colors
    α.glade α.pole.good b.f b.x.k t b.h _ (α.seat b.pad).deck b.pad.data _ t
    α.card.g α.card.g (e.hall d j).k (e.atSeat d j b.x b.pad).k
    ok.landfall (rt.licensed ok) (ok.leg.air ne (α.pair_face d).le)
    (h.hall ok sky d j pos) (h.r (ok.bright 0) sky d j pos) plug

lemma sample {s : Sweep α U V} (ok : s.OK N) (d) (pos : 0 < j) :
    SampleCross (reel U V) (W.Rgov.years _) (α.pair d).face s.p.m
      (fun q qs => (α.strait d j).Wide q ∧ ∀ᶠ i in U.f, (α.strait d j).Wide (qs i))
      (e.r d j s.x s.p).k (fun i => (e.r d j (s.y i) (s.row i)).k) := by
  obtain ⟨t, sky⟩ := rt.sky ok.lit.good
  have f := @a.sample
  refine @f _ _ s.x.land (s.x.pal α.b) s.p.deck s.p.m (α.flag d) j α.b.colors
    (α.primary s.x) α.pole.good t I U _ _ (reel U V) α.card.g α.card.g
    (e.r d j s.x s.p).k le_rfl (ok.lit.room d pos) (rt.books ok.lit.good sky d)
    (h.r ok.lit sky d j pos) (fun i => (s.y i).land) s.deck
    (fun i => (e.r d j (s.y i) (s.row i)).k) ?_
  refine ok.rows.mono fun i lit => ⟨ok.sync i, ?_⟩
  rw [← show (s.y i).pal α.b = (s.x.pal α.b).reindex ((reel U V).piece i) from ok.palette i]
  obtain ⟨t', sky'⟩ := rt.sky lit.good
  refine ⟨lit.room d pos, t', ?_⟩
  have ek : (s.y i).visit.k = (α.primary s.x).v.k ∘ ((reel U V).piece i) :=
    congrArg (·.k) (ok.visit i)
  unfold Pass.reindex
  rw [← ek]
  exact ⟨rt.books lit.good sky' d, h.r lit sky' d j pos⟩
end Ephemeris.Seeded

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry
