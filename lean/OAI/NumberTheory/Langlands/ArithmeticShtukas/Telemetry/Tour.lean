module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Matinee

/-!
# Motion of the same pulses

Use both reservations for movement across rise, hop and sweep,
by Amber on voucher side; by Ivory for unary sensors via Lit receipts.
Accepted calendar (Preamble.Rooted.accepted).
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

open UV

namespace Ephemeris.Opened

variable {e : Ephemeris α} (h : e.Opened L) (a : AmberLaw W L) (iv : Ivory W L)
include h a iv

lemma rise {x : α.Glow I} {p q : α.RPack U}
    (lit : α.Lit N x p) (lit' : α.Lit N x q) (i : α.Inc x p q)
    (d) (pos : 0 < j) :
    Payload.Rises d j (W.Rgov.years _) p.m q.m (e.r d j x p) (e.r d j x q) := by
  have pg := h.rooted.pages (h.r lit d j pos)
  have pg' := h.rooted.pages (h.r lit' d j pos)
  have up := Preamble.Lit.rise α lit h.rooted.ru i
  refine ⟨h.seeded.rise h.rooted a lit lit' i d pos, fun hf => ?_, fun hf => ?_⟩
  · exact iv.rise (lit.room d pos) (lit'.room d pos)
      ⟨_, (α.flag d).left.property⟩ Finset.subset_union_left (up _)
      (pg.left _ hf) (pg'.left _ hf)
  · exact iv.rise (lit.room d pos) (lit'.room d pos)
      ⟨_, (α.flag d).right.property⟩ Finset.subset_union_right (up _)
      (pg.right _ hf) (pg'.right _ hf)

lemma fly [StandardLaw] {b : Hop α U} (ok : b.OK) (d) (pos : 0 < j) :
    Payload.Flies d j b.shift.calendar α.hall.data b.pad.data
      (e.hall d j) (e.atSeat d j b.x b.pad) := by
  have lit := ok.bright 0
  obtain ⟨t, sky⟩ := h.rooted.sky lit.good
  have pg := h.rooted.pages (h.hall ok sky d j pos)
  have pg' := h.rooted.pages (h.r lit d j pos)
  have hg := Preamble.hall_room h.rooted.gu d pos
  have hr := lit.room d pos
  have send := h.rooted.invites ok sky d
  have recv := h.rooted.books lit.good sky d
  have license := h.rooted.licensed ok
  refine ⟨h.seeded.fly h.rooted a ok d pos, fun hf => ?_, fun hf => ?_⟩
  · have ne : (α.pair d).fx.Nonempty := ⟨_, (α.flag d).left.property⟩
    have sub : (α.pair d).fx ⊆ (α.pair d).face := Finset.subset_union_left
    exact iv.fly (a := α.glade) (r := α.s) (hq := α.pole.good) (k := b.x.k) (t := t) (t' := t)
      hg hr send recv ok.landfall license ne sub
      (ok.leg.air ne (sub.trans (α.pair_face d).le))
      (pg.left _ hf) (pg'.left _ hf)
  · have ne : (α.pair d).fy.Nonempty := ⟨_, (α.flag d).right.property⟩
    have sub : (α.pair d).fy ⊆ (α.pair d).face := Finset.subset_union_right
    exact iv.fly (a := α.glade) (r := α.s) (hq := α.pole.good) (k := b.x.k) (t := t) (t' := t)
      hg hr send recv ok.landfall license ne sub
      (ok.leg.air ne (sub.trans (α.pair_face d).le))
      (pg.right _ hf) (pg'.right _ hf)

lemma sample {s : Sweep α U V} (ok : s.OK N) (d) (pos : 0 < j) :
    Payload.Samples d j (reel U V) (W.Rgov.years _) s.p.m
      (e.r d j s.x s.p) (fun i => e.r d j (s.y i) (s.row i)) := by
  let := iv.coast
  have pg := h.rooted.pages (h.r ok.lit d j pos)
  have beat (i : I) :
      UV.beat (reel U V) (α.nearRun s.x) i = α.nearRun (s.y i) := by
    unfold Preamble.nearRun
    rw [ok.near]
    rfl
  refine ⟨h.seeded.sample h.rooted a ok d pos, fun {f} hf => ?_, fun {f} hf => ?_⟩
  · have ne : (α.pair d).fx.Nonempty := ⟨_, (α.flag d).left.property⟩
    have sub : (α.pair d).fx ⊆ (α.pair d).face := Finset.subset_union_left
    intro q qs a₁ y d₁ c hw
    refine Origin.Lit.sample (reel U V)
      (K := (α.venue s.x s.p).career (α.pair d).face)
      (iv.primed (ok.lit.room d pos) ne sub) ?_
      (fun q qs => (α.strait d j).left.Wide q ∧ qs = fun _ => q) ?_
      (R' := fun i => (e.r d j (s.y i) (s.row i)).x f) (pg.left _ hf) ?_ hw
    · exact ok.rows.mono fun i lit => iv.primed (lit.room d pos) ne sub
    · rintro q _ ⟨hw, rfl⟩
      exact ⟨hw, .of_forall fun _ => hw⟩
    · refine ok.rows.mono fun i lit => ?_
      rw [beat]
      exact (h.rooted.pages (h.r lit d j pos)).left _ hf
  · have ne : (α.pair d).fy.Nonempty := ⟨_, (α.flag d).right.property⟩
    have sub : (α.pair d).fy ⊆ (α.pair d).face := Finset.subset_union_right
    intro q qs a₁ y d₁ c hw
    refine Origin.Lit.sample (reel U V)
      (K := (α.venue s.x s.p).career (α.pair d).face)
      (iv.primed (ok.lit.room d pos) ne sub) ?_
      (fun q qs => (α.strait d j).right.Wide q ∧ qs = fun _ => q) ?_
      (R' := fun i => (e.r d j (s.y i) (s.row i)).y f) (pg.right _ hf) ?_ hw
    · exact ok.rows.mono fun i lit => iv.primed (lit.room d pos) ne sub
    · rintro q _ ⟨hw, rfl⟩
      exact ⟨hw, .of_forall fun _ => hw⟩
    · refine ok.rows.mono fun i lit => ?_
      rw [beat]
      exact (h.rooted.pages (h.r lit d j pos)).right _ hf

lemma accepts [StandardLaw] : e.Accepted L where
  rooted := h.rooted
  quoted := h.quoted iv
  clear := (h.quoted iv).clear
  seeded := h.seeded
  addresses := h.addresses
  traffic := {
    rise := fun lit lit' i d _ => h.rise a iv lit lit' i d
    fly := fun ok d _ => h.fly a iv ok d
    sample := fun ok d _ => h.sample a iv ok d
  }

end Ephemeris.Opened

lemma Preamble.Rooted.accepted [StandardLaw] (rt : α.Rooted L)
    (a : AmberLaw W L) (iv : Ivory W L) :
    ∃ e : Ephemeris α, e.Accepted L := by
  obtain ⟨e, h⟩ := rt.opens a iv
  exact ⟨e, h.accepts a iv⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry
