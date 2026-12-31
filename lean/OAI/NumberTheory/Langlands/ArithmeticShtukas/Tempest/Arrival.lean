module

import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Reader.Close
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Shift.Delivered
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Light
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS.Moorage
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS.Reel
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Hall

/-!
# Arrival in the staged KH hall

Pick an arrival record by Finale geometry, using the rolled deck. This
works simultaneously across a split lift: an arrival at the root specializes
to arrivals at almost every row. There is always such a split along any
sample of a vertical ship's station.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest

open ArithmeticIntersections
open LatticeModifications Supply Costume Filter
open scoped Ac
open VHS Rush Emission

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [Arith.HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
variable {W : Hanger g} {S : Finset Nat.Primes} {s : Stage g.d.N}
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {b : Spark g}

lemma Cumulus.Light.moorage {h : Stage g.d.N} {hs : h.size < g.d.N}
    {c : Cumulus W S h hs} (a : c.Light) (hb : b.Short) :
    Moorage b c.d where
  ready := a.register.ready
  lit U _ hx u := (a.lights U hx u).dawn hb b.sub_union
  ignites hx hy _ ok := (a.sail hx hy ok).ignited
  goes hx hy _ ok := (a.sail hx hy ok).goes ⟨_, _, union_ne b, hb.short⟩

namespace Lift

variable {y : s.Packet} {d : Donor W.T.K} {hd : d.p ∉ g.S₀} {off : d.p ∉ S}
  {x : Ship W.store (W.gsys S s).op} {u : I → x.View} {r : U.Branch V}
  {L : Lift y hd x u r}

abbrev house (L : Lift y hd x u r) (b : Spark g) :=
  (W.Q d hd).film.finalPatch (L.terrain b)

/-- Arrival data. The staged deck/order is always the branch playback.
Row-restriction is used in sampling only. -/
structure Arrival (L : Lift y hd x u r) (b : Spark g)
    (e : Deck U) (m : ((W.G S s).script.theme I).Records) (n : _) : Prop where
  links : L.jump.Links m n
  ok : (L.house b).OK (e.play (staged r).playback) n

abbrev Wind (L : Lift y hd x u r) (f : Face) (m n) :=
  L.jump.Air (x.buttons W.shop u) (fun j => (W.Q d hd).dials (L.w j.1))
    g.dimensions f m n 1

variable [(W.T.levelLock S).CanFold]

lemma Landed.projects (l : L.Landed off) : Projects y r L.k L.z L.w := ⟨l.sound, l.far⟩

variable {e : Deck U} {m : ((W.G S s).script.theme I).Records}
  (l : L.Landed off) (hb : b.Short) (h : Here b (W.G S s) e m)
include l hb h

lemma arrives [CableKit] : ∃ n, L.Arrival b e m n := by
  obtain ⟨n, ok, ℓ⟩ := l.lit.stable.board
    (h.valid.sync_play (staged r).playback)
    ((l.goes hb b.sub_union).passage h.under) h.ok
  exact ⟨n, ℓ, ok⟩

lemma Arrival.openHall {n} (a : L.Arrival b e m n) {f} (v : Visible b f) :
    Choreo.Here (Choreo.ceiling (fork r ⊤) (finalTempo V)) b.union f (L.house b)
      (e.play (staged r).playback) n := by
  have t := l.finale hb b.sub_union
  have o := h.play (staged r).playback
  refine ⟨⟨⟨o.under, ?_⟩, o.covers v⟩, a.ok⟩
  intro c hc
  obtain ⟨d, hd, rfl⟩ := (Deck.mem_play _).mp hc
  exact ⟨t.rolls (h.valid.tempo _ hd), t.le (h.valid.tempo _ hd)⟩

lemma Arrival.wind {n} (a : L.Arrival b e m n) {f} (v : Visible b f) : L.Wind f m n :=
  let t := l.finale hb b.sub_union
  let p : (⊤ : TempoBand U).Over e b.union := ⟨h.under, h.valid.tempo⟩
  let o := (a.openHall l hb h v).uncap
  ⟨l.lit, (t.sunrise.age p h.ok v.ne (h.covers v)).grown,
    (t.active.sunrise.age o.toOver o.ok v.ne o.covers).grown, a.links,
    t.lets.rate p o.toOver (h.valid.sync_play (staged r).playback)
      h.ok o.ok v.ne (h.covers v)⟩

omit l hb h

section
variable {I' J' : Type} {U' : UFrame I'} {V' : UFrame J'}
  {r' : U'.Branch V'} {e' : Deck U'}
  {i : I' → I} {j : J' → J}

omit [Arith.HaveSun] [GenericKit] [Wires.ExtensionKit]
  [Serre.Available] [Brew] [Blend] [VelocityKit] [Reamp] in
lemma roll_sync (s : e.Sync i e') (k : r.Bridges r' i j) :
    (e.play r.playback).Sync j (e'.play r'.playback) := by
  have l := s.left.sync_play r.playback
  have n := s.right.sync_play r'.playback
  refine ⟨⟨l.right, n.right, l.names.symm.trans (s.names.trans n.names), ?_⟩, ?_⟩
  · rintro a b ha hb eq
    obtain ⟨a, ha', rfl⟩ := (Deck.mem_play _).mp ha
    obtain ⟨b, hb', rfl⟩ := (Deck.mem_play _).mp hb
    have t := s.cards ha' hb' eq
    exact ⟨t.1.roll k, t.2, t.3⟩
  · intro a a' b b' ha ha' hb hb' eq eq'
    obtain ⟨x, hx, rfl⟩ := (Deck.mem_play _).mp ha
    obtain ⟨x', hx', rfl⟩ := (Deck.mem_play _).mp ha'
    obtain ⟨y, hy, rfl⟩ := (Deck.mem_play _).mp hb
    obtain ⟨y', hy', rfl⟩ := (Deck.mem_play _).mp hb'
    exact (l.cmp hx hx' ha ha' rfl rfl).symm.trans <|
      (s.cmp hx hx' hy hy' eq eq').trans <| n.cmp hy hy' hb hb' rfl rfl
end

variable {A : Type} {Z : UFrame A} {I' : A → Type} {U' : ∀ i, UFrame (I' i)}
  {π : (Z.bind U').Reindex U}

/-- A division of the lift `L` according to a given sampling `π` at source.
Width, lag and fog repeated literally by `ρ`; the row jump can depend on
the row frames. -/
structure Split (L : Lift y hd x u r) (π : (Z.bind U').Reindex U) where
  J' : A → Type
  V' : ∀ i, UFrame (J' i)
  ρ : (Z.bind V').Reindex V
  path : ∀ i, (U' i).Branch (V' i)
  jump (i) : Shift (x.years W.shop (u ∘ π.piece i)) (staged (path i))
    ((W.Q d hd).film.finalYears (L.w ∘ ρ.piece i))

namespace Split

variable (D : L.Split π)

abbrev row (i) : Lift y hd x (u ∘ π.piece i) (D.path i) where
  k := L.k ∘ D.ρ.piece i
  z := L.z ∘ D.ρ.piece i
  w := L.w ∘ D.ρ.piece i
  jump := D.jump i

abbrev stageρ := stageSample D.ρ

structure Fits (off : d.p ∉ S) : Prop where
  bij : Function.Bijective D.ρ
  lands (i) : (D.row i).Landed off
  bridges (i) : r.Bridges (D.path i) (π.piece i) (D.ρ.piece i)
  feed (i) : L.jump.Feeds (π.piece i) (D.stageρ.piece i) (D.jump i)

variable {D}

lemma Fits.sync {i : A} {e' : Deck (U' i)} (d : D.Fits off) (s : e.Sync (π.piece i) e') :
    (e.play (staged r).playback).Sync (D.stageρ.piece i)
      (e'.play (staged (D.path i)).playback) :=
  roll_sync s (d.feed i).bridges

lemma Fits.arrival (d : D.Fits off)
    {e' : ∀ i, Deck (U' i)} (s : ∀ i, e.Sync (π.piece i) (e' i))
    {n} (a : L.Arrival b e m n) :
    ∀ᶠ i in Z.f, (D.row i).Arrival b (e' i) (m.pull (π.piece i)) (n.pull (D.stageρ.piece i)) := by
  have ok := (Theme.Patch.ok_sample D.stageρ (.of_forall fun i => d.sync (s i))).mp a.ok
  filter_upwards [ok, a.links.pieces (.of_forall d.feed)] with i ho hl
  exact ⟨hl, ho⟩

end Split
end Lift

variable {A : Type} {Z : UFrame A} {I' : A → Type} {U' : ∀ i, UFrame (I' i)}
  {π : (Z.bind U').Reindex U}

open Vice
namespace Cumulus

variable {h : Stage g.d.N} {hs : h.size < g.d.N} {c : Cumulus W S h hs}

/-- Use path with proposal equal to the vertical width.
This supplies one split for every bijective sampling. -/
lemma Light.split (a : c.Light) (d : Donor W.T.K) (hd : d.p ∉ g.S₀) (off : d.p ∉ S)
    (bij : Function.Bijective π) (u : I → Multiplier) :
    letI := c.can
    ∃ (J : Type) (V : UFrame J) (r : U.Branch V)
      (L : Lift (py h hs) hd c.d.vert u r),
      L.Landed off ∧ ∃ D : L.Split π, D.Fits off := by
  let := c.can
  let X := px h hs
  let L := c.hoist d hd off (logbook u) (path d.p X U c.U u) u (width u u)
  let D : L.Split π := {
    J' := _
    V' := _
    ρ := gatherYear d.p X c.U u π
    path i := path d.p X (U' i) c.U _
    jump i := (c.reader d hd off).finalMove X (U' i) c.U (u ∘ π.piece i) (u ∘ π.piece i) }
  exact ⟨_, _, _, L, a.direct d hd off (timing ..), D,
    gatherYear_bij _ _ _ _ bij,
    fun i => a.direct d hd off (timing d.p X (U' i) c.U (u ∘ π.piece i) (u ∘ π.piece i)),
    fun i => bridge_path ..,
    fun i => (a.live d hd off).feed U u u (U' i) (π.piece i)⟩

end Cumulus
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest
