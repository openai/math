module

public import OAI.NumberTheory.Langlands.LatticeModifications.TempoBand
public import OAI.NumberTheory.Langlands.BranchPlay
public import OAI.NumberTheory.Langlands.LatticeModifications.TreeRootCable
import OAI.NumberTheory.Langlands.LatticeModifications.Scope
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Chrono

/-!
# Raw mountain itinerary

Geometry for the two donor descents. On stationery plots always
use **one palette** for every card. Thus the *same* itinerary works
for all requested faces within it. Within this palette, make the
Hybrid-Tempo move (Plot.Valid.via). In moving from A to C
the B stage is the pair deck (tile), not a pad, similarly D for C→E.

                     sample
    root → W ← A → B ← C → D ← E → ∏ stations

At W we have the lifted deck; moving back to A cuts this down to its
last card, i.e. the backwards move A→W qualifies for the iso rule.
Likewise C→B and E→D qualify. At E we're at the prescribed tempo
and records: ready for sampling. Importantly these qualifications
are for *all* the emissions in use simultaneously. We don't have to
insert separate comparisons by road independence each time we deal
with two different cabins of the same mountain movement.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

open LatticeModifications Supply Travel
open scoped Classical

inductive Camp
  | w | a | b | c | d | e

namespace Camp

/-- Expansion leg, to be taken forwards. -/
inductive Up : Camp → Camp → Prop
  | ab : Up a b
  | cd : Up c d

/-- Expansion leg, to be taken backwards (so direction here is
that of the expansion, not that of travel). -/
inductive Down : Camp → Camp → Prop
  | aw : Down a w
  | cb : Down c b
  | ed : Down e d

def Leg (i j : Camp) := Up i j ∨ Down i j

variable {i j : Camp}

lemma Up.leg (h : Up i j) : Leg i j := .inl h

lemma Down.leg (h : Down i j) : Leg i j := .inr h

def backward (P : Camp → Sort*) (last : P e)
    (up : ∀ {i j}, Up i j → P j → P i) (down : ∀ {i j}, Down i j → P i → P j) :
    ∀ i, P i :=
  let pd := down .ed last
  let pc := up .cd pd
  let pb := down .cb pc
  let pa := up .ab pb
  fun
    | w => down .aw pa
    | a => pa
    | b => pb
    | c => pc
    | d => pd
    | e => last

def forward (P : Camp → Sort*) (first : P w)
    (up : ∀ {i j}, Up i j → P i → P j) (down : ∀ {i j}, Down i j → P j → P i) :
    ∀ i, P i :=
  let pa := down .aw first
  let pb := up .ab pa
  let pc := down .cb pb
  let pd := up .cd pc
  fun
    | w => first
    | a => pa
    | b => pb
    | c => pc
    | d => pd
    | e => down .ed pd

end Camp

variable {I J : Type} {S : Theme I} {U : UFrame I} {T : Theme J} {V : UFrame J}

abbrev Ridge (S : Theme I) (U : UFrame I) := Plot.Point U S.Records

abbrev plot (β : TempoBand U) (A : S.Patch) (F : Face) : Plot U S.Records F :=
  { A.plot U F with time := β.time }

structure Pack (S : Theme I) (U : UFrame I) where
  deck : Deck U
  m : S.Records

abbrev Ridge.pack (z : Ridge S U) (F : Face) : Pack S U := ⟨{z.card F}, z.data⟩

abbrev Pack.Ok (p : Pack S U) (β : TempoBand U) (A : S.Patch) (F : Face) :=
  (plot β A F).Station p.deck p.m

def Can (β : TempoBand U) (A : S.Patch) (F : Face) : Prop :=
  ∀ d, (plot β A F).Layout d → Agenda.Can A.agenda d

/-- Staged part only; `Fits` will also ask for the shift to W.
Indexed by endpoint E and palette F, not by the root or the
yearly environments. -/
structure Route (F : Face) (z : Ridge T V) where
  W : Pack T V
  A : Ridge T V
  C : Ridge T V
  mB : T.Records
  mD : T.Records

namespace Route

variable {F : Face} {z : Ridge T V}

@[instance_reducible]
def pack (r : Route F z) : Camp → Pack T V
  | .w => r.W
  | .a => r.A.pack F
  | .b => ⟨{r.A.card F, r.C.card F}, r.mB⟩
  | .c => r.C.pack F
  | .d => ⟨{r.C.card F, z.card F}, r.mD⟩
  | .e => z.pack F

abbrev deck (r : Route F z) (i) := (r.pack i).deck
abbrev m (r : Route F z) (i) := (r.pack i).m

structure Fits (r : Route F z) (b : U.Branch V) (β : TempoBand U) (γ : TempoBand V)
    (P : S.Patch) (Q : T.Patch) (k : S.Cable T) (p : Pack S U) : Prop where
  root : p.Ok β P F
  first : r.W.Ok γ Q F
  play : r.W.deck = p.deck.play b.playback
  goes : k.Goes p.deck p.m r.W.m
  last : r.W.deck.Last (r.A.card F)
  agrees : Theme.Agree {r.A.card F} r.A.data r.W.m
  aligned : r.W.deck = {r.A.card F} → r.A.data = r.W.m
  tileB : (plot γ Q F).Tile r.A r.C r.mB
  tileD : (plot γ Q F).Tile r.C z r.mD

variable {r : Route F z} {b : U.Branch V} {β : TempoBand U} {γ : TempoBand V}
  {P : S.Patch} {Q : T.Patch} {k : S.Cable T} {p : Pack S U}

namespace Fits

variable (h : r.Fits b β γ P Q k p)
include h

lemma sync : p.deck.Sync b.base (r.deck .w) := by
  change p.deck.Sync _ r.W.deck
  rw [h.play]
  exact h.root.valid.sync_play b.playback

lemma ok : ∀ i, (r.pack i).Ok γ Q F
  | .w => h.first
  | .a => h.tileB.src
  | .b => h.tileB.station
  | .c => h.tileB.tgt
  | .d => h.tileD.station
  | .e => h.tileD.tgt

lemma inc {i j} (L : Camp.Leg i j) :
    (plot γ Q F).Inc (r.deck i) (r.m i) (r.deck j) (r.m j) := by
  rcases L with (_|_)|(_|_|_)
  · exact h.tileB.inc₁
  · exact h.tileD.inc₁
  · exact ⟨h.ok _, h.ok _, Finset.singleton_subset_iff.mpr h.last.1, h.agrees⟩
  · exact h.tileB.inc₂
  · exact h.tileD.inc₂

lemma fast {i j} (L : Camp.Down i j) :
    ∃ a ∈ r.deck i, ∀ c ∈ r.deck j, c.tempo ≤ a.tempo := by
  have aux {s t : Ridge T V} (ht : s.tempo ≤ t.tempo) :
      ∃ a ∈ (t.pack F).deck, ∀ c ∈ ({s.card F, t.card F} : Deck V), c.tempo ≤ a.tempo := by
    refine ⟨_, Finset.mem_singleton_self _, ?_⟩
    intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl|rfl
    · exact ht
    · exact le_rfl
  cases L
  · exact ⟨_, Finset.mem_singleton_self _, fun _ m => (h.last.2 _ m).1⟩
  · exact aux h.tileB.step.1
  · exact aux h.tileD.step.1

lemma singleton (y : Ridge S U) (e : p.deck = {y.card F}) :
    r.A.card F = (y.card F).play b.playback ∧ r.A.data = r.W.m := by
  have w := h.play
  rw [e, Deck.play_singleton] at w
  have m := h.last.1
  rw [w] at m
  have u := Finset.mem_singleton.mp m
  exact ⟨u, h.aligned (by rw [w, u])⟩

end Fits

/-- Cut down to a last card, keeping exactly the same records if singleton. -/
private lemma cut {w : Pack T V} (h : w.Ok γ Q F) :
    ∃ a : Ridge T V, (plot γ Q F).Apt a ∧
      w.deck.Last (a.card F) ∧ Theme.Agree {a.card F} a.data w.m ∧
      (w.deck = {a.card F} → a.data = w.m) := by
  let i := w.deck.last
  have l : w.deck.Last i := (h.valid.last_spec h.nonempty).1
  have sub : ({i} : Deck V) ⊆ w.deck := Finset.singleton_subset_iff.mpr l.1
  have d : (plot γ Q F).Layout {i} :=
    ⟨h.valid.sub sub, fun _ t => h.time _ (sub t), fun _ t => h.shape _ (sub t), by simp⟩
  obtain ⟨n, ok, agree, e⟩ : ∃ n, Q.OK {i} n ∧ Theme.Agree {i} n w.m ∧
      (w.deck = {i} → n = w.m) := by
    by_cases s : w.deck = {i}
    · exact ⟨w.m, s ▸ h.works, (Theme.agree_equivalence _).refl _, fun _ => rfl⟩
    · have u : Q.OK w.deck w.m := h.works
      exact ⟨Q.write {i} w.m.plan, Q.write_ok (u.toOK.sub h.valid sub),
        (Theme.agree_equivalence _).refl w.m, fun hs => (s hs).elim⟩
  refine ⟨⟨i.tempo, i.name, n⟩, ?_⟩
  have c : Plot.Point.card (U := V) ⟨i.tempo, i.name, n⟩ F = i :=
    congrArg (fun g => (⟨i.tempo, g, i.name⟩ : Card V)) (h.shape _ l.1).symm
  unfold Plot.Apt
  rw [c]
  exact ⟨⟨d, ok⟩, l, agree, e⟩

variable [Theme.GrowLaw]

lemma valid (can : Can β P F) : (plot β P F).Valid where
  tempo := β.valid
  mix := β.mix
  equiv := Theme.agree_equivalence
  extend hl Z hs e := by
    obtain ⟨n, g, a⟩ := Theme.GrowLaw.extend (A := P) hl.valid hl.nonempty
      (can _ hl) Z (fun x hx =>
        let ⟨sub, t⟩ := hs x hx
        have ok : P.OK _ _ := t.works
        ⟨sub, t.nonempty, ok.toOK⟩) e
    exact ⟨n, ⟨hl, g⟩, a⟩

theorem exists_fits [CableKit]
    (root : p.Ok β P F) (works : k.Works b) (pass : k.Passage b p.deck P Q)
    (endpoint : (plot γ Q F).Apt z)
    (time : ∀ c ∈ p.deck, γ.time (c.tempo.roll b) ∧ c.tempo.roll b ≤ z.tempo)
    (can : Can γ Q F) :
    ∃ r : Route F z, r.Fits b β γ P Q k p := by
  obtain ⟨n, ok, goes⟩ := (CableKit.law _ _ _ _ _ _ _
    works (root.valid.sync_play b.playback) pass root.works).exists_lift
  let w : Pack T V := ⟨p.deck.play b.playback, n⟩
  have layout : (plot γ Q F).Layout w.deck := by
    refine ⟨root.valid.play _, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨c, hc, rfl⟩ := (Deck.mem_play _).mp hx
      exact (time c hc).1
    · intro x hx
      obtain ⟨c, hc, rfl⟩ := (Deck.mem_play _).mp hx
      exact root.shape _ hc

    · obtain ⟨c, hc⟩ := root.nonempty
      exact ⟨_, (Deck.mem_play _).mpr ⟨c, hc, rfl⟩⟩
  have first : w.Ok γ Q F := ⟨layout, ok⟩
  obtain ⟨a, ha, last, ag, al⟩ := cut first
  have le : (a.card F).tempo ≤ z.tempo := by
    obtain ⟨c, hc, e⟩ := (Deck.mem_play _).mp last.1
    rw [← e]
    exact (time c hc).2
  obtain ⟨c, mB, mD, u, v⟩ := (valid can).via ha endpoint le
  exact ⟨⟨w, a, c, mB, mD⟩, root, first, rfl, goes, last, ag, al, u, v⟩

end Route

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
