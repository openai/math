module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.GridUL
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.Actor.SlicePlays
public import OAI.NumberTheory.Langlands.ULPlan.Sub
import OAI.NumberTheory.Langlands.ULPlan.Eventually
import OAI.NumberTheory.Langlands.UltralimitLengthConvergence

/-!
# Slices and ultralimits
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid

open Filter Topology

variable {I : Type} {U : UFrame I} {C : I → Ac.{0}} [∀ i, Abel (C i)]
  [Serre.Available.{0}]
  {P : Type} [SemilatticeSup P] [Nonempty P]
  (L : ULPlan U C) (g : ∀ i, Grid (C i) P)
  (ok : ∀ p, L.ok (fun i => (g i).obj p))

def ulBound (S : ∀ i, (g i).Slice) (T : (ul L g ok).Slice) (p : P) : Prop :=
  ∃ s : ∀ i, Sb ((g i).obj p), (∀ᶠ i in U.f, S i = (g i).send (s i)) ∧
    T = (ul L g ok).send (L.sub ((ul L g ok).obj p) s)

/-- Slices represented eventually in a fixed wire have well-defined images. -/
def SliceLimit (S : ∀ i, (g i).Slice) (T : (ul L g ok).Slice) : Prop :=
  ∃ p, ulBound L g ok S T p

namespace SliceLimit

lemma bot : SliceLimit L g ok (fun _ => ⊥) ⊥ :=
  let ⟨p⟩ := ‹Nonempty P›
  ⟨p, fun _ => ⊥, .of_forall fun i => ((g i).send_bot _).symm, by rw [L.sub_bot, send_bot]⟩

lemma piece (p) : SliceLimit L g ok (fun i => (g i).piece p) ((ul L g ok).piece p) :=
  ⟨p, fun _ => ⊤, .of_forall fun i => ((g i).send_top _).symm, by rw [L.sub_top, send_top]⟩

lemma exists_of_bound (S : ∀ i, (g i).Slice) {p} (h : ∀ᶠ i in U.f, S i ≤ (g i).piece p) :
    ∃ T, SliceLimit L g ok S T :=
  ⟨_, p, fun i => (S i).atWire p, h.mono fun _ k => (Slice.send_atWire_of k).symm, rfl⟩

variable {L g ok} {S S' : ∀ i, (g i).Slice} {T T' : (ul L g ok).Slice}

lemma bound_mono {p q} (h : p ≤ q) (l : ulBound L g ok S T p) :
    ulBound L g ok S T q := by
  obtain ⟨s, k, rfl⟩ := l
  refine ⟨fun i => ((g i).inc h).push (s i), k.mono (fun i e => by rw [e, send_push_inc]), ?_⟩
  rw [← (ul L g ok).send_push_inc h, ul_inc, ← L.sub_push]

lemma pair (l : SliceLimit L g ok S T) (l' : SliceLimit L g ok S' T') :
    ∃ p, ulBound L g ok S T p ∧ ulBound L g ok S' T' p :=
  let ⟨a, h⟩ := l
  let ⟨b, k⟩ := l'
  ⟨a ⊔ b, bound_mono le_sup_left h, bound_mono le_sup_right k⟩

lemma bound (l : SliceLimit L g ok S T) :
    ∃ p, ∀ᶠ i in U.f, S i ≤ (g i).piece p :=
  let ⟨p, _, k, _⟩ := l
  ⟨p, k.mono fun i e => e.le.trans ((g i).send_le_piece _)⟩

lemma le (l : SliceLimit L g ok S T) (l' : SliceLimit L g ok S' T')
    (h : ∀ᶠ i in U.f, S i ≤ S' i) : T ≤ T' := by
  obtain ⟨p, ⟨s, k, rfl⟩, s', k', rfl⟩ := l.pair l'
  rw [send_le_send]
  apply L.sub_mono_ae
  filter_upwards [k, k', h] with i a b e
  exact ((g i).send_le_send).mp (a.ge.trans (e.trans b.le))

lemma eq (l : SliceLimit L g ok S T) (l' : SliceLimit L g ok S' T')
    (h : ∀ᶠ i in U.f, S i = S' i) : T = T' :=
  le_antisymm (l.le l' (h.mono fun _ e => e.le)) (l'.le l (h.mono fun _ e => e.ge))

lemma inf (l : SliceLimit L g ok S T) (l' : SliceLimit L g ok S' T') :
    SliceLimit L g ok (fun i => S i ⊓ S' i) (T ⊓ T') := by
  obtain ⟨p, ⟨s, k, rfl⟩, s', k', rfl⟩ := l.pair l'
  refine ⟨p, fun i => s i ⊓ s' i, ?_, ?_⟩
  · filter_upwards [k, k'] with i a b
    rw [a, b, send_inf]
  · rw [← send_inf, ← L.sub_inf]

lemma sup (l : SliceLimit L g ok S T) (l' : SliceLimit L g ok S' T') :
    SliceLimit L g ok (fun i => S i ⊔ S' i) (T ⊔ T') := by
  obtain ⟨p, ⟨s, k, rfl⟩, s', k', rfl⟩ := l.pair l'
  refine ⟨p, fun i => s i ⊔ s' i, ?_, ?_⟩
  · filter_upwards [k, k'] with i a b
    rw [a, b, send_sup]
  · rw [← send_sup, ← L.sub_sup]

lemma fin (J : Finset ℕ) (S : ∀ i, ℕ → (g i).Slice) (T : ℕ → (ul L g ok).Slice)
    (h : ∀ j, SliceLimit L g ok (fun i => S i j) (T j)) :
    SliceLimit L g ok (fun i => J.sup (S i)) (J.sup T) := by
  induction J using Finset.induction_on with
  | empty => simp only [Finset.sup_empty]; exact bot ..
  | insert j _ _ ih => simp only [Finset.sup_insert]; exact (h j).sup ih

lemma image (l : SliceLimit L g ok S T)
    {a : ∀ i, (g i).Actor} (ha : Reaches U g a) :
    SliceLimit L g ok (fun i => (a i).image (S i)) ((ulActor L g ok a ha).image T) := by
  classical
  obtain ⟨p, s, k, rfl⟩ := l
  obtain ⟨q, h⟩ := ha p
  let f (i) := if e : (a i).Sends p q then e.mor else 0
  have e : ∀ᶠ i in U.f, (a i).Plays (f i) :=
    h.mono fun i hi => by simpa [f, hi] using hi.plays
  refine ⟨q, fun i => (f i).push (s i), ?_, ?_⟩
  · filter_upwards [k, e] with i d u
    rw [d, u.image]
  · rw [(ulActor_plays L g ok ha f e).image, ← L.sub_push]

end SliceLimit

variable {g} [∀ i, Measured (C i)]

lemma SliceLimit.rank
    {ok : ∀ p, (U.ranked C).ok (fun i => (g i).obj p)}
    {S : ∀ i, (g i).Slice} {T : (ul (U.ranked C) g ok).Slice}
    (l : SliceLimit (U.ranked C) g ok S T) :
    Tendsto (fun i => (S i).rank) U.f (𝓝 T.rank) := by
  obtain ⟨p, s, k, rfl⟩ := l
  rw [rank_send]
  refine ((U.ranked_transfers C).sb _ _).congr' ?_
  filter_upwards [k] with i e
  rw [e, rank_send]

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid
