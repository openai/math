module

public import OAI.NumberTheory.Langlands.AG.Tangent.State

/-!
# The ends of a peeling

The left end of a peeling is either visible as an exposed line, or there
is a positive-rank hidden block and only a fully peeled tail. Symmetrically
at the right end.
-/

public section

namespace OAI.NumberTheory.Langlands.AG.Tangent.State

universe u v

variable {X Y : State.{u,v}} {b : Bool} {A B C D V : X.Vec}
  {F G : Multiset X.R}

lemma Seq.reverse (h : X.Seq (!b) A B C) : X.Seq b B A C :=
  Bool.not_not b ▸ X.swap h

lemma unassoc (h : X.Seq b B C D) (h' : X.Seq b A D V) :
    ∃ U, X.Seq b A B U ∧ X.Seq b U C V :=
  let ⟨U, h1, h2⟩ := X.assoc (X.swap h) (X.swap h')
  ⟨U, h1.reverse, h2.reverse⟩

lemma Seq.eq_of_rank (h : X.Seq b A B C) (he : X.rank A = X.rank C) : A = C :=
  X.eq_of_zero h (by have := X.ranks h; omega)

lemma First.eq_of_rank (h : X.First b A B) (he : X.rank A = X.rank B) : A = B :=
  let ⟨_, h⟩ := h
  h.eq_of_rank he

namespace Peel

lemma card_le (h : X.Peel V F) : F.card ≤ X.rank V := by
  induction h with
  | nil => simp
  | cons _ h _ _ =>
    rw [Multiset.card_cons, ← X.ranks h]
    omega

lemma zero_of_rank (h : X.Peel V F) (hv : X.rank V = 0) : F = 0 :=
  Multiset.card_eq_zero.mp (by have := h.card_le; omega)

lemma head (h : X.Peel V F) (hv : 0 < X.rank V) (b : Bool) :
    (∃ A T G, X.Seq b A T V ∧ X.rank A = 1 ∧ F = X.charge A ::ₘ G ∧ X.Peel T G) ∨
    (∃ A T, X.Seq b A T V ∧ 0 < X.rank A ∧ F.card = X.rank T ∧ X.Peel T F) := by
  induction h with
  | nil V =>
    obtain ⟨O, ho, he⟩ := X.seq_zero b V
    exact .inr ⟨_, _, he, hv, by simp [ho], .nil _⟩
  | @cons b' L Q V F hl he hp ih =>
    by_cases hq : X.rank Q = 0
    · obtain rfl : L = V := X.eq_of_zero he hq
      obtain rfl := hp.zero_of_rank hq
      obtain ⟨O, _, he⟩ := X.seq_zero b L
      exact .inl ⟨_, _, _, he, hl, rfl, .nil _⟩
    rcases show b' = b ∨ b' = !b by cases b <;> cases b' <;> simp with rfl|rfl
    · exact .inl ⟨_, _, _, he, hl, rfl, hp⟩
    rcases ih (Nat.pos_of_ne_zero hq) with
      ⟨A, T, G, h1, ha, rfl, ht⟩|⟨A, T, h1, ha, hr, ht⟩
    · obtain ⟨U, hu, hv⟩ := X.assoc h1 he.reverse
      exact .inl ⟨_, _, _, hv, ha, Multiset.cons_swap .., .cons hl (X.swap hu) ht⟩
    · obtain ⟨U, hu, hv⟩ := X.assoc h1 he.reverse
      exact .inr ⟨_, _, hv, ha, by rw [Multiset.card_cons, hr, ← X.ranks hu, hl],
        .cons hl (X.swap hu) ht⟩

/-- Insert a fully peeled vector at one end. -/
lemma add_full (he : X.Seq b A B V) (ha : X.Peel A F) (hb : X.Peel B G)
    (hg : G.card = X.rank B) : X.Peel V (F + G) := by
  induction h : X.rank B generalizing B V G with
  | zero =>
    rw [hb.zero_of_rank h, add_zero, ← X.eq_of_zero he h]
    exact ha
  | succ n ih =>
    rcases hb.head (by omega) (!b) with
      ⟨L, T, G, h1, hl, rfl, ht⟩|⟨_, _, h1, _, _, _⟩
    · obtain ⟨U, hu, hv⟩ := unassoc h1.reverse he
      rw [Multiset.card_cons] at hg
      have := X.ranks h1
      rw [Multiset.add_cons]
      exact .cons hl (X.swap hv) (ih hu ht (by omega) (by omega))
    · have := X.ranks h1
      omega

lemma add_hidden (he : X.Seq b A B V) (hb : X.Peel B G) (hg : G.card = X.rank B) :
    X.Peel V G :=
  zero_add G ▸ add_full he (.nil _) hb hg

lemma map (h : X.Peel V F) (i : X.Map Y) : Y.Peel (i.v V) (F.map i.r) := by
  induction h with
  | nil => simpa using nil (X := Y) _
  | cons hl he _ ih =>
    rw [Multiset.map_cons, i.charge]
    exact .cons ((i.rank _).trans hl) (i.seq he) ih

lemma fr (h : X.Peel V F) : X.Peel (X.fr V) (F.map (X.q * ·)) := by
  induction h with
  | nil => simpa using nil (X := X) _
  | cons hl he _ ih =>
    rw [Multiset.map_cons, ← X.fr_charge]
    exact .cons ((X.fr_rank _).trans hl) (X.fr_seq he) ih

end Peel

lemma Step.symm (h : X.Step A B) : X.Step B A :=
  let ⟨_, _, _, _, hl, ha, hb⟩ := h
  ⟨_, _, _, _, hl, hb, ha⟩

lemma Step.rank (h : X.Step A B) : X.rank A = X.rank B :=
  let ⟨_, _, _, _, _, ha, hb⟩ := h
  (X.ranks ha).symm.trans (X.ranks hb)

lemma Step.map (h : X.Step A B) (i : X.Map Y) : Y.Step (i.v A) (i.v B) :=
  let ⟨_, _, _, _, hl, ha, hb⟩ := h
  ⟨_, _, _, _, (i.rank _).trans hl, i.seq ha, i.seq hb⟩

lemma Step.fr (h : X.Step A B) : X.Step (X.fr A) (X.fr B) :=
  let ⟨_, _, _, _, hl, ha, hb⟩ := h
  ⟨_, _, _, _, (X.fr_rank _).trans hl, X.fr_seq ha, X.fr_seq hb⟩

lemma Route.symm (h : X.Route A B) : X.Route B A := by
  induction h with
  | refl => exact .refl
  | tail _ ht ih => exact ih.head ht.symm

lemma Route.rank (h : X.Route A B) : X.rank A = X.rank B := by
  induction h with
  | refl => rfl
  | tail _ ht ih => exact ih.trans ht.rank

lemma Route.map (h : X.Route A B) (i : X.Map Y) : Y.Route (i.v A) (i.v B) := by
  induction h with
  | refl => exact .refl
  | tail _ ht ih => exact ih.tail (ht.map i)

lemma Route.fr (h : X.Route A B) : X.Route (X.fr A) (X.fr B) := by
  induction h with
  | refl => exact .refl
  | tail _ ht ih => exact ih.tail ht.fr

/-- Cyclicity under Frobenius steps. -/
@[expose] def Cyclic (X : State) (V : X.Vec) : Prop :=
  X.Route V (X.fr V)

lemma Cyclic.route (h : X.Cyclic A) (r : X.Route A B) : X.Cyclic B :=
  (r.symm.trans h).trans r.fr

lemma Cyclic.map (h : X.Cyclic A) (i : X.Map Y) : Y.Cyclic (i.v A) :=
  show Y.Route _ (Y.fr _) from i.fr A ▸ Route.map h i

end OAI.NumberTheory.Langlands.AG.Tangent.State
