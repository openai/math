module

public import OAI.NumberTheory.Langlands.AG.Tangent.State.Peel

import Mathlib.Tactic.LinearCombination

/-!
# Growth lemma

A nonzero obstruction (a complete homogeneous sum) can be transported
to a peeling that begins as desired, after a detecting refinement. We
assume that two consecutive obstruction degrees are already ruled out
on larger peelings.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG.Tangent

universe u v

namespace State

def Safe (X : State.{u,v}) (P : State.{u,v} → Prop)
    (k s : ℕ) (V : X.Vec) (D : Multiset X.R) : Prop :=
  ∀ Y, P Y → ∀ (i : X.Map Y) (F : Multiset Y.R),
    Y.Peel (i.v V) F → F.card = s+1 →
    ch k (D.map i.r + F) = 0 ∧ ch (k+1) (D.map i.r + F) = 0

def Reads (X : State) (k s : ℕ) (V : X.Vec) (D : Multiset X.R) (z : X.R) : Prop :=
  ∃ F, X.Peel V F ∧ F.card = s ∧ ch (k+1) (D + F) = z

variable {P : State.{u,v} → Prop} {X Y : State.{u,v}} {k s : ℕ}
  {V L Q : X.Vec} {b : Bool} {D : Multiset X.R} {z : X.R}

lemma Safe.map (h : X.Safe P k s V D) (i : X.Map Y) :
    Y.Safe P k s (i.v V) (D.map i.r) := by
  intro Z hz j F
  rw [Multiset.map_map]
  exact h _ hz (i.more j) F

lemma Safe.base (h : X.Safe P k s V D) (hx : P X) {F} (hf : X.Peel V F)
    (hc : F.card = s+1) :
    ch k (D + F) = 0 ∧ ch (k+1) (D + F) = 0 := by
  have he : D.map (identity X).r = D := Multiset.map_id' D
  simpa only [he] using h _ hx (identity X) F hf hc

lemma Safe.pop (h : X.Safe P k (s+1) V D) (hl : X.rank L = 1) (he : X.Seq b L Q V) :
    X.Safe P k s Q (X.charge L ::ₘ D) := by
  intro Y hy i F hf hc
  rw [Multiset.map_cons, i.charge, Multiset.cons_add, ← Multiset.add_cons]
  exact h _ hy i _ (.cons ((i.rank _).trans hl) (i.seq he) hf)
    (by rw [Multiset.card_cons, hc])

lemma Safe.full (h : s = X.rank V) : X.Safe P k s V D := by
  intro Y hy i F hf hc
  have := hf.card_le.trans (i.rank _).le
  omega

lemma Reads.map (h : X.Reads k s V D z) (i : X.Map Y) :
    Y.Reads k s (i.v V) (D.map i.r) (i.r z) := by
  obtain ⟨F, hf, rfl, rfl⟩ := h
  exact ⟨_, hf.map i, by rw [Multiset.card_map], by rw [map_ch, Multiset.map_add]⟩

lemma Reads.push (h : X.Reads k s Q (X.charge L ::ₘ D) z)
    (hl : X.rank L = 1) (he : X.Seq b L Q V) :
    X.Reads k (s+1) V D z := by
  obtain ⟨F, hf, rfl, rfl⟩ := h
  exact ⟨_, .cons hl he hf, by rw [Multiset.card_cons],
    by rw [Multiset.add_cons, Multiset.cons_add]⟩

lemma Safe.more (h : X.Safe P k s V D) (hx : P X) (hl : X.rank L = 1)
    (he : X.Seq b L Q V) (hr : X.Reads k s Q D z) : z = 0 := by
  obtain ⟨F, hf, rfl, rfl⟩ := hr
  have hv := h.base hx (.cons hl he hf) (by rw [Multiset.card_cons])
  rw [Multiset.add_cons] at hv
  rcases hv with ⟨h1, h2⟩
  rw [ch_cons, h1, mul_zero, add_zero] at h2
  exact h2

end State

open State

namespace Detects

variable {P : State.{u,v} → Prop} (H : Detects P)
variable {X : State.{u,v}} {b : Bool} {A S M L B V T Q : X.Vec}
  {k s : ℕ} {D : Multiset X.R} {z : X.R}

include H

lemma exchange (hx : P X)
    (h : X.Seq b A S M) (h' : X.Seq b L B M)
    (ha : X.rank A = 1) (hs : X.rank S = 1) (hl : X.rank L = 1) :
    ch k (X.charge S ::ₘ X.charge A ::ₘ D) =
      ch k (X.charge B ::ₘ X.charge L ::ₘ D) := by
  have he := X.det h h' ha hs hl
  have hv : (X.charge S - X.charge L) * (X.charge A - X.charge L) = 0 := by
    refine H.append hx h ⟨_, h'⟩ hl hs fun Y _ i hf => ?_
    rw [map_sub, i.charge, i.charge, hf.eq_of_rank (by rw [i.rank, i.rank, hl, ha]), sub_self]
  apply ch_exchange
  · rw [add_comm, he, add_comm]
  · linear_combination hv + X.charge L * he

lemma hidden_exchange (hx : P X) (safe : X.Safe P k (s+1) V D)
    (hm : X.Seq b M T V) (h : X.Seq b A S M) (h' : X.Seq b L B M)
    (hs : X.rank S = 1) (hl : X.rank L = 1)
    (hr : s = X.rank T) (hq : X.Seq b B T Q)
    (read : X.Reads k s T (X.charge S ::ₘ D) z) :
    X.Reads k s Q (X.charge L ::ₘ D) z := by
  obtain ⟨F, hf, rfl, rfl⟩ := read
  refine ⟨F, Peel.add_hidden hq hf hr, rfl, ?_⟩
  rw [Multiset.cons_add, Multiset.cons_add, eq_comm, ← sub_eq_zero, ch_diff]
  refine H.append hx h ⟨_, h'⟩ hl hs fun Y hy i he => ?_
  obtain ⟨_, he⟩ := he
  have hp := Peel.add_full (i.seq hm)
    (.cons ((i.rank _).trans hs) (Y.swap (i.seq h))
      (.cons ((i.rank _).trans hl) he (.nil _)))
    (hf.map i) (by rw [Multiset.card_map, i.rank, hr])
  rw [Multiset.cons_add, Multiset.cons_add, zero_add] at hp
  have hv := (safe _ hy i _ hp (by simp)).1
  rw [Multiset.add_cons, Multiset.add_cons] at hv
  rwa [map_ch, Multiset.map_cons, Multiset.map_cons, i.charge, i.charge, Multiset.map_add]

lemma visible_exchange (hx : P X)
    (h : X.Seq b A S M) (h' : X.Seq b L B M)
    (ha : X.rank A = 1) (hs : X.rank S = 1) (hl : X.rank L = 1)
    (hq : X.Seq b B T Q)
    (read : X.Reads k s T (X.charge S ::ₘ X.charge A ::ₘ D) z) :
    X.Reads k (s+1) Q (X.charge L ::ₘ D) z := by
  have hb : X.rank B = 1 := by
    have := X.ranks h
    have := X.ranks h'
    omega
  refine Reads.push ?_ hb hq
  obtain ⟨F, hf, rfl, rfl⟩ := read
  refine ⟨_, hf, rfl, ?_⟩
  simp only [Multiset.cons_add]
  exact (H.exchange hx h h' ha hs hl).symm

end Detects

namespace State

def Win (X : State.{u,v}) (P : State.{u,v} → Prop)
    (k s : ℕ) (L Q : X.Vec) (D : Multiset X.R) (z : X.R) : Prop :=
  ∃ Y, P Y ∧ ∃ i : X.Map Y, i.r z ≠ 0 ∧ ∃ t, s = t+1 ∧
    Y.Reads k t (i.v Q) (Y.charge (i.v L) ::ₘ D.map i.r) (i.r z)

end State

namespace Detects

variable {P : State.{u,v} → Prop} (H : Detects P)
include H

/-- Beginning with a prescribed line. -/
theorem grow {X : State.{u,v}} (hx : P X)
    {V L Q : X.Vec} {D : Multiset X.R} {z : X.R} {k s : ℕ} {b : Bool}
    (safe : X.Safe P k s V D) (read : X.Reads k s V D z) (hz : z ≠ 0)
    (hl : X.rank L = 1) (he : X.Seq b L Q V) :
    X.Win P k s L Q D z := by
  induction hv : X.rank V using Nat.strong_induction_on generalizing X s with
  | h n ih =>
    have hr := X.ranks he
    obtain ⟨F, hf, rfl, hval⟩ := read
    rcases hf.head (by omega) b with
      ⟨A, T, G, h1, ha, rfl, hg⟩|⟨A, T, h1, ha, hc, hg⟩
    · -- visible first line
      rw [Multiset.card_cons] at safe ⊢
      have ht : X.Reads k G.card T (X.charge A ::ₘ D) z :=
        ⟨_, hg, rfl, by rw [Multiset.cons_add, ← Multiset.add_cons, hval]⟩
      obtain ⟨Y, hy, i, hz', hp⟩ := H.compare hx h1 he hl hz
      have safer := (safe.pop ha h1).map i
      have read := ht.map i
      rw [Multiset.map_cons, i.charge] at read safer
      have ha' := (i.rank _).trans ha
      have hl' := (i.rank _).trans hl
      rcases hp with ⟨B, h2, h3⟩|⟨S, T', M, B, hs, h2, _, h3, h4, h5⟩
      · refine ⟨Y, hy, i, hz', _, rfl, ?_⟩
        have hb : Y.rank B = 0 := by have := Y.ranks h2; omega
        rw [Y.eq_of_zero h2 hb, ← Y.eq_of_zero (Y.swap h3) hb]
        exact read
      · obtain ⟨Z, hZ, j, hz'', t, ht, read'⟩ :=
          ih (X.rank T) (by have := X.ranks h1; omega) hy safer read hz' hs h2 (i.rank _)
        rw [Multiset.map_cons, j.charge, Multiset.map_map] at read'
        exact ⟨Z, hZ, i.more j, hz'', t+1, congrArg (·+1) ht,
          H.visible_exchange hZ (j.seq h3) (j.seq h4)
            ((j.rank _).trans ha') ((j.rank _).trans hs) ((j.rank _).trans hl')
            (j.seq h5) read'⟩
    · -- hidden block
      obtain ⟨Y, hy, i, hz', hp⟩ := H.compare hx h1 he hl hz
      have ht : X.Reads k F.card T D z := ⟨_, hg, rfl, hval⟩
      have hc' : F.card = Y.rank (i.v T) := hc.trans (i.rank _).symm
      have hl' := (i.rank _).trans hl
      rcases hp with ⟨B, _, h3⟩|⟨S, T', M, B, hs, h2, hm, h3, h4, h5⟩
      · obtain ⟨G, hg, hc, hval⟩ := ht.map i
        exact (hz' ((safe.map i).more hy hl' (i.seq he)
          ⟨_, Peel.add_hidden h3 hg (hc.trans hc'), hc, hval⟩)).elim
      · obtain ⟨Z, hZ, j, hz'', t, ht, read'⟩ :=
          ih (X.rank T) (by have := X.ranks h1; omega) hy (.full hc') (ht.map i) hz' hs h2 (i.rank _)
        rw [Multiset.map_map] at read'
        rw [ht] at safe
        exact ⟨Z, hZ, i.more j, hz'', t, ht,
          H.hidden_exchange hZ (safe.map (i.more j))
            (j.seq hm) (j.seq h3) (j.seq h4) ((j.rank _).trans hs) ((j.rank _).trans hl')
            (by rw [j.rank]; have := Y.ranks h2; omega)
            (j.seq h5) read'⟩

end Detects

end OAI.NumberTheory.Langlands.AG.Tangent
