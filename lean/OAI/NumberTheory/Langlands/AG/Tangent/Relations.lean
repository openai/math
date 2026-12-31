module

public import OAI.NumberTheory.Langlands.AG.Tangent.Growth

import Mathlib.Algebra.Order.Ring.Rat

/-!
# The monic relation

On a detecting collection of states, high complete homogeneous sums on
peelings of cyclic vectors vanish.
-/

public section

namespace OAI.NumberTheory.Langlands.AG.Tangent.Detects

open State

universe u v

variable {P : State.{u,v} → Prop} (H : Detects P)
include H

/-- Two peelings with values in a fixed ratio ≠ 1 both give zero, by
growing the first to match the second. -/
lemma competing {X : State.{u,v}} (hx : P X)
    {k s : ℕ} {V : X.Vec} {D : Multiset X.R} {z : X.R}
    {q : ℕ} (hq : 1 < q)
    (safe : X.Safe P k s V D) (read : X.Reads k s V D z)
    (other : X.Reads k s V D ((q : X.R)*z)) : z = 0 := by
  induction s generalizing X with
  | zero =>
    obtain ⟨F, _, hf, hval⟩ := read
    obtain ⟨G, _, hg, hval'⟩ := other
    rw [Multiset.card_eq_zero.mp hf] at hval
    rw [Multiset.card_eq_zero.mp hg, hval] at hval'
    have h1 : (q : ℚ) ≠ 1 := by exact_mod_cast hq.ne'
    have hu := (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr h1)).map (algebraMap ℚ X.R)
    rw [map_sub, map_natCast, map_one] at hu
    exact hu.mul_right_eq_zero.mp (by rw [sub_mul, one_mul, sub_eq_zero]; exact hval'.symm)
  | succ s ih =>
    by_contra hz
    obtain ⟨G, hg, hc, hval⟩ := other
    cases hg with
    | nil => simp at hc
    | @cons b L Q _ F hl he hf =>
      have hr : X.Reads k s Q (X.charge L ::ₘ D) ((q : X.R)*z) :=
        ⟨_, hf, by simpa using hc, by rw [Multiset.cons_add, ← Multiset.add_cons, hval]⟩
      obtain ⟨Y, hy, i, hz, t, ht, hw⟩ := H.grow hx safe read hz hl he
      cases Nat.succ.inj ht
      have safer := (safe.pop hl he).map i
      have hq := hr.map i
      rw [Multiset.map_cons, i.charge] at safer hq
      exact hz (ih hy safer hw (by rw [map_mul, map_natCast] at hq; exact hq))

lemma transport {X : State.{u,v}} (hx : P X)
    {k s : ℕ} {V W : X.Vec} {D : Multiset X.R} {z : X.R}
    (safe : ∀ U, X.Route V U → X.Safe P k s U D)
    (read : X.Reads k s V D z) (hz : z ≠ 0)
    (r : X.Route V W) :
    ∃ Y, P Y ∧ ∃ i : X.Map Y, i.r z ≠ 0 ∧ Y.Reads k s (i.v W) (D.map i.r) (i.r z) := by
  induction r with
  | refl => exact ⟨X, hx, _, hz, read.map (identity X)⟩
  | tail r h ih =>
    obtain ⟨Y, hy, i, hz', hr⟩ := ih
    obtain ⟨_, _, _, _, hl, he, he'⟩ := h.map i
    obtain ⟨Z, hZ, j, hz'', t, rfl, hread⟩ :=
      H.grow hy ((safe _ r).map i) hr hz' hl he
    rw [Multiset.map_map] at hread
    exact ⟨Z, hZ, i.more j, hz'', hread.push ((j.rank _).trans hl) (j.seq he')⟩

theorem relations {X : State.{u,v}} (hx : P X) : X.Relations := by
  intro V F k r hp hr
  induction hd : X.rank V - F.card using Nat.strong_induction_on generalizing X k with
  | h d ih =>
    have hcard := hp.card_le
    cases k with
    | zero => omega
    | succ k =>
      have safe (U) (s : X.Route V U) : X.Safe P k F.card U 0 := by
        intro Y hy i G hg hc
        have hcard' := hg.card_le
        have he : Y.rank (i.v U) = X.rank V := (i.rank _).trans s.rank.symm
        have hlt : Y.rank (i.v U) - G.card < d := by omega
        have hy' : Y.Cyclic (i.v U) := (Cyclic.route r s).map i
        rw [Multiset.map_zero, zero_add]
        exact ⟨ih _ hlt hy k hy' hg (by omega) rfl, ih _ hlt hy _ hy' hg (by omega) rfl⟩
      let z := ch (k+1) F
      let q := X.q^(k+1)
      have hq : 1 < q := one_lt_pow₀ X.lt_q (Nat.succ_ne_zero k)
      have read : X.Reads k F.card V 0 z := ⟨_, hp, rfl, by rw [zero_add]⟩
      have read' : X.Reads k F.card (X.fr V) 0 ((q : X.R)*z) :=
        ⟨_, hp.fr, by simp, by simp [ch_scale, q, z]⟩
      by_contra hz
      obtain ⟨Y, hy, i, hz', h⟩ := H.transport hx safe read hz r
      have h' := read'.map i
      rw [map_mul, map_natCast] at h'
      exact hz' (H.competing hy hq ((safe _ r).map i) h h')

end OAI.NumberTheory.Langlands.AG.Tangent.Detects

namespace OAI.NumberTheory.Langlands.AG.Tangent.State

lemma Relations.pair {X : State} (h : X.Relations)
    {V A B T : X.Vec} {b c : Bool} (hv : X.Cyclic V)
    (ha : X.rank A = 1) (hb : X.rank B = 1)
    (hs : X.Seq b A T V) (ht : X.First c B T) :
    ch (X.rank V - 1) (X.charge A ::ₘ ({X.charge B} : Multiset X.R)) = 0 :=
  let ⟨_, ht⟩ := ht
  h _ hv (.cons ha hs (.cons hb ht (.nil _))) (by simp; omega)

end OAI.NumberTheory.Langlands.AG.Tangent.State
