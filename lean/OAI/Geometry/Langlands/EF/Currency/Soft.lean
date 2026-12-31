module

public import OAI.Geometry.Langlands.EF.Currency.Pattern
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.Data.Set.Finite.Lattice
import OAI.Geometry.Langlands.EF.FS.FastSum
import Mathlib.Tactic.Ring
import OAI.Geometry.Langlands.EF.Obar.ObarRules

/-!
# Pre-height two-bar calculus

Temporarily ignore heights: absolute totals for final two-bar expansions
will follow directly from bounded-width networks and term counts.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Currency

open Obar

variable {ι κ : Type} {w : ι → Pair} {x : ℤ} {s : ι → ℤ}

namespace Soft

lemma congr {w' : ι → Pair} {x' : ℤ} {s' : ι → ℤ} (h : Soft w x s)
    (hw : ∀ i, w i = w' i) (hx : x = x') (hs : ∀ i, s i = s' i) : Soft w' x' s' := by
  rw [← funext hw, ← hx, ← funext hs]
  exact h

lemma zero (w : ι → Pair) : Soft w 0 (fun _ => 0) :=
  ⟨0, Four.zero _ _⟩

section

variable [Finite ι]

lemma coarsen [Finite κ] [DecidableEq κ]
    {w' : κ → Pair} {s' : κ → ℤ}
    (h : Soft w x s) (φ : ι → κ) (hw : ∀ i, w' (φ i) = w i)
    (hs : ∀ j, s' j = ∑ᶠ i, if φ i = j then s i else 0) : Soft w' x s' := by
  obtain ⟨_, h⟩ := h
  exact ⟨_, h.coarsen φ (fun i _ => Prod.ext (hw i) rfl) hs⟩

lemma embed [Finite κ] {w' : κ → Pair} {s' : κ → ℤ}
    (h : Soft w x s) (φ : ι ↪ κ)
    (hw : ∀ i, w' (φ i) = w i) (hs : ∀ i, s' (φ i) = s i)
    (hz : ∀ j ∉ Set.range φ, s' j = 0) : Soft w' x s' := by
  classical
  let := Fintype.ofFinite ι
  apply h.coarsen φ hw
  intro j
  rw [finsum_eq_sum_of_fintype]
  by_cases m : j ∈ Set.range φ
  · obtain ⟨i, rfl⟩ := m
    simp [hs]
  · simp [hz j m, show ∀ i, φ i ≠ j from fun i e => m ⟨i, e⟩]

lemma scale (h : Soft w x s) (a : ℤ) : Soft w (a*x) (fun i => a*s i) := by
  obtain ⟨_, h⟩ := h
  have b : |(a : ℚ)| ≤ 2^a.natAbs := by
    simpa using (Nat.cast_le (α := ℚ)).mpr
      (Nat.lt_two_pow_self (n := a.natAbs)).le
  exact ⟨_, h.scale b⟩

lemma sum [Finite κ] {x : κ → ℤ} {s : κ → ι → ℤ}
    (h : ∀ j, Soft w (x j) (s j)) :
    Soft w (∑ᶠ j, x j) (fun i => ∑ᶠ j, s j i) := by
  choose b hb using h
  obtain ⟨_, ht⟩ := (Set.finite_range b).bddAbove
  exact ⟨_, Four.sum Nat.lt_two_pow_self.le fun j =>
    (hb j).mono (ht (Set.mem_range_self j))⟩

lemma two (h : Soft w x s) {N : ℕ} (hb : ∑ᶠ i, |(s i : ℚ)| ≤ 2^N) :
    Two N w x s := by
  obtain ⟨_, h⟩ := h
  exact Two.mk (Two.identity h) (Two.pos h) hb

lemma of_identity (h : (x : ℚ) = ∑ᶠ i, 2 ^ signed (w i) * (s i : ℚ))
    (hw : ∀ i, (w i).1 = 0 ∨ (w i).2 = 0) :
    Soft w x s := by
  let := Fintype.ofFinite ι
  refine ⟨∑ i, (s i).natAbs, Two.mk h (fun f => ?_) ?_⟩
  · refine ⟨x * f 0 + ∑ i, s i * (f (w i).1 - 2 ^ (w i).1 * f 0), ?_⟩
    push_cast
    rw [h, FS.sum_mul, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rcases hw i with e|e
    · simp [e, signed]
    · simp [e, signed]
      ring
  · rw [finsum_eq_sum_of_fintype]
    simpa using (Nat.cast_le (α := ℚ)).mpr
      (Nat.lt_two_pow_self (n := ∑ i, (s i).natAbs)).le

lemma prod {K : ι → Type} [∀ i, Finite (K i)] {x : ι → ℤ}
    {s : ∀ i, K i → ℤ} {w : ∀ i, K i → Pair}
    (h : ∀ i, Soft (w i) (x i) (s i)) :
    Soft (fun a : ∀ i, K i => ∑ᶠ i, w i (a i))
      (∏ᶠ i, x i) (fun a => ∏ᶠ i, s i (a i)) := by
  choose b hb using h
  exact ⟨_, Two.prod hb⟩

end

end Soft

end OAI.Geometry.Langlands.EF.Currency
