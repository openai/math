module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stencil
public import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Pi.Interval
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith

/-!
# Paving boxes and independence of cells
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Paving

variable {ι : Type} {N : ℕ}

@[expose] public noncomputable def base (N : ℕ) : Box ι :=
  fun _ => (1/N, 0)

@[expose] public noncomputable def cell (N : ℕ) (z : ι → ℤ) : Box ι :=
  base N + post N z

@[expose] public noncomputable def vol [Fintype ι] (b : Box ι) : ℝ :=
  ∏ i, max ((b i).1 + (b i).2) 0

open Finset

public theorem base_pos [Fintype ι] (hN : 0 < N) :
    0 < vol (base (ι := ι) N) :=
  prod_pos fun _ _ => lt_of_lt_of_le (show (0:ℝ) < 1 / N + 0 by positivity) (le_max_left ..)

public theorem vol_zero [Fintype ι] {b : Box ι} (i : ι)
    (h : (b i).1 + (b i).2 ≤ 0) :
    vol b = 0 :=
  prod_eq_zero (mem_univ i) (max_eq_right h)

lemma length (hN : 0 < N) (x y : ℤ) :
    ( #(Icc (-y) x) : ℝ) * max (1 / (N:ℝ) + 0) 0 =
      max (1 / N + x / (N:ℝ) + (0 + y / N)) 0 := by
  have hp : 0 < (N : ℝ) := by exact_mod_cast hN
  rw [Int.card_Icc, ← Int.cast_natCast, show ∀ z : ℤ, (z.toNat : ℤ) = max z 0 from by omega,
    Int.cast_max, add_zero, max_eq_left (by positivity : (0:ℝ) ≤ 1/N),
    zero_add, ← add_div, ← add_div]
  push_cast
  rw [sub_neg_eq_add, add_comm (x : ℝ) 1, mul_one_div, ← max_div_div_right hp.le, zero_div]

lemma step (hN : 0 < N) (x : ℝ) :
    x ≤ (⌈x * N⌉ : ℝ) / N ∧
    (⌈x * N⌉ : ℝ) / N ≤ x + 1 / N := by
  have hp : 0 < (N : ℝ) := by exact_mod_cast hN
  constructor
  · exact (le_div_iff₀ hp).mpr (Int.le_ceil _)
  rw [div_le_iff₀ hp, add_mul, one_div, inv_mul_cancel₀ hp.ne']
  exact (Int.ceil_lt_add_one _).le

/-- Cover the translate of the base by a box tiled with cells whose
anchors are within one step of the shift box. -/
public theorem cover [Fintype ι] (hN : 0 < N) (b : Box ι) :
    ∃ (s : Finset (ι → ℤ)) (c : Box ι),
      base N + b ≤ c ∧ (∀ z ∈ s, cell N z ≤ c) ∧
      s.card * vol (base (ι := ι) N) = vol c ∧
      ∀ z ∈ s, post N z ≤ b + pad (1/N) := by
  classical
  let x (i : ι) := ⌈(b i).1 * N⌉
  let y (i : ι) := ⌈(b i).2 * N⌉
  let d : Box ι := fun i => (x i / N, y i / N)
  have h z (hz : z ∈ Icc (-y) x) : post N z ≤ d := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp hz
    intro i
    constructor
    · exact div_le_div_of_nonneg_right (Int.cast_le.mpr (hu i)) (Nat.cast_nonneg _)
    · change -((z i : ℝ) / N) ≤ _
      rw [← neg_div, ← Int.cast_neg]
      exact div_le_div_of_nonneg_right (Int.cast_le.mpr (neg_le.mp (hl i))) (Nat.cast_nonneg _)
  refine ⟨Icc (-y) x, base N + d, add_le_add le_rfl ?_,
    fun z hz => add_le_add le_rfl (h z hz), ?_, fun z hz => (h z hz).trans ?_⟩
  · exact fun _ => ⟨(step hN _).1, (step hN _).1⟩
  · rw [vol, vol, Pi.card_Icc, Nat.cast_prod, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => length hN (x i) (y i)
  · exact fun _ => ⟨(step hN _).2, (step hN _).2⟩


variable {Space : Type*} [AddCommGroup Space]

lemma cut
    (w : Box ι → AddSubgroup Space) (hmono : Monotone w)
    (hsep : ∀ b c : Box ι, ∀ i, (b i).1 + (c i).2 ≤ 0 → w b ⊓ w c = ⊥)
    (hN : 0 < N) {J : Type*} (s : Finset J) (hs : s.Nonempty)
    (z : J → ι → ℤ) (x : J → Space)
    (hx : ∀ j ∈ s, x j ∈ w (cell N (z j)))
    (he : ∑ j ∈ s, x j = 0) (i : ι) (k : ℤ) :
    (∑ j ∈ s with z j i < k, x j) = 0 ∧
    (∑ j ∈ s with ¬z j i < k, x j) = 0 := by
  classical
  let d := s.sup' hs (fun j => cell N (z j))
  have hd (j : J) (hj : j ∈ s) : cell N (z j) ≤ d :=
    le_sup' (f := fun j => cell N (z j)) hj
  let pt : ℝ := k / N
  let b := Function.update d i (pt, (d i).2)
  let c := Function.update d i ((d i).1, -pt)
  have hbc := hsep b c i (by simp [b,c])
  have hp : 0 ≤ (N : ℝ) := (Nat.cast_pos.mpr hN).le
  have hb : (∑ j ∈ s with z j i < k, x j) ∈ w b := by
    apply sum_mem
    intro j hj
    obtain ⟨hj,hk⟩ := mem_filter.mp hj
    apply hmono (a := cell N (z j)) _ (hx j hj)
    intro a
    unfold b
    by_cases ha : a = i
    · rw [ha, Function.update_self]
      refine ⟨?_, (hd j hj i).2⟩
      change 1 / (N : ℝ) + z j i / N ≤ k / N
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast show 1 + z j i ≤ k by omega) hp
    · rw [Function.update_of_ne ha]
      exact hd j hj a
  have hc : (∑ j ∈ s with ¬z j i < k, x j) ∈ w c := by
    apply sum_mem
    intro j hj
    obtain ⟨hj,hk⟩ := mem_filter.mp hj
    apply hmono (a := cell N (z j)) _ (hx j hj)
    intro a
    unfold c
    by_cases ha : a = i
    · rw [ha, Function.update_self]
      refine ⟨(hd j hj i).1, ?_⟩
      change 0 + -(z j i / (N : ℝ)) ≤ -pt
      rw [zero_add]
      exact neg_le_neg (div_le_div_of_nonneg_right (Int.cast_le.mpr (not_lt.mp hk)) hp)
    · rw [Function.update_of_ne ha]
      exact hd j hj a
  have hab := (sum_filter_add_sum_filter_not s (fun j => z j i < k) x).trans he
  have h := eq_neg_of_add_eq_zero_left hab
  have hz : (∑ j ∈ s with z j i < k, x j) ∈ w b ⊓ w c :=
    ⟨hb, by rw [h]; exact (w c).neg_mem hc⟩
  rw [hbc, AddSubgroup.mem_bot] at hz
  rw [hz, zero_add] at hab
  exact ⟨hz,hab⟩

/-- Distinct cells are independent by separation along single coordinates. -/
public theorem independent
    (w : Box ι → AddSubgroup Space) (hmono : Monotone w)
    (hsep : ∀ b c : Box ι, ∀ i, (b i).1 + (c i).2 ≤ 0 → w b ⊓ w c = ⊥)
    (hN : 0 < N) {J : Type*} (s : Finset J)
    (z : J → ι → ℤ) (hz : Function.Injective z)
    (x : J → Space)
    (hx : ∀ j ∈ s, x j ∈ w (cell N (z j)))
    (he : ∑ j ∈ s, x j = 0) :
    ∀ j ∈ s, x j = 0 := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro j hj
    by_cases h : ∀ k ∈ s, k = j
    · rwa [sum_eq_single_of_mem j hj (fun k hk hn => (hn (h k hk)).elim)] at he
    push Not at h
    obtain ⟨k,hk,hne⟩ := h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (hz.ne hne)
    rcases hi.lt_or_gt with hi | hi
    · apply ih _ _ (fun _ h => hx _ (mem_filter.mp h).1)
        (cut w hmono hsep hN s ⟨j,hj⟩ z x hx he i (z j i)).2 j
        (mem_filter.mpr ⟨hj,lt_irrefl _⟩)
      exact ⟨filter_subset .., fun sub => (mem_filter.mp (sub hk)).2 hi⟩
    · apply ih _ _ (fun _ h => hx _ (mem_filter.mp h).1)
        (cut w hmono hsep hN s ⟨j,hj⟩ z x hx he i (z k i)).1 j
        (mem_filter.mpr ⟨hj,hi⟩)
      exact ⟨filter_subset .., fun sub => lt_irrefl _ (mem_filter.mp (sub hk)).2⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Paving
