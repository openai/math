module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Sep

open Finset
open scoped Classical

variable {S P A : Type} [Fintype P]

/-- Positions on which maps differ. -/
def differences {E : Type} (f g : P → E) : Finset P :=
  univ.filter fun i => f i ≠ g i

@[simp] lemma mem_differences {E : Type} (f g : P → E) (i : P) :
    i ∈ differences f g ↔ f i ≠ g i := by simp [differences]

lemma differences_comm {E : Type} (f g : P → E) :
    differences f g = differences g f := by
  ext
  simp [ne_comm]

structure Routing (S P A : Type) [Fintype P] where
  σ : S → Equiv.Perm P
  symbol : S → P → A
  decode : P → A → P
  read (s : S) (i : P) : decode i (symbol s i) = σ s i
  separated : ∀ {s t}, s ≠ t →
    Fintype.card P ≤ 8 * (differences (σ s) (σ t)).card

namespace Packing

variable {Ω : Type} [Fintype Ω]

private lemma greedy (rel : Ω → Ω → Prop) (ball : Ω → Finset Ω) {N : ℕ}
    (self : ∀ x, x ∈ ball x)
    (avoid : ∀ x y, x ∉ ball y → rel x y ∧ rel y x)
    (small : ∀ y, (ball y).card ≤ N)
    (hN : 0 < N)
    (k : ℕ) (hk : k * N ≤ Fintype.card Ω) :
    ∃ T : Finset Ω, T.card = k ∧ (T : Set Ω).Pairwise rel := by
  induction k with
  | zero => exact ⟨∅, by simp⟩
  | succ k ih =>
    have hk' := (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self k) hN).trans_le hk
    obtain ⟨T, hT, hrel⟩ := ih hk'.le
    have h : (T.biUnion ball).card < (univ : Finset Ω).card := by
      rw [card_univ]
      refine lt_of_le_of_lt ?_ hk'
      refine card_biUnion_le.trans ((sum_le_sum (fun y _ => small y)).trans ?_)
      simp [hT]
    obtain ⟨x, _, hx⟩ := exists_mem_notMem_of_card_lt_card h
    simp only [mem_biUnion, not_exists, not_and] at hx
    have hxT : x ∉ T := fun hh => hx x hh (self x)
    refine ⟨insert x T, by simp [hxT, hT], ?_⟩
    rw [coe_insert]
    exact hrel.insert (fun y hy _ => avoid x y (hx y hy))

local notation "r" => Fintype.card P

omit [Fintype Ω] in
private lemma ball_bound [Fintype A] {m : ℕ} (hc : Fintype.card A = 2 ^ (8*m))
    (word : Ω → P → A) (hw : Function.Injective word)
    (y : Ω) (u : Finset Ω)
    (hu : ∀ x ∈ u, 8 * (differences (word x) (word y)).card ≤ r) :
    u.card ≤ 2 ^ (m*r + r) := by
  let d (x : Ω) := differences (word x) (word y)
  rw [pow_add, ← card_univ (α := P), ← card_powerset, card_univ]
  apply card_le_mul_card_image_of_maps_to
    (f := d) (fun _ _ => mem_powerset.mpr (subset_univ _))
  intro s _
  let fiber := u.filter fun x => d x = s
  change fiber.card ≤ _
  obtain hempty | ⟨x, hx⟩ := fiber.eq_empty_or_nonempty
  · simp [hempty]
  obtain ⟨hxu, hx⟩ := mem_filter.mp hx
  have hsmall : 8 * s.card ≤ r := hx ▸ hu x hxu
  have agree (z) (hz : z ∈ fiber) (i : P) (hi : i ∉ s) : word z i = word y i := by
    by_contra h
    exact hi ((mem_filter.mp hz).2 ▸ (mem_differences _ _ _).mpr h)
  calc
    _ ≤ (univ : Finset (s → A)).card := by
      refine card_le_card_of_injOn (fun z i => word z i) (fun _ _ => mem_univ _) ?_
      intro z hz w hw' heq
      apply hw
      funext i
      by_cases hi : i ∈ s
      · exact congrFun heq ⟨i, hi⟩
      · rw [agree z hz i hi, agree w hw' i hi]
    _ ≤ _ := by
      rw [card_univ, Fintype.card_fun, Fintype.card_coe, hc, ← pow_mul,
          mul_comm 8 m, mul_assoc]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left m hsmall)

private lemma factorial_bound {m q : ℕ} (hm : 1 ≤ m) (hq : q = 2 ^ (8*m)) :
    2 ^ (3*m*q) ≤ q.factorial := by
  let t := 2 ^ (8*m - 1)
  have h : q = t * 2 := by
    dsimp [t]
    rw [hq, ← pow_succ]
    congr 1
    omega
  rw [h, show 3*m*(t*2) = 6*m*t by ring, pow_mul, mul_two]
  calc
    _ ≤ (t+1) ^ t := Nat.pow_le_pow_left
      ((Nat.pow_le_pow_right (by decide) (by omega : 6*m ≤ 8*m-1)).trans
        (Nat.le_succ t)) t
    _ ≤ t.factorial * (t+1)^t := Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
    _ ≤ _ := Nat.factorial_mul_pow_le_factorial

private lemma choose [Fintype S] [Fintype A] {m : ℕ} (hm : 1 ≤ m)
    (hs : Fintype.card S = 2 ^ (m*r)) (hc : Fintype.card A = 2 ^ (8*m))
    (word : Ω → P → A) (hw : Function.Injective word)
    (large : 2 ^ (3*m*r) ≤ Fintype.card Ω) :
    ∃ f : S → Ω, ∀ s t, s ≠ t →
      r ≤ 8 * (differences (word (f s)) (word (f t))).card := by
  let d x y := 8 * (differences (word x) (word y)).card
  obtain ⟨T, hT, hp⟩ := greedy
    (fun x y => r ≤ d x y)
    (fun y => univ.filter fun x => d x y ≤ r)
    (by simp [d, differences])
    (by
      intro x y h
      simp at h
      refine ⟨h.le, ?_⟩
      unfold d; rw [differences_comm]
      exact h.le)
    (fun y => ball_bound hc word hw y _ (fun _ h => (mem_filter.mp h).2))
    (Nat.pow_pos (by decide))
    (Fintype.card S)
    (by
      rw [hs, ← pow_add]
      apply le_trans (Nat.pow_le_pow_right (by decide) _) large
      have := Nat.mul_le_mul_right r hm
      rw [mul_assoc]
      omega)
  obtain ⟨e⟩ : Nonempty (S ↪ T) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_coe, hT])
  exact ⟨fun s => e s, fun s t h => hp (e s).property (e t).property
    (fun he => h (e.injective (Subtype.ext he)))⟩

end Packing

theorem exists_routing [Fintype S] [Fintype A] {B : Type} [Fintype B]
    {m : ℕ} (hm : 1 ≤ m)
    (hs : Fintype.card S = 2 ^ (m * Fintype.card P))
    (hc : Fintype.card A = 2 ^ (8*m))
    (e : P ≃ B × A) :
    Nonempty (Routing S P A) := by
  let word (x : B → Equiv.Perm A) (i : P) := x (e i).1 (e i).2
  have injective : Function.Injective word := by
    intro x y h
    ext b a
    simpa [word] using congrFun h (e.symm (b,a))
  have large : 2 ^ (3*m * Fintype.card P) ≤ Fintype.card (B → Equiv.Perm A) := by
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, Fintype.card_perm,
      mul_comm (Fintype.card B), ← mul_assoc, pow_mul]
    exact Nat.pow_le_pow_left (Packing.factorial_bound hm hc) _
  obtain ⟨f, hf⟩ := Packing.choose hm hs hc word injective large
  let route (s : S) :=
    (e.trans (Equiv.prodCongrRight (f s))).trans e.symm
  refine ⟨{
    σ := route
    symbol := fun s => word (f s)
    decode := fun i a => e.symm ((e i).1, a)
    read := fun _ _ => rfl
    separated := ?_
  }⟩
  intro s t h
  have heq : differences (route s) (route t) = differences (word (f s)) (word (f t)) := by
    ext
    simp [route, word, Equiv.prodCongrRight]
  rw [heq]
  exact hf s t h

end OAI.NumberTheory.BSD.Sep
