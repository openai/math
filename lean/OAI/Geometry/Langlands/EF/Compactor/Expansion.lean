module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Existence of the two sparse graphs for compaction -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.Geometry.Langlands.EF.Compactor

open Finset

variable {n m d : ℕ}

/-- The slots offered to a set of sites. -/
def hood (g : Fin n × Fin d → Fin m) (s : Finset (Fin n)) : Finset (Fin m) :=
  (s ×ˢ univ).image g

private lemma density {I : Type} [Fintype I] [DecidableEq I]
    (s : Finset I) (t : Finset (Fin m)) (hm : 0 < m) :
    ((Fintype.piFinset (fun i => if i ∈ s then t else univ)).card : ℚ) =
      ((t.card : ℚ) / m)^s.card * Fintype.card (I → Fin m) := by
  calc
    _ = ∏ i : I, ((if i ∈ s then (t.card : ℚ) / m else 1) * (m : ℚ)) := by
      rw [Fintype.card_piFinset, Nat.cast_prod]
      refine prod_congr rfl fun i _ => ?_
      by_cases h : i ∈ s
      · simp [h, div_mul_cancel₀ _ (by positivity : (m : ℚ) ≠ 0)]
      · simp [h]
    _ = _ := by
      rw [prod_mul_distrib, Fintype.prod_ite_mem]
      simp [div_pow]

private lemma union_bound {I J : Type} (s : Finset I) (f : I → Finset J) [DecidableEq J]
    (a : ℚ) (h : ∀ i ∈ s, ((f i).card : ℚ) ≤ a) :
    ((s.biUnion f).card : ℚ) ≤ s.card * a := by
  refine (Nat.cast_le (α := ℚ) |>.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  simpa using sum_le_sum h

private lemma geom (b : ℕ) : (∑ k ∈ range b, (1/2 : ℚ)^(k+1)) < 1 := by
  have e : (∑ k ∈ range b, (1/2 : ℚ)^(k+1)) + (1/2)^b = 1 := by
    induction b with
    | zero => simp
    | succ b ih => rw [sum_range_succ, pow_succ]; linarith
  exact (lt_add_of_pos_right _ (by positivity)).trans_eq e

private lemma union_small {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (b : ℕ) (F : ℕ → Finset I)
    (h : ∀ k < b, ((F (k+1)).card : ℚ) ≤ (1/2)^(k+1) * Fintype.card I) :
    ∃ i, ∀ k, 0 < k → k ≤ b → i ∉ F k := by
  have small : (((range b).biUnion fun k => F (k+1)).card : ℚ) < Fintype.card I := by
    refine (Nat.cast_le (α := ℚ) |>.mpr card_biUnion_le).trans_lt ?_
    rw [Nat.cast_sum]
    refine (sum_le_sum fun k hk => h k (mem_range.mp hk)).trans_lt ?_
    rw [← sum_mul]
    exact (mul_lt_mul_of_pos_right (geom b) (by positivity)).trans_eq (one_mul _)
  by_contra! hh
  refine small.not_ge ?_
  rw [← card_univ, Nat.cast_le]
  refine card_le_card fun i _ => ?_
  obtain ⟨_|k, hp, hb, hm⟩ := hh i
  · omega
  exact mem_biUnion.mpr ⟨k, mem_range.mpr hb, hm⟩

/-- Avoid deficient neighborhoods by counting. -/
private lemma graph (P : ℕ → Prop) (r : ℕ → ℕ) (hm : 0 < m)
    (h : ∀ k, 0 < k → k ≤ n → P k →
      r k ≤ m ∧ (n.choose k : ℚ) * m.choose (r k) *
        ((r k : ℚ) / m)^(k*d) ≤ (1/2)^k) :
    ∃ g : Fin n × Fin d → Fin m, ∀ s : Finset (Fin n),
      0 < s.card → P s.card → r s.card < (hood g s).card := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let G := Fin n × Fin d → Fin m
  let B (s : Finset (Fin n)) (t : Finset (Fin m)) : Finset G :=
    Fintype.piFinset fun i => if i ∈ s ×ˢ univ then t else univ
  let F (k : ℕ) := if P k then (univ.powersetCard k).biUnion fun s =>
    (univ.powersetCard (r k)).biUnion (B s) else ∅
  obtain ⟨g, hg⟩ := union_small n F (by
    rintro k hk
    generalize hK : k + 1 = K
    dsimp only [F]
    split
    case isFalse => rw [card_empty]; positivity
    case isTrue hP =>
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (h K (by omega) (by omega) hP).2
        (by positivity))
      rw [mul_assoc, mul_assoc]
      have cardU (a b : ℕ) :
          a.choose b = ((univ : Finset (Fin a)).powersetCard b).card := by simp
      rw [cardU n, cardU m]
      apply union_bound
      intro s hs
      apply union_bound
      intro t ht
      unfold B
      rw [density _ _ hm, (mem_powersetCard.mp ht).2, card_product,
        (mem_powersetCard.mp hs).2, card_univ, Fintype.card_fin])
  refine ⟨g, fun s hs hP => ?_⟩
  have sn : s.card ≤ n := by simpa using card_le_univ s
  by_contra! hle
  obtain ⟨t, ht, -, ht'⟩ := exists_subsuperset_card_eq (subset_univ _) hle
    (by simpa using (h _ hs sn hP).1)
  apply hg _ hs sn
  unfold F
  rw [ite_eq_left hP]
  refine mem_biUnion.mpr ⟨s, by simp, mem_biUnion.mpr ⟨t, by simp [ht'], ?_⟩⟩
  unfold B
  rw [Fintype.mem_piFinset]
  intro i
  split
  · exact ht (mem_image_of_mem _ ‹_›)
  · exact mem_univ _

private lemma choose (n k : ℕ) (hk : 0 < k) :
    (n.choose k : ℚ) ≤ (4 * (n : ℚ) / k)^k := by
  rw [div_pow, le_div_iff₀ (by positivity)]
  suffices n.choose k * k^k ≤ (4*n)^k by exact_mod_cast this
  calc
    _ ≤ n.choose k * (2*k).descFactorial k := by
      gcongr
      refine le_trans ?_ (Nat.pow_sub_le_descFactorial _ _)
      gcongr
      omega
    _ = (2*k).choose k * n.descFactorial k := by
      simp only [Nat.descFactorial_eq_factorial_mul_choose]
      ac_rfl
    _ ≤ 2 ^ (2*k) * n ^ k :=
      Nat.mul_le_mul (Nat.choose_le_two_pow _ _) (Nat.descFactorial_le_pow _ _)
    _ = _ := by rw [pow_mul, mul_pow]; rfl

/-- Sparsity denominator. -/
def D : ℕ := 50000000

/-- Graph into compressed slots with near lossless expansion on sparse sets. -/
lemma sparse_graph (hn : 2 ≤ n) :
    ∃ g : Fin n × Fin 8 → Fin (n/2), ∀ s : Finset (Fin n),
      0 < s.card → D * s.card ≤ 2*n → 6 * s.card < (hood g s).card := by
  let m := n / 2
  have hm : 0 < m := by unfold m; omega
  apply graph (fun k => D * k ≤ 2*n) (fun k => 6*k) hm
  intro k hk _ h
  constructor
  · unfold D at h; unfold m; omega
  calc
    _ ≤ (4 * (n:ℚ)/k)^k * (4 * (m:ℚ)/(6*k:ℕ))^(6*k) * _ := by
      gcongr <;> exact choose _ _ (by omega)
    _ = (589824 * (n:ℚ) * k / m^2)^k := by
      push_cast
      rw [show k*8 = 8*k by omega, pow_mul _ 6, pow_mul _ 8, ← mul_pow, ← mul_pow]
      congr 1
      field_simp
      ring
    _ ≤ _ := by
      gcongr ?_^_
      rw [div_le_iff₀ (by positivity)]
      have h₁ : (n : ℚ) ≤ 3 * m := by exact_mod_cast (show n ≤ 3*m by unfold m; omega)
      have h₂ : 50000000 * (k : ℚ) ≤ 6 * m := by
        exact_mod_cast (show 50000000*k ≤ 6*m by unfold m; unfold D at h; omega)
      nlinarith [mul_le_mul h₁ h₂ (by positivity) (by positivity)]

/-- For the first round of greedy pairing, a graph hitting any two large subsets
of equal size. -/
lemma hit_graph : ∃ d : ℕ, ∀ n : ℕ, 0 < n →
    ∃ g : Fin n × Fin d → Fin n, ∀ s t : Finset (Fin n),
      s.card = t.card → (∀ i ∈ s, ∀ j, g (i, j) ∉ t) → D * s.card ≤ n := by
  have dp : (0 : ℚ) < D := by unfold D; positivity
  obtain ⟨d, hd⟩ := exists_pow_lt_of_lt_one
    (by positivity : (0 : ℚ) < (1/2)/(4 * D)^2)
    (sub_lt_self (1 : ℚ) (by positivity : (0 : ℚ) < 1 / D))
  refine ⟨d, fun n hn => ?_⟩
  obtain ⟨g, hg⟩ := graph (n := n) (d := d) (fun k => n < D*k) (n - ·) hn (by
    intro k hk le hP
    refine ⟨Nat.sub_le .., ?_⟩
    have h : (n : ℚ) < D*k := by exact_mod_cast hP
    have a : (n.choose k : ℚ) ≤ (4 * D)^k := by
      refine (choose n k hk).trans ?_
      gcongr
      rw [div_le_iff₀ (by positivity)]
      linarith
    rw [Nat.choose_symm le, Nat.mul_comm k d, pow_mul]
    calc
      _ ≤ (4 * (D:ℚ))^k * (4*D)^k * ((1 - 1 / D)^d)^k := by
        gcongr
        rw [Nat.cast_sub le]
        field_simp
        linarith
      _ ≤ _ := by
        rw [← mul_pow, ← mul_pow, ← sq, mul_comm ((4 * (D:ℚ))^2)]
        have hp : (0 : ℚ) ≤ 1 - 1 / D := by norm_num [D]
        gcongr
        exact (lt_div_iff₀ (by positivity) |>.mp hd).le)
  refine ⟨g, fun s t he hempty => ?_⟩
  by_contra! h
  apply (hg s (by by_contra! hh; rw [Nat.eq_zero_of_le_zero hh, mul_zero] at h; omega) h).not_ge
  have sub : hood g s ⊆ tᶜ := by
    intro i hi
    obtain ⟨⟨j, k⟩, hj, rfl⟩ := mem_image.mp hi
    exact mem_compl.mpr (hempty j (mem_product.mp hj).1 k)
  simpa [card_compl, he] using card_le_card sub

end OAI.Geometry.Langlands.EF.Compactor
