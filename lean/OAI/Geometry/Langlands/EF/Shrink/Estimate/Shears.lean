module

public import OAI.Geometry.Langlands.EF.Shrink.Estimate.Warm
import OAI.Geometry.Langlands.EF.Shrink.Estimate.Walsh
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A small family of shears

By the Walsh calculation it suffices to avoid too many collisions on the
dual side. Choose simultaneously many random binary matrices as candidate
shears. A first-moment argument (on 2 to the number of collisions) suffices.
-/

noncomputable section

namespace OAI.Geometry.Langlands.EF.Shrink.Estimate

open Finset

variable {k l : ℕ}

namespace Walsh

private abbrev Col (k l : ℕ) := Fin k → Bits2 l

private def turn (p : Col k l) : Bits2 k →+ Bits2 l where
  toFun c i := ∑ j, p j i * c j
  map_zero' := funext fun i => by simp
  map_add' x y := funext fun i => by simp [mul_add, sum_add_distrib]

private def dual (a : Bits2 l) (p : Col k l) : Bits2 k :=
  fun i => dot a (p i)

private theorem dot_turn (p : Col k l) (a : Bits2 l) (c : Bits2 k) :
    dot a (turn p c) = dot (dual a p) c := by
  change (∑ i, a i * ∑ j, p j i * c j) = ∑ j, (∑ i, a i * p j i) * c j
  simp_rw [sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

private theorem dual_surj {a : Bits2 l} (ha : a ≠ 0) (b : Bits2 k) :
    ∃ p, dual a p = b := by
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! h
    exact ha (funext h)
  have ho : a i = 1 := (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) _ hi
  refine ⟨fun t j => if i = j then b t else 0, funext fun t => ?_⟩
  exact (dot_coord a i (b t)).trans (by rw [ho, one_mul])

private def hit (a : Bits2 l) (b : Bits2 k) (p : Col k l) : ℕ :=
  if a ≠ 0 ∧ dual a p = b then 1 else 0

private theorem hit_total (a : Bits2 l) (b : Bits2 k) :
    ∑ p, (hit a b p : ℝ) ≤ Fintype.card (Col k l) / 2^k := by
  by_cases ha : a = 0
  · subst a
    simp only [hit, ne_eq, not_true_eq_false, false_and, ↓reduceIte, Nat.cast_zero,
      sum_const_zero]
    positivity
  have flat (y : Bits2 k) : ∑ p, (hit a b p : ℝ) = ∑ p, (hit a y p : ℝ) := by
    obtain ⟨q, hq⟩ := dual_surj ha (y-b)
    refine Fintype.sum_equiv (Equiv.addRight q) _ _ fun p => ?_
    change _ = ((hit a y (p+q) : ℕ) : ℝ)
    have hadd : dual a (p+q) = dual a p + dual a q :=
      funext fun j => dot_add _ _ _
    have h : dual a (p+q) = y ↔ dual a p = b := by
      rw [hadd, hq, add_comm, ← add_right_inj (a := y-b) (b := dual a p) (c := b),
        sub_add_cancel]
    simp only [hit, h]
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_eq
  calc
    _ = ∑ _y : Bits2 k, ∑ p, (hit a b p : ℝ) := by simp [mul_comm]
    _ = ∑ y, ∑ p, (hit a y p : ℝ) := sum_congr rfl fun y _ => flat y
    _ = (Fintype.card (Col k l) : ℝ) := by rw [sum_comm]; simp [hit, ha]

private abbrev Sample (k l : ℕ) := Tests k l → Col k l

private theorem moment (a : Bits2 l) (b : Bits2 k) :
    ∑ p : Sample k l, (2:ℝ)^(∑ i, hit a b (p i)) ≤
      Fintype.card (Sample k l) * (1+1/(2:ℝ)^k)^Fintype.card (Tests k l) := by
  have bit (q) : (2:ℝ)^(hit a b q) = 1 + (hit a b q : ℝ) := by
    unfold hit; split <;> norm_num
  have hc : Fintype.card (Sample k l) =
      Fintype.card (Col k l) ^ Fintype.card (Tests k l) := Fintype.card_fun
  simp_rw [← prod_pow_eq_pow_sum, bit]
  rw [← Fintype.prod_sum (fun (_ : Tests k l) q => 1 + (hit a b q : ℝ)),
    prod_const, card_univ, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one,
    hc, Nat.cast_pow, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [mul_add, mul_one, ← mul_div_assoc, mul_one]
  exact add_le_add (le_refl _) (hit_total a b)

private def potential (p : Sample k l) : ℝ :=
  ∑ a, ∑ b, (2:ℝ)^(∑ i, hit a b (p i))

private theorem total (k l : ℕ) :
    ∑ p : Sample k l, potential p ≤ Fintype.card (Sample k l) * (2:ℝ)^(8*(k+l+1)) := by
  let N := k+l+1
  have aux : (1+1/(2:ℝ)^k)^Fintype.card (Tests k l) ≤ (3^4)^N := by
    have he : (1+1/(2:ℝ)^k)^(2^k) ≤ 3 := by
      rw [add_comm]
      apply le_trans (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _)
      rw [← Real.exp_nat_mul, Nat.cast_pow, Nat.cast_ofNat, mul_one_div_cancel
        (by positivity : (2:ℝ)^k ≠ 0)]
      exact Real.exp_one_lt_three.le
    rw [Fintype.card_fin, mul_comm 4, pow_mul, pow_mul]
    exact pow_le_pow_left₀ (by positivity)
      (pow_le_pow_left₀ (by positivity) he 4) N
  unfold potential
  rw [sum_comm]
  calc
    _ ≤ ∑ _a : Bits2 l, ∑ _b : Bits2 k, Fintype.card (Sample k l) * ((3:ℝ)^4)^N := by
      refine sum_le_sum fun a _ => ?_
      rw [sum_comm]
      exact sum_le_sum fun b _ => (moment a b).trans
        (mul_le_mul_of_nonneg_left aux (by positivity))
    _ = Fintype.card (Sample k l) * ((2:ℝ)^(k+l) * (3^4)^N) := by
      simp only [sum_const, card_univ, card_bits, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        _ ≤ (2:ℝ)^N * (3^4)^N := mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)) (by positivity)
        _ ≤ _ := by
          rw [← mul_pow, pow_mul (2:ℝ) 8]
          exact pow_le_pow_left₀ (by positivity) (by norm_num) _

theorem exists_spec (k l : ℕ) :
    ∃ s : Tests k l → (Bits2 k →+ Bits2 l), ShearSpec s := by
  have hex : ∃ p : Sample k l, potential p ≤ (2:ℝ)^(8*(k+l+1)) := by
    by_contra! h
    have strict := sum_lt_sum_of_nonempty univ_nonempty (fun p _ => h p)
    rw [sum_const, card_univ, nsmul_eq_mul] at strict
    exact strict.not_ge (total k l)
  obtain ⟨p, hp⟩ := hex
  refine ⟨fun i => turn (p i), of_collision _ (fun i a => dual a (p i))
    (fun _ => dot_turn _) ?_⟩
  intro a ha b
  have he : (∑ i, hit a b (p i)) ≤ 8*(k+l+1) := by
    apply (pow_le_pow_iff_right₀ (show (1:ℝ)<2 by norm_num)).mp
    apply le_trans _ hp
    apply le_trans _ (single_le_sum (fun _ _ => by positivity) (mem_univ a))
    exact single_le_sum (f := fun b => (2:ℝ)^(∑ i, hit a b (p i)))
      (fun _ _ => by positivity) (mem_univ b)
  have h : (∑ i, (hit a b (p i) : ℝ)) ≤ 8*((k:ℝ)+l+1) := by exact_mod_cast he
  simp only [hit, ha, ne_eq, not_false_eq_true, true_and, apply_ite Nat.cast,
    Nat.cast_one, Nat.cast_zero] at h
  rw [Fintype.card_fin]
  push_cast
  exact (mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ 2^k)).trans_eq (by ring)

end Walsh

public theorem shear_spec (k l : ℕ) : ShearSpec (shear k l) :=
  Classical.epsilon_spec (Walsh.exists_spec k l)

end OAI.Geometry.Langlands.EF.Shrink.Estimate
