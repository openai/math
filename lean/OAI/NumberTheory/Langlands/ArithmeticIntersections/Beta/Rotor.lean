module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Spark.Sparks

/-!
# Rotor sum

Count target separations recursively by the first base-p digit.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta

open ArithmeticGeometry.Langlands
open BLine Real Filter
open scoped BigOperators

variable {p : ℕ} [Fact p.Prime] {a : Params p}


namespace Spark

variable (e : Spark p)

def gap {n : ℕ} (i j : Fin (p^n)) : ℝ := dist (e.val ^ i.val) (e.val ^ j.val)

def pack {n : ℕ} : Fin (p^n) × Fin p ≃ Fin (p^(n+1)) :=
  finProdFinEquiv.trans (finCongr (pow_succ ..).symm)

lemma step {n : ℕ} (i j : Fin (p^n)) (a b : Fin p) :
    e.gap (pack (i,a)) (pack (j,b)) =
      if a = b then (e.gap i j)^p else pRad p (p/((p:ℝ)-1)) := by
  change dist (e.val ^ (a.val+p*i.val)) (e.val ^ (b.val+p*j.val)) = _
  split
  · subst b
    rw [pow_add, pow_add, pow_mul', pow_mul', e.pow_isometry, gap,
      dist_eq_norm, dist_eq_norm, ← sub_pow_char, norm_pow]
  · apply first_digit
    simpa [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] using
      (show a.val ≠ b.val from Fin.val_injective.ne ‹_›)

set_option backward.isDefEq.respectTransparency.types false in
lemma apart {n : ℕ} {i j : Fin (p^n)} (ne : i ≠ j) :
    pRad p ((p:ℝ)^n) ≤ e.gap i j := by
  induction n with
  | zero => exact (ne (by ext; simp)).elim
  | succ n ih =>
    obtain ⟨⟨u,a⟩,rfl⟩ := pack.surjective i
    obtain ⟨⟨v,b⟩,rfl⟩ := pack.surjective j
    rw [step]
    split
    · subst b
      refine le_trans ?_ (pow_le_pow_left₀ (pRad_nonneg ..) (ih (by rintro rfl; contradiction)) _)
      rw [pRad, pRad, ← Real.rpow_mul_natCast (p_pos p).le, pow_succ, neg_mul]
    · refine (pRad_strictAnti p).antitone (le_trans ?_ (le_self_pow₀ (p_one p).le (by omega)))
      have hp : (2:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
      exact div_le_self (p_pos p).le (by linarith)

lemma digit {n : ℕ} (i j : Fin (p^n)) (a : Fin p) :
    (𝔼 b, -log (e.gap (pack (i,a)) (pack (j,b)))) =
      log p + (-log (e.gap i j)) := by
  let c := log p * (p/((p:ℝ)-1))
  have formula (b) : -log (e.gap (pack (i,a)) (pack (j,b))) =
      c + if a = b then -(p * log (e.gap i j)) - c else 0 := by
    rw [step]; split
    · rw [log_pow]; ring
    · rw [add_zero]; exact minus_log_pRad ..
  simp_rw [formula]
  rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty]
  rw [Finset.expect_eq_sum_div_card]
  simp
  have hp := p_pos p
  have hm := sub_pos.mpr (p_one p)
  dsimp [c]
  field_simp
  ring

set_option backward.isDefEq.respectTransparency.types false in
/-- Average over all targets, assigning self-gap log loss 0. -/
lemma mean {n : ℕ} (i : Fin (p^n)) :
    (𝔼 j, -log (e.gap i j)) = n * log p := by
  induction n with
  | zero =>
    have aux (j) : -log (e.gap i j) = 0 := by
      obtain rfl : i = j := by ext; simp
      simp [gap]
    simp only [aux, Finset.expect_const Finset.univ_nonempty, Nat.cast_zero, zero_mul]
  | succ n ih =>
    obtain ⟨⟨u,a⟩,rfl⟩ := pack.surjective i
    rw [← Fintype.expect_equiv pack (fun j ↦ -log (e.gap (pack (u,a)) (pack j))) _
      (fun _ ↦ rfl), ← Finset.univ_product_univ, Finset.expect_product]
    simp only [digit, Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty, ih]
    push_cast
    ring

end Spark

namespace Recipe

variable (a) (e : Spark p) (k : ℤ)

lemma target_norm (i) : ‖target a e k i‖ = rad p k := by
  rw [target, norm_mul, norm_F, norm_pow, e.norm, one_pow, Real.one_rpow,
    mul_one, Stone.norm_fleck]

lemma target_dist (i j) :
    dist (target a e k i) (target a e k j) =
      rad p k * ((e.gap i j) ^ ((p:ℝ)^k)) := by
  rw [target, target, dist_eq_norm, ← mul_sub, norm_mul, Stone.norm_fleck, ← dist_eq_norm,
    dist_F]
  rfl

lemma cut_loss : -log (cut a k) = 3 * (p:ℝ)^(L a) * w p k := by
  rw [cut, log_pow, ← minus_log_rad, mul_neg]
  push_cast; ring

lemma target_loss {i j} (ne : i ≠ j) :
    0 < dist (target a e k i) (target a e k j) ∧
    -log (dist (target a e k i) (target a e k j)) =
      w p k + (p:ℝ)^k * -log (e.gap i j) := by
  have g := (pRad_pos ..).trans_le (e.apart ne)
  rw [target_dist]
  refine ⟨mul_pos (rad_pos ..) (rpow_pos_of_pos g _), ?_⟩
  rw [log_mul (rad_pos ..).ne' (rpow_pos_of_pos g _).ne', log_rpow g, ← minus_log_rad]
  ring

lemma target_sep {i j} (ne : i ≠ j) :
    cut a k < dist (target a e k i) (target a e k j) := by
  obtain ⟨pos,loss⟩ := target_loss a e k ne
  apply (Real.log_lt_log_iff (cut_pos ..) pos).mp
  rw [← neg_lt_neg_iff, cut_loss, loss]
  have u := neg_le_neg (Real.log_le_log (pRad_pos ..) (e.apart ne))
  rw [minus_log_pRad] at u
  calc
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left u (zpow_pos (p_pos p) k).le) _
    _ = (1 + (p:ℝ)^(L a)) * w p k := by rw [w]; ring
    _ < _ := mul_lt_mul_of_pos_right
      (by have : 1 ≤ (p:ℝ)^L a := one_le_pow₀ (p_one p).le; linarith) (w_pos ..)

end Recipe
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
