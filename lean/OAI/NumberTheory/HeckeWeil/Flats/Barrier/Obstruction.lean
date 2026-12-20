module
public import OAI.NumberTheory.HeckeWeil.Flats.Barrier.Adeled

/-!
# Two-place obstruction
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Barrier

open OAI.NumberTheory.Transcendence Arith OAI.NumberTheory.HeckeWeil.T
open scoped Classical

variable {k : ℕ} {H : ExactPrice (Point k) ℚ}
variable {φ : ∀ v : Place ℚ, T.Coeff v} {t : ℝ} {ht : 0 < t}
local notation "C" v:max => T.Coeff.tariff (φ v) ht
variable {A : Type} [Finite A] {n : ℕ}
variable (hn : Nat.card A = 2 ^ n)
local notation "X" => Tip k → A

local notation "L" => deck k A
local notation "W" => returnRail (k := k) (A := A)

include hn

/--
A cheap trip, even modulo small and divisible errors, is impossible.
Use thermal prices with parameter tuned to the available error bound.
-/
theorem obstruction (D : Thermal H φ ht) {z m : ℕ} {a : ℝ}
    (f : (X) → ℚ)
    (hnear : ∀ x, Near z (W x) (f x))
    (hf : ∀ x, |f x| ≤ 2 ^ m)
    (ha : Paid (railView k A) f a)
    (small : t ≤ 1)
    (save : a + t * (m + k * n) ≤ 2 * k * n - 3 * (4 * k + 2))
    (acc : 3 * (4 * k + 2) ≤ t * (z - k * n)) :
    False := by
  choose d h using hnear
  let g (x : X) := (2 : ℚ) ^ z * d x
  let u := W - g
  have low (x) : |(u - f) x| ≤ 2 ^ (-(z : ℤ)) := by
    simpa only [Pi.sub_apply, u, g, sub_right_comm (W x)] using h x
  have hi (x) : ∃ n : ℤ, u x = n := by
    have : ∃ n : ℤ, W x = n := by
      unfold returnRail
      split
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simp⟩
    obtain ⟨n, e⟩ := this
    exact ⟨n - 2 ^ z * d x, by simp [u, g, e]⟩
  let b : ℝ := 2 * k * n - 3 * (4 * k + 2)
  -- At archimedean places, the integral tensor is cheap.
  -- Hence also cheap at the exact price by arithmetic.
  have hx : H.val L u ≤ bit (b + (4 * k + 2)) := by
    apply integral_inf D hi
    intro v hv P hp
    have hc : (C v).c ≤ 1 := by
      have : (C v).c = t / 2 := ite_eq_left hv
      linarith
    have card : Nat.card (X) = 2 ^ (2 * (k * n)) := by rw [grid_card hn, mul_assoc]
    have eq : (φ v).emb ∘ u = (φ v).emb ∘ f + (φ v).emb ∘ (u - f) := by ext; simp
    rw [eq]
    apply join P hc
    · rw [← view] at ha
      refine (cost hp).trans ((add_le_add (bound ha)
        (mass_inf hv card (z := (m : ℤ)) (by simpa))).trans ?_)
      rw [← bit_add, bit_le_bit, Int.cast_natCast, Nat.cast_mul]
      exact save
    · refine (upper hn P _).trans ((add_le_add (mass_inf hv card low) le_rfl).trans ?_)
      rw [← bit_add, bit_le_bit, Int.cast_neg, Int.cast_natCast, Nat.cast_mul]
      unfold b
      linarith
  -- Contradicts full wire price at 2.
  let w : PPlace ℚ 2 := Classical.ofNonempty
  let v := w.place
  have hv : ¬v.IsInf := w.not_isInf
  have hv' : v.abv 2 = 2⁻¹ := by simpa [v] using w.abv_p
  obtain ⟨P, hp⟩ := exists_good D v
  have hc := (C v).c_nonarch hv
  have high (x) : v.abv (g x) ≤ 2 ^ (-(z : ℤ)) := by
    rw [show g x = (2 : ℚ) ^ z * d x by rfl, map_mul, map_pow, hv', zpow_neg,
      zpow_natCast, ← inv_pow]
    exact mul_le_of_le_one_right (by positivity)
      (IsNonarchimedean.apply_intCast_le_one (by simp) (map_one v.abv)
      (map_neg_eq_map v.abv) (v.isNonarchimedean hv))
  have cheap : bit (2 * k * n) ≤ bit ((b + (4 * k + 2)) + (4 * k + 2)) := by
    have eq : (φ v).emb ∘ W = (φ v).emb ∘ u + (φ v).emb ∘ g := by ext; simp [u]
    rw [← rail hn P hc (φ v).emb, eq]
    apply join P (by simp [hc])
    · exact (integral_fin hv hp hi).trans hx
    · refine (upper hn P _).trans ((add_le_add (mass_fin hv high) le_rfl).trans ?_)
      rw [← bit_add, bit_le_bit, Int.cast_neg, Int.cast_natCast]
      unfold b
      linarith [show (0 : ℝ) ≤ t * (k * n) by positivity]
  linarith [bit_le_bit.mp cheap]

end OAI.NumberTheory.HeckeWeil.Flats.Barrier
