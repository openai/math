module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.ShuffleBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Bounds for sizes and log-sizes
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Filter Topology

variable {r : GrowthRate} {h g : ℕ+ → ℝ}

lemma tendsto_pnat : Tendsto (fun K : ℕ+ => (K.val : ℝ)) atTop atTop := by
  refine tendsto_natCast_atTop_atTop.comp ?_
  exact tendsto_atTop.2 fun b => (eventually_ge_atTop (b.succPNat)).mono fun _ h =>
    (Nat.le_succ b).trans h

namespace LogBD

lemma fast (hx : LogBD r h) : LogBD .fast h :=
  ⟨hx.nonneg, hx.linear, by intro e; cases e⟩

lemma of_slow (hx : LogBD .slow h) : LogBD r h :=
  ⟨hx.nonneg, hx.linear, fun _ => hx.tendsto rfl⟩

lemma add (hx : LogBD r h) (hy : LogBD r g) : LogBD r (fun K => h K + g K) where
  nonneg _ := add_nonneg (hx.nonneg _) (hy.nonneg _)
  linear := by
    obtain ⟨C, hC⟩ := hx.linear
    obtain ⟨D, hD⟩ := hy.linear
    exact ⟨C + D, fun K => (add_le_add (hC K) (hD K)).trans_eq (add_mul ..).symm⟩
  tendsto e := by
    simpa only [add_div, add_zero] using (hx.tendsto e).add (hy.tendsto e)

lemma scale (hx : LogBD r h) {c : ℝ} (hc : 0 ≤ c) : LogBD r (fun K => c * h K) where
  nonneg _ := mul_nonneg hc (hx.nonneg _)
  linear := by
    obtain ⟨C, hC⟩ := hx.linear
    exact ⟨c * C, fun K => ((mul_le_mul_of_nonneg_left (hC K) hc).trans_eq (mul_assoc ..).symm)⟩
  tendsto e := by simpa only [mul_zero, mul_div_assoc] using (hx.tendsto e).const_mul c

lemma const {c : ℝ} (hc : 0 ≤ c) : LogBD r (fun _ => c) where
  nonneg _ := hc
  linear := ⟨c, fun K => le_mul_of_one_le_right hc (by exact_mod_cast K.pos)⟩
  tendsto _ := tendsto_const_nhds.div_atTop tendsto_pnat

lemma zero : LogBD r (fun _ => 0) := const le_rfl

lemma log_succ : LogBD r (fun K => Real.log (K.val + 1)) where
  nonneg _ := Real.log_nonneg (le_add_of_nonneg_left (by positivity))
  linear := ⟨1, fun K => by
    simpa using Real.log_le_sub_one_of_pos (x := K.val + 1) (by positivity)⟩
  tendsto _ := by
    have h : Tendsto (fun K : ℕ+ => (K.val : ℝ) + 1) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_pnat
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp h

end LogBD

namespace SizeBD

variable {i j : ℕ+ → Type}

lemma mono (hj : SizeBD j) (hle : ∀ K, Nat.card (i K) ≤ Nat.card (j K)) : SizeBD i :=
  hj.imp fun _ h K => (hle K).trans (h K)

lemma equiv (hi : SizeBD i) (e : ∀ K, i K ≃ j K) : SizeBD j :=
  hi.mono fun K => (Nat.card_congr (e K)).ge

lemma prod (hi : SizeBD i) (hj : SizeBD j) : SizeBD (fun K => i K × j K) := by
  obtain ⟨n, hn⟩ := hi
  obtain ⟨m, hm⟩ := hj
  refine ⟨n + m, fun K => ?_⟩
  rw [Nat.card_prod, pow_add]
  exact Nat.mul_le_mul (hn K) (hm K)

lemma sum [∀ K, Finite (i K)] [∀ K, Finite (j K)] (hi : SizeBD i) (hj : SizeBD j) :
    SizeBD (fun K => i K ⊕ j K) := by
  obtain ⟨n, hn⟩ := hi
  obtain ⟨m, hm⟩ := hj
  refine ⟨max n m + 1, fun K => ?_⟩
  rw [Nat.card_sum, pow_succ]
  calc
    _ ≤ (K.val + 1) ^ max n m + (K.val + 1) ^ max n m :=
        Nat.add_le_add ((hn K).trans (Nat.pow_le_pow_right (by omega) (le_max_left ..)))
          ((hm K).trans (Nat.pow_le_pow_right (by omega) (le_max_right ..)))
    _ ≤ _ := by
      rw [← mul_two]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_right K.pos 1)

lemma const (α : Type) : SizeBD (fun _ => α) :=
  ⟨Nat.card α, fun K => Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_left (Nat.add_le_add_right K.pos 1) _)⟩

lemma fin : SizeBD (fun K => Fin K.val) :=
  ⟨1, fun K => by rw [Nat.card_fin, pow_one]; exact Nat.le_succ _⟩

lemma logBound [∀ K, Fintype (i K)] (hi : SizeBD i) :
    ∃ h, LogBD .slow h ∧ ∀ K, Fintype.card (i K) ≤ Real.exp (h K) := by
  obtain ⟨n, hn⟩ := hi
  refine ⟨_, LogBD.log_succ.scale (Nat.cast_nonneg n), fun K => ?_⟩
  rw [Real.exp_nat_mul, Real.exp_log (by positivity), ← Nat.card_eq_fintype_card]
  exact_mod_cast hn K

end SizeBD
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
