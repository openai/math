module

public import OAI.NumberTheory.Langlands.FinLaw.EntropyDefs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import OAI.NumberTheory.Langlands.FinLaw.MutualInfo
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.LinearCombination

/-!
# Entropy and first absolute moment

A geometric law comparison, as in Paper 4 `comp:real`. In the signed
case we apply it twice (positive part, negative part). This suffices
for rough power and logarithmic bounds.
-/

public section

namespace OAI.NumberTheory.Langlands.FinLaw
open Real

variable {α : Type*} (p : FinLaw α)

lemma shannon_le_cost (q : α → ℝ) (hq : ∀ a ∈ p.support, 0 < q a)
    (sum : ∑ a ∈ p.support, q a ≤ 1) :
    p.shannon ≤ p.expect fun a => - log (q a) := by
  rw [← sub_nonpos, shannon, ← expect_sub]
  have h : ∑ a ∈ p.support, (q a - p a) ≤ 0 := by
    rwa [Finset.sum_sub_distrib, p.sum_one, sub_nonpos]
  refine (Finset.sum_le_sum ?_).trans h
  intro a ha
  unfold info
  have ha' := p.pos ha
  have hq' := hq a ha
  have h := log_le_sub_one_of_pos (div_pos hq' ha')
  rw [log_div hq'.ne' ha'.ne', le_sub_iff_add_le, le_div_iff₀ ha'] at h
  linear_combination h


variable {h : ℝ}

lemma entropy_nat_le_geom (X : α → ℕ)
    (he : p.expect (fun a => (X a : ℝ)) ≤ h) :
    p.entropy X ≤ log (1 + h) + h * log (1 + h⁻¹) := by
  have hn : 0 ≤ h := (p.expect_nonneg (fun _ _ => Nat.cast_nonneg _)).trans he
  rcases lt_or_ge 0 h with hh | hh
  case inr =>
    have hz : h = 0 := le_antisymm hh hn
    subst h
    have k : ∀ a ∈ p.support, X a = 0 := by
      intro a ha
      by_contra h
      apply (not_lt_of_ge he)
      exact (p.expect_pos_iff (fun _ _ => Nat.cast_nonneg _)).mpr ⟨a, ha, by positivity⟩
    simp [(p.entropy_eq_zero_iff X).mpr ⟨0, k⟩]

  let r := (1 + h⁻¹)⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ (lt_add_of_pos_right _ (inv_pos.mpr hh))
  let q (n : ℕ) := r ^ n * (1 + h)⁻¹
  have hq (n) : 0 < q n := by unfold q; positivity
  have hsum : HasSum q 1 := by
    have hs := (hasSum_geometric_of_lt_one hr.le hr1).mul_right (1 + h)⁻¹
    rwa [show 1 - r = (1 + h)⁻¹ by unfold r; field_simp; ring,
      inv_inv, mul_inv_cancel₀ (by positivity)] at hs
  have hs : ∑ a ∈ (p.map X).support, q a ≤ 1 :=
    (hsum.summable.sum_le_tsum _ (fun _ _ => (hq _).le)).trans hsum.tsum_eq.le


  refine ((p.map X).shannon_le_cost q (fun _ _ => hq _) hs).trans ?_
  have hc (n) : - log (q n) = log (1 + h) + n * log (1 + h⁻¹) := by
    unfold q r
    rw [log_mul (by positivity) (by positivity), log_pow, log_inv, log_inv]
    ring
  simp_rw [expect_map, hc]
  rw [expect_add, expect_const, expect_mul_const]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right he
    (log_nonneg (le_add_of_nonneg_right (by positivity))))


lemma entropy_le_geom (X : α → ℤ)
    (he : p.expect (fun a => |(X a : ℝ)|) ≤ h) :
    p.entropy X ≤ 2 * (log (1 + h) + h * log (1 + h⁻¹)) := by
  let Y := fun a => (X a).toNat
  let Z := fun a => (-X a).toNat
  have hy a : (Y a : ℝ) ≤ |(X a : ℝ)| := by
    norm_cast; unfold Y; rw [abs_eq_max_neg]; omega
  have hz a : (Z a : ℝ) ≤ |(X a : ℝ)| := by
    norm_cast; unfold Z; rw [abs_eq_max_neg]; omega
  have hf : p.Refines (fun a => (Y a, Z a)) X := by
    intro a _ b _ h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    unfold Y at h₁; unfold Z at h₂
    omega
  rw [two_mul]
  exact (hf.entropy_le.trans (p.entropy_pair_le Y Z)).trans
    (add_le_add (p.entropy_nat_le_geom Y ((p.expect_mono (fun _ _ => hy _)).trans he))
      (p.entropy_nat_le_geom Z ((p.expect_mono (fun _ _ => hz _)).trans he)))

lemma log_one_add_le_rpow {r : ℝ} (hh : 0 ≤ h) (hr : 0 < r) (hr' : r ≤ 1) :
    log (1 + h) ≤ h ^ r / r := by
  rw [le_div_iff₀' hr, ← log_rpow (by positivity)]
  refine (log_le_sub_one_of_pos (by positivity)).trans (sub_le_iff_le_add'.mpr ?_)
  simpa using Real.rpow_add_le_add_rpow zero_le_one hh hr.le hr'


lemma entropy_int_le_pow (X : α → ℤ)
    (he : p.expect (fun a => |(X a : ℝ)|) ≤ h) :
    p.entropy X ≤ 9 * h ^ (2 / 3 : ℝ) := by
  have hn : 0 ≤ h := (p.expect_nonneg (fun _ _ => abs_nonneg _)).trans he
  refine (p.entropy_le_geom X he).trans ?_
  rcases hn.eq_or_lt with e | hh
  · rw [← e]; norm_num
  have a := log_one_add_le_rpow (r:=2 / 3) hn (by norm_num) (by norm_num)
  have b := mul_le_mul_of_nonneg_left
    (log_one_add_le_rpow (r:=1 / 3) (inv_nonneg.mpr hn) (by norm_num) (by norm_num)) hn
  rw [Real.inv_rpow hn, ← mul_div_assoc, ← Real.rpow_neg hn, mul_comm h (_ ^ _),
    ← Real.rpow_add_one hh.ne'] at b
  norm_num at b
  linear_combination 2 * a + 2 * b

lemma entropy_int_le_log (X : α → ℤ)
    (he : p.expect (fun a => |(X a : ℝ)|) ≤ h) :
    p.entropy X ≤ 2 * (log (1 + h) + 1) := by
  have hn : 0 ≤ h := (p.expect_nonneg (fun _ _ => abs_nonneg _)).trans he
  refine (p.entropy_le_geom X he).trans ?_
  gcongr
  have a : log (1 + h⁻¹) ≤ h⁻¹ := by
    simpa using log_le_sub_one_of_pos (by positivity : 0 < 1 + h⁻¹)
  refine (mul_le_mul_of_nonneg_left a hn).trans ?_
  rcases hn.eq_or_lt with e | hh
  · rw [← e]; norm_num
  · exact (mul_inv_cancel₀ hh.ne').le

end OAI.NumberTheory.Langlands.FinLaw
