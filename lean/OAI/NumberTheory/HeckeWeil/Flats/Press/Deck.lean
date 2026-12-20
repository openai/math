module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Greedy
public import Mathlib.Algebra.BigOperators.Fin

/-! Short mixer deck by repeated greedy and exponential potentials. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

open Finset

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

open Real

namespace Mix

variable {n h k l : ℕ}

/-- Size for short deck. -/
def rounds (n k l : ℕ) : ℕ := (n + l + 1) * 2 ^ k

instance : NeZero (rounds n k l) := ⟨by unfold rounds; positivity⟩

private def rate (k : ℕ) : ℝ := (2 * (k + 1) * 2 ^ k)⁻¹

private lemma step_exp (m : Mix n h k l) (w) :
    exp (rate k * m.total w) ≤ 1 + 2 * rate k * m.total w := by
  have lo := mul_nonneg (show 0 ≤ rate k by unfold rate; positivity) (m.total_nn w)
  have hi : rate k * m.total w ≤ 1 / 2 := by
    rw [rate, inv_mul_le_iff₀ (by positivity)]
    apply (m.total_le w).trans; exact le_of_eq (by ring)
  apply (exp_bound_div_one_sub_of_interval lo (by linarith)).trans
  rw [div_le_iff₀ (by linarith)]
  nlinarith only [mul_nonneg lo (sub_nonneg.mpr hi)]

/-- Bound total weight after `N` rounds weighting `greedy` by exponential of accumulated
penalty times rate. -/
private lemma short (he : n = h + k) (N : ℕ) :
    ∃ d : Fin N → Mix n h k l,
      ∑ w ∈ freqs n l, exp (rate k * ∑ i, (d i).total w)
        ≤ exp ((n + l : ℝ) + N * (2 * rate k * (k + 1))) := by
  induction N with
  | zero =>
    use Fin.elim0
    have card : ((freqs n l).card : ℝ) ≤ 2 ^ (n + l) := by
      exact_mod_cast (card_le_univ (freqs n l)).trans (le_of_eq (by simp [Lane, pow_add]))
    suffices ((freqs n l).card : ℝ) ≤ exp ((n : ℝ) + l) by simpa
    apply card.trans
    rw [← Nat.cast_add, ← mul_one ((n + l : ℕ) : ℝ), exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 1]) _
  | succ N ih =>
    obtain ⟨d, hd⟩ := ih
    let p := fun w => exp (rate k * ∑ i, (d i).total w)
    obtain ⟨m, hm⟩ := greedy p (fun _ => (exp_pos _).le) he
    have hr : 0 ≤ 2 * rate k := by unfold rate; positivity
    use Fin.cons m d
    calc
      _ ≤ ∑ w ∈ freqs n l, (2 * rate k * (p w * m.total w) + p w) := by
        refine sum_le_sum fun w _ => ?_
        simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_add, exp_add]
        exact (mul_le_mul_of_nonneg_right (step_exp m w) (show 0 ≤ p w from (exp_pos _).le)).trans
          (le_of_eq (by ring))
      _ ≤ (∑ w ∈ freqs n l, p w) * (2 * rate k * (k + 1) + 1) := by
        rw [sum_add_distrib, ← mul_sum]
        linear_combination (2 * rate k) * hm
      _ ≤ _ := by
        rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, exp_add (_ + ↑N * _)]
        exact mul_le_mul hd (add_one_le_exp _) (by positivity) (exp_pos _).le

/-- Short deck with low average total penalty for each nonzero frequency (bound individual
weight by total). -/
theorem short_deck (he : n = h + k) :
    ∃ d : Fin (rounds n k l) → Mix n h k l, ∀ w ≠ 0,
      ∑ i, (d i).total w ≤ rounds n k l * (4 * (k + 1 : ℝ)) := by
  obtain ⟨d, hd⟩ := short (l := l) he (rounds n k l)
  refine ⟨d, fun w hw => ?_⟩
  have h := exp_le_exp.mp ((single_le_sum (fun _ _ => (exp_pos _).le) (show w ∈ freqs n l by
    simp [freqs, hw])).trans hd)
  apply le_of_mul_le_mul_left _ (show 0 < rate k by unfold rate; positivity)
  apply h.trans
  unfold rate rounds
  push_cast; field_simp; linarith

end OAI.NumberTheory.HeckeWeil.Flats.Press.Mix
