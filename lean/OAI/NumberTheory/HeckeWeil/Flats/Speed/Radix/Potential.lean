module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix.Coin
import OAI.Algebra.Order.MultiplicationBounds

/-!
# Permutation discrepancy

For each desired cut we price its discrepancy exponentially, and choose a minimizer
of the total potential. Bounding changes when swapping two positions certifies
simultaneous upper bounds on discrepancies.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix

open scoped Classical

variable {I K : Type}

open Real

/-- Discrepancy between the intersection of two sets and the independent prediction.
We want simultaneous upper bounds for some number of cuts `(x,z)` and one mixer `σ`. -/
def gap (x z : I → Prop) (σ : Equiv.Perm I) : ℝ :=
  pop (fun i => x (σ i) ∧ z i) - (pop x : ℝ) * pop z / Nat.card I

private def ind (b : Prop) : ℝ := if b then 1 else 0

private lemma pop_ind [Fintype I] (x : I → Prop) :
    (pop x : ℝ) = ∑ i, ind (x i) := by
  rw [pop_eq]; simp [ind]

private lemma gap_sum [Fintype I] (x z : I → Prop) (σ : Equiv.Perm I) :
    gap x z σ = (∑ i, ind (x (σ i)) * ind (z i)) -
      (pop x : ℝ) * pop z / Nat.card I := by
  rw [gap, pop_ind]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : z i <;> simp [h, ind]

section Swap
variable (x z : I → Prop) (σ : Equiv.Perm I)

private lemma inc [Finite I] (i j : I) :
    gap x z ((Equiv.swap i j).trans σ) - gap x z σ =
      (ind (x (σ j)) - ind (x (σ i))) * (ind (z i) - ind (z j)) := by
  let := Fintype.ofFinite I
  rw [gap_sum, gap_sum, sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
  calc
    _ = ∑ k, ((if i = k then (ind (x (σ j)) - ind (x (σ i))) * ind (z i) else 0) -
               if j = k then (ind (x (σ j)) - ind (x (σ i))) * ind (z j) else 0) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Equiv.trans_apply]
      split_ifs with hi hj hj
      · subst i; subst j; simp
      · subst i; rw [Equiv.swap_apply_left]; ring
      · subst j; rw [Equiv.swap_apply_right]; ring
      · rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hi) (Ne.symm hj)]; simp
    _ = _ := by rw [Finset.sum_sub_distrib]; simp; ring

variable [Fintype I]

/-- Mean-reverting discrepancy under a random swap (ordered pair including diagonal). -/
private lemma drift [Nonempty I] :
    ∑ i, ∑ j, (gap x z ((Equiv.swap i j).trans σ) - gap x z σ) =
      -(2 * (Nat.card I : ℝ)) * gap x z σ := by
  simp_rw [inc, sub_mul, mul_sub, Finset.sum_sub_distrib]
  rw [gap_sum, pop_ind, pop_ind, ← Equiv.sum_comp σ (fun i => ind (x i))]
  simp only [Finset.sum_const]
  simp only [nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, Finset.card_univ,
    Nat.card_eq_fintype_card]
  have : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  field_simp
  ring

private lemma delta {t D D' : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hi : |D' - D| ≤ 1) :
    exp (t * D') - exp (t * D) ≤ exp (t * D) * (t * (D' - D) + t ^ 2) := by
  have h1 := (abs_le.mp (abs_exp_sub_one_sub_id_le (x := t * (D' - D)) (by money))).2
  conv_lhs =>
    rw [show t * D' = t * D + t * (D' - D) by ring, exp_add, ← mul_sub_one]
  gcongr
  money

/-- Exponential price for one cut drifts back when high enough. -/
private lemma delta_sum [Nonempty I] {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    ∑ i, ∑ j, (exp (t * gap x z ((Equiv.swap i j).trans σ)) - exp (t * gap x z σ)) ≤
      2 * (Nat.card I : ℝ) * (exp (t ^ 2 * Nat.card I / 2) - exp (t * gap x z σ)) := by
  have h i j : |gap x z ((Equiv.swap i j).trans σ) - gap x z σ| ≤ 1 := by
    rw [inc, abs_mul]
    have aux (p q : Prop) : |ind p - ind q| ≤ 1 := by unfold ind; split_ifs <;> norm_num
    exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (aux _ _) (abs_nonneg _) (aux _ _)
  refine le_trans (Finset.sum_le_sum (fun i _ =>
    Finset.sum_le_sum (fun j _ => delta ht ht' (h i j)))) ?_
  simp only [← Finset.mul_sum, Finset.sum_add_distrib]
  rw [drift]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card]
  have tan := add_one_le_exp (t ^ 2 * Nat.card I / 2 - t * gap x z σ)
  rw [exp_sub, le_div_iff₀ (exp_pos _)] at tan
  linear_combination 2 * (Nat.card I : ℝ) * tan

end Swap

/-- Mixer principle for any finite family of cuts. -/
lemma potential [Finite I] [Nonempty I] [Finite K] (x z : K → I → Prop)
    {t v : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hv : Nat.card K ≤ exp v) :
    ∃ σ : Equiv.Perm I, ∀ k, t * gap (x k) (z k) σ ≤ v + t ^ 2 * Nat.card I / 2 := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite K
  let pot σ := ∑ k, exp (t * gap (x k) (z k) σ)
  let := Fintype.ofFinite (Equiv.Perm I)
  obtain ⟨σ, _, min⟩ := Finset.univ.exists_min_image pot Finset.univ_nonempty
  have h : 0 ≤ ∑ i, ∑ j, (pot ((Equiv.swap i j).trans σ) - pot σ) :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
      sub_nonneg.mpr (min _ (Finset.mem_univ _))))
  unfold pot at h
  simp only [← Finset.sum_sub_distrib] at h
  conv at h =>
    rhs
    enter [2, i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm] at h
  -- Nonnegative total drift implies potential bound.
  have g := h.trans (Finset.sum_le_sum (fun k _ => delta_sum (x k) (z k) σ ht ht'))
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Nat.card_eq_fintype_card] at g
  have pos : 0 < (Nat.card I : ℝ) := by exact_mod_cast Nat.card_pos
  have total := sub_nonneg.mp (nonneg_of_mul_nonneg_right g (by positivity))
  refine ⟨σ, fun k => ?_⟩
  rw [← exp_le_exp, exp_add]
  refine le_trans ?_ (total.trans (by gcongr))
  exact Finset.single_le_sum (fun i _ => (exp_pos (t * gap (x i) (z i) σ)).le) (Finset.mem_univ k)

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix
