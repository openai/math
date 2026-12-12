module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.LowSignal
import OAI.NumberTheory.ExtendedRiemannHypothesis.Angular.Width

/-!
# Low angular budget from pointwise overlap

An upper bound on the non-angular coefficients and a packing bound on the
directions in which each low signal can cost anything give a bound for the sum
of budgets. In particular each individual budget is controlled.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Low

open NumberField OAI.NumberTheory.Transcendence.Tensor MeasureTheory

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {E : Type}

private def integrand (a : Low Q E) (P : Plane) : ℝ :=
  (1 + a.h) / a.s * (max (2 * a.v * P 0 - a.cell.support P) 0 / a.v)

private lemma budget_eq (a : Low Q E) : a.budget = ∫ P, integrand a P ∂angular := by
  rw [budget]
  unfold integrand
  rw [integral_const_mul, integral_div]

private lemma integrand_le (a : Low Q E) (P : Plane) {C : ℝ} (hC : 0 ≤ C)
    (ha : (1 + a.h) / a.s ≤ C) :
    integrand a P ≤ C * (2 * (P 0)⁺) := by
  refine mul_le_mul ha ?_ (div_nonneg (le_max_right ..) a.v_pos.le) hC
  rw [div_le_iff₀ a.v_pos, mul_right_comm _ _ a.v]
  exact max_le
    ((sub_le_self _ (a.cell.support_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (le_posPart _) (mul_nonneg zero_le_two a.v_pos.le)))
    (mul_nonneg (mul_nonneg zero_le_two a.v_pos.le) (posPart_nonneg _))

private lemma integrand_zero (a : Low Q E) (P : Plane)
    (h : 2 * a.v * ‖P‖ ≤ a.cell.support P) :
    integrand a P = 0 := by
  have hs : P 0 ≤ ‖P‖ := by simpa using real_inner_le_norm axis P
  have hs' := mul_le_mul_of_nonneg_left hs (mul_nonneg zero_le_two a.v_pos.le)
  rw [integrand, max_eq_right (sub_nonpos.mpr <| hs'.trans h), zero_div, mul_zero]

/-- Angular budget bound if in each direction at most `n` low signals can cost. -/
public lemma sum_budget_le {ι : Type} [Fintype ι] (L : ι → Low Q E)
    {n : ℕ} {C : ℝ}
    (hwall : ∀ P : Plane, ∃ t : Finset ι, t.card ≤ n ∧
      ∀ i ∉ t, 2 * (L i).v * ‖P‖ ≤ (L i).cell.support P)
    (hC : 0 ≤ C)
    (hle : ∀ i, (1 + (L i).h) / (L i).s ≤ C) :
    ∑ i, (L i).budget ≤ n * (C * 2) := by
  have hsum (P : Plane) :
      ∑ i, integrand (L i) P ≤ n * (C * (2 * (P 0)⁺)) := by
    obtain ⟨t, ht, hw⟩ := hwall P
    rw [← Finset.sum_subset (Finset.subset_univ t)
      (fun i _ hi => integrand_zero _ P (hw i hi))]
    refine (Finset.sum_le_card_nsmul _ _ _
      (fun i _ => integrand_le (L i) P hC (hle i))).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht)
      (mul_nonneg hC (mul_nonneg zero_le_two <| posPart_nonneg _))
  have hi (i : ι) : Integrable (integrand (L i)) angular :=
    Continuous.integrable_angular (by unfold integrand; fun_prop)
  simp_rw [budget_eq]
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  refine (integral_mono (integrable_finsetSum _ (fun i _ => hi i))
    (Continuous.integrable_angular (by fun_prop)) hsum).trans ?_
  have h : ∫ P : Plane, (P 0)⁺ ∂angular = 1 := by
    simpa [posPart_def] using integral_posPart_inner_angular axis
  rw [integral_const_mul, integral_const_mul, integral_const_mul, h, mul_one]

public lemma budget_le (a : Low Q E) :
    a.budget ≤ (1 + a.h) / a.s * 2 := by
  have hc : 0 ≤ (1 + a.h) / a.s :=
    div_nonneg (add_nonneg zero_le_one a.h_nonneg) a.s_pos.le
  simpa using sum_budget_le (n := 1) (fun _ : Unit => a)
    (fun _ => ⟨Finset.univ, by simp⟩) hc (fun _ => le_rfl)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Low
