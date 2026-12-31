module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SqEnvelope

/-!
# Square envelopes for dyadic bands

`DyadicEnvelope.near` and its positive real powers are the basic
geometric envelopes on the index set of dyadic pieces (see
`Sob.Products.Analysis`). We need a uniform bound summing them in
`n`. Instead of splitting cases either side of `log₂ x`, compare to
a telescoping difference: for `t=(x/2^n)^δ`, we have
`min(t,1/t) ≲ t/(1+t)^2`, the negative log-scale derivative of
`1/(1+t)`, suggesting to use the latter's discrete difference.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DyadicEnvelope

set_option autoImplicit false

@[expose] public section
noncomputable section

/-- Weight measuring proximity to the nth dyadic scale. -/
def near (n : ℕ) (x : ℝ) : ℝ := min (x / 2^n) (2^n / x)

variable {x δ : ℝ}

theorem near_pos (hx : 0 < x) (n : ℕ) : 0 < near n x := by unfold near; positivity

theorem near_le_one (hx : 0 < x) (n : ℕ) : near n x ≤ 1 := by
  rcases le_total x (2^n) with h | h
  · exact min_le_of_left_le ((div_le_one (by positivity)).mpr h)
  · exact min_le_of_right_le ((div_le_one hx).mpr h)

private theorem step_aux {r t w : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (ht : 0 < t) (hw₁ : w ≤ t) (hw₂ : w ≤ 1) (hw₃ : w*t ≤ 1) :
    (1-r) * w ≤ 4 / (1+r*t) - 4 / (1+t) := by
  rw [div_sub_div _ _ (by positivity) (by positivity)]
  apply (le_div_iff₀ (by positivity)).mpr
  -- w*(1+t)*(1+r*t) ≤ t + (1+r)*t + r*t ≤ 4*t.
  linear_combination (1-r) * (hw₁ + (1+r)*t*hw₂ + r*t*hw₃ + 2*t*hr1.le)

theorem sum_near (hδ : 0 < δ) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 0 < x → ∀ s : Finset ℕ, ∑ n ∈ s, near n x ^ δ ≤ C := by
  let r := ((2:ℝ)⁻¹)^δ
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hδ
  have hr' := sub_pos.mpr hr1
  refine ⟨4 / (1-r), by positivity, ?_⟩
  intro x hx s
  obtain ⟨N, hN⟩ := s.exists_nat_subset_range
  apply (Finset.sum_le_sum_of_subset_of_nonneg hN
    (fun _ _ _ => Real.rpow_nonneg (near_pos hx _).le _)).trans
  apply (le_div_iff₀' hr').mpr
  rw [Finset.mul_sum]
  let t (n : ℕ) := (x / 2^n)^δ
  let f (n : ℕ) := 4 / (1 + t n)
  have ht (n : ℕ) : 0 < t n := by unfold t; positivity
  have step (n : ℕ) : (1-r) * near n x ^ δ ≤ f (n+1) - f n := by
    have hrec : t (n+1) = r * t n := by
      unfold t r
      rw [← Real.mul_rpow (by positivity) (by positivity), pow_succ, ← div_div, inv_mul_eq_div]
    unfold f
    rw [hrec]
    have hw := (near_pos hx n).le
    refine step_aux hr hr1 (ht n)
      (Real.rpow_le_rpow hw (min_le_left ..) hδ.le)
      (Real.rpow_le_one hw (near_le_one hx n) hδ.le) ?_
    unfold t
    rw [← Real.mul_rpow hw (by positivity)]
    apply Real.rpow_le_one (by positivity) _ hδ.le
    rw [mul_div_assoc', div_le_iff₀ (by positivity), one_mul, ← le_div_iff₀ hx]
    exact min_le_right ..
  apply (Finset.sum_le_sum fun n _ => step n).trans
  rw [Finset.sum_range_sub]
  have hf0 : 0 ≤ f 0 := div_nonneg (by norm_num) (add_nonneg zero_le_one (ht 0).le)
  exact (sub_le_self _ hf0).trans
    (div_le_self (by norm_num) (le_add_of_nonneg_right (ht N).le))

theorem envelope_near (hδ : 0 < δ) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 0 < x → SqEnvelope (fun n => near n x ^ δ) C := by
  obtain ⟨C, hC, h⟩ := sum_near (add_pos hδ hδ)
  refine ⟨√C, Real.sqrt_pos_of_pos hC, ?_⟩
  intro x hx
  refine ⟨Real.sqrt_nonneg _, fun _ => Real.rpow_nonneg (near_pos hx _).le _, fun s => ?_⟩
  simp_rw [Real.sq_sqrt hC.le, pow_two, ← Real.rpow_add (near_pos hx _)]
  exact h x hx s

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DyadicEnvelope
