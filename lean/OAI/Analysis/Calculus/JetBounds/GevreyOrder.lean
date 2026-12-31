module

public import OAI.Analysis.Calculus.JetBounds.Basic

/-!
# Changing the Gevrey order of a finite jet bound

A bound through order `k` can be used at a lower Gevrey order while
keeping its radius. Each unit of lost Gevrey order introduces a factor
of at most `k!` in the bound.

For example, suppose `g` has a Gevrey-two bound `B` at radius `1/b`,
where `b ≥ 1`. At unit radius, the analytic jet norm of `g` through
order `k` is at most `b ^ k * k! * B`. If the analytic jet norm of
`f - g` is at most `A` on a set, the norm of `f` there is bounded by
`A + b ^ k * k! * B`. The bound on the remainder can be specific to
the set, even when the Gevrey bound on `g` is global.
-/

@[expose] public noncomputable section

namespace OAI.Analysis.Calculus.JetBounds

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {i k : ℕ} {σ τ r δ A B b : ℝ} {f g : E → F} {x : E} {S : Set E}

/-- Increasing the Gevrey exponent in the denominator divides the weight
by the corresponding power of the factorial. -/
theorem jetWeight_eq_factorial_mul (hδ : 0 ≤ δ) :
    jetWeight τ r i = (i.factorial : ℝ) ^ δ * jetWeight (max 1 τ + δ) r i := by
  have hi : (0 : ℝ) < i.factorial := by positivity
  have h : 1 ≤ max 1 τ + δ := (le_max_left 1 τ).trans (le_add_of_nonneg_right hδ)
  rw [jetWeight, jetWeight, max_eq_right h, Real.rpow_add hi]
  field_simp

/-- Bound the change of weight uniformly over the orders `i ≤ k`. -/
theorem jetWeight_le_factorial_mul (hi : i ≤ k) (hδ : 0 ≤ δ)
    (hσ : σ ≤ max 1 τ + δ) :
    jetWeight τ r i ≤ (k.factorial : ℝ) ^ δ * jetWeight σ r i := by
  rw [jetWeight_eq_factorial_mul (τ := τ) (i := i) hδ]
  exact mul_le_mul
    (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr (Nat.factorial_le hi)) hδ)
    (jetWeight_mono hσ le_rfl) (jetWeight_nonneg ..) (by positivity)

/-- Changing Gevrey order costs at most a power of `k!` in the jet norm. -/
theorem jetNorm_le_factorial_mul (hδ : 0 ≤ δ) (hσ : σ ≤ max 1 τ + δ) :
    jetNorm k τ r f x ≤ (k.factorial : ℝ) ^ δ * jetNorm k σ r f x := by
  rw [jetNorm, jetNorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (jetWeight_le_factorial_mul (Finset.mem_range_succ_iff.mp hi) hδ hσ) (norm_nonneg _)

/-- Keep the radius and allow a loss of `δ` in Gevrey order at a point. -/
theorem JetBoundAt.change_gevrey_order (hf : JetBoundAt k σ r f x A)
    (hδ : 0 ≤ δ) (hσ : σ ≤ max 1 τ + δ) :
    JetBoundAt k τ r f x ((k.factorial : ℝ) ^ δ * A) :=
  ⟨hf.smooth, (jetNorm_le_factorial_mul hδ hσ).trans
    (mul_le_mul_of_nonneg_left hf.le (by positivity))⟩

/-- Change Gevrey order throughout a set while keeping the radius. -/
theorem JetBoundOn.change_gevrey_order (hf : JetBoundOn k σ r f S A)
    (hδ : 0 ≤ δ) (hσ : σ ≤ max 1 τ + δ) :
    JetBoundOn k τ r f S ((k.factorial : ℝ) ^ δ * A) :=
  fun x hx => (hf x hx).change_gevrey_order hδ hσ

/-- Pass from a Gevrey-two bound at radius `1/b` to a bound of any
Gevrey order at unit radius. Taking `τ = 1` gives the analytic weight. -/
theorem JetBoundOn.unit_radius_of_gevrey_two (hg : JetBoundOn k 2 b⁻¹ g S B)
    (hb : 1 ≤ b) :
    JetBoundOn k τ 1 g S (b ^ k * k.factorial * B) := by
  have h : (2 : ℝ) ≤ max 1 τ + 1 := by
    linarith only [le_max_left (1 : ℝ) τ]
  simpa only [Real.rpow_one, mul_inv_cancel₀ (zero_lt_one.trans_le hb).ne', mul_assoc]
    using (hg.change_gevrey_order zero_le_one h).scale hb

/-- Combine an analytic or Gevrey bound on the remainder with a
Gevrey-two bound on the background field, allowing different radii. -/
theorem JetBoundOn.of_sub_of_gevrey_two (h : JetBoundOn k τ 1 (f - g) S A)
    (hg : JetBoundOn k 2 b⁻¹ g S B) (hb : 1 ≤ b) :
    JetBoundOn k τ 1 f S (A + b ^ k * k.factorial * B) := by
  rw [← sub_add_cancel f g]
  exact h.add (hg.unit_radius_of_gevrey_two hb)

/-- Use one coefficient `C` for every order `k ≤ n`. An additive
allowance `A` for the remainder passes through to the conclusion
unchanged. -/
theorem JetBoundOn.of_sub_of_gevrey_two_le_mul_add {n : ℕ} {C : ℝ}
    (h : JetBoundOn k τ 1 (f - g) S (B + A))
    (hg : JetBoundOn n 2 b⁻¹ g S B) (hk : k ≤ n) (hb : 1 ≤ b)
    (hC : 1 + (b * n) ^ n ≤ C) :
    JetBoundOn k τ 1 f S (C * B + A) := by
  have hfactor : b ^ k * (k.factorial : ℝ) ≤ (b * n) ^ n := by
    rw [mul_pow]
    have hb₀ : 0 ≤ b := zero_le_one.trans hb
    refine mul_le_mul (pow_le_pow_right₀ hb hk) ?_ (by positivity) (by positivity)
    exact_mod_cast (Nat.factorial_le hk).trans (Nat.factorial_le_pow n)
  intro x hx
  refine (h.of_sub_of_gevrey_two (hg.order hk) hb x hx).weaken ?_
  calc
    B + A + b ^ k * k.factorial * B = (1 + b ^ k * k.factorial) * B + A := by
      rw [add_mul, one_mul, add_right_comm]
    _ ≤ C * B + A :=
      add_le_add (mul_le_mul_of_nonneg_right
        ((add_le_add le_rfl hfactor).trans hC) (hg x hx).nonneg) le_rfl

end OAI.Analysis.Calculus.JetBounds
