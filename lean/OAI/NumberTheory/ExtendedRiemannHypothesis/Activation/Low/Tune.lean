module

public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Choosing the low sensor resolution

Two errors must be kept small: one from the finite resolution of the tents,
and one (entropy) per installed sensor. The latter decays exponentially in
the parameter used to pay archimedean expenses.

For convenience we take archimedean parameter `3 * b`, and tune the resolution
using `η = exp (-b)`. There will be only `O(1 / η²)` sensors per low signal,
up to polynomial factors in `b`. This variant of the choice in the paper
uses our *polynomial* bounds on the parameters of the low signals.

Here we record sufficient inequalities as `Tuned`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors

open Filter Real
open scoped Topology

/-- Sensor resolution parameter. -/
structure Resolution where
  η : ℝ
  pos : 0 < η
  small : η ≤ 1 / 16

/-- Sufficient inequalities on `η` at scale `b`, given the common log-length
`L` of the bands and the polynomial bound `B`. The rate of mesh refinement has
to overcome even the number of signals in the cost analysis; but its spacing
should not be so small that the entropy costs per installed sensor would add
up to too much. -/
structure Resolution.Tuned (r : Resolution) (L B b : ℝ) : Prop where
  large : 2 ≤ b
  bound_pos : 0 < B
  cost_error : (L + B * (8 * r.η)) * (4 * r.η * B) + (B * (8 * r.η)) * B ≤ 1 / B
  entropy : 4 * (L / r.η ^ 2 + B) * (exp (-(3 * b)) * (2 * B)) ≤ 1 / B
  length : (L + B * (8 * r.η)) * 12 ≤ b

lemma Resolution.eventually_tuned (L : ℝ) (d : ℕ) :
    ∀ᶠ b : ℝ in atTop, ∃ r : Resolution, r.Tuned L (b ^ d) b := by
  have base (k : ℕ) : Tendsto (fun b => exp (-b) * (b ^ d) ^ k) atTop (𝓝 0) := by
    simpa only [pow_mul, mul_comm] using tendsto_pow_mul_exp_neg_atTop_nhds_zero (d * k)
  have lengths : Tendsto (fun b => L + 8 * (exp (-b) * (b ^ d) ^ 1)) atTop (𝓝 L) := by
    simpa only [mul_zero, add_zero] using ((base 1).const_mul 8).const_add L
  -- After multiplying both errors by the count bound B = b^d and
  -- substituting η, the terms are polynomials times decaying exponentials.
  have cost := (lengths.mul ((base 2).const_mul 4)).add ((base 3).const_mul 8)
  have fee := ((base 2).const_mul (8 * L)).add
    (((tendsto_exp_neg_atTop_nhds_zero.pow 2).mul (base 3)).const_mul 8)
  simp only [mul_zero, add_zero] at cost fee
  filter_upwards [eventually_ge_atTop 2, tendsto_exp_neg_atTop_nhds_zero.eventually_le_const
    (show (0 : ℝ) < 1 / 16 by norm_num), cost.eventually_le_const zero_lt_one,
    fee.eventually_le_const zero_lt_one, (lengths.mul_const 12).eventually_le_const
      (lt_add_one (L * 12)), eventually_ge_atTop (L * 12 + 1)]
    with b hb hsmall hcost hfee hlen hb'
  have hB : 0 < b ^ d := pow_pos (by linarith only [hb]) _
  refine ⟨⟨exp (-b), exp_pos _, hsmall⟩, hb, hB, ?_, ?_, ?_⟩
  · apply (le_div_iff₀ hB).mpr
    refine le_of_eq_of_le ?_ hcost
    dsimp
    ring
  · apply (le_div_iff₀ hB).mpr
    refine le_of_eq_of_le ?_ hfee
    dsimp
    rw [show -(3 * b) = ((3 : ℕ) : ℝ) * (-b) by norm_num, exp_nat_mul]
    field_simp
    ring
  · refine le_of_eq_of_le ?_ (hlen.trans hb')
    dsimp; ring

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors
