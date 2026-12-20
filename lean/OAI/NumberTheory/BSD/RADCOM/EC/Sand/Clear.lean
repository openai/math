module
public import OAI.NumberTheory.BSD.RADCOM.EC.Sand.Frame

/-!
# Clear denominators
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sand
open Real

@[expose] def Funds (E : Curve) (cost budget : ℝ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∀ x : KB, (∀ {r} (v : Abs r), v.abs x ≤ allowance E r cost) →
    IsIntegral ℤ ((k : KB) * x) ∧ ∀ σ : KB →+* ℂ, ‖σ ((k : KB) * x)‖ ≤ exp budget

lemma funds (E : Curve) :
    ∃ c : ℝ, 0 < c ∧ ∀ (b : ℝ) (_ : 1 ≤ b) (cost : ℝ), cost ≤ b → Funds E cost (c*b) := by
  obtain ⟨n,hn,h⟩ := E.clip_le_kCost (exp 1)
  refine ⟨2*n + 1, by positivity, fun b hb cost hcost => ?_⟩
  let k := n ^ ⌈b⌉₊
  have hk : 0 < k := pow_pos hn _
  refine ⟨k,hk, fun x hx => ⟨(Abs.integral_iff _).mpr (fun p v => ?_), fun σ => ?_⟩⟩
  · have hu := hcost.trans (Nat.le_ceil b)
    rw [← mul_one (⌈b⌉₊ : ℝ)] at hu
    rw [map_mul, mul_comm, ←le_inv_mul_iff₀' (v.abs.pos (Nat.cast_ne_zero.mpr hk.ne'))]
    apply (hx v).trans
    apply (allowance_mono E _ hu).trans
    rw [allowance_nsmul, mul_one, ←v.kCost_eq, kCost_pow]
    exact pow_le_pow_left₀ (allowance_pos ..).le (h _) _
  · rw [map_mul,map_natCast,norm_mul,Complex.norm_natCast,
      show (2*(n:ℝ) + 1)*b = (2*b)*n + b by ring, exp_add]
    have hz : ‖σ x‖ ≤ exp b :=
      (hx (Emb.av (r := none) σ)).trans (allowance_mono E _ hcost)
    refine mul_le_mul ?_ hz (norm_nonneg _) (exp_pos _).le
    apply le_trans (b := exp (⌈b⌉₊ * (n:ℝ)))
    · rw [show k = n ^ ⌈b⌉₊ from rfl, Nat.cast_pow, exp_nat_mul]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (le_trans (le_add_of_nonneg_right zero_le_one)
        (add_one_le_exp _)) _
    · exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        ((Nat.ceil_lt_add_one (by linarith : 0 ≤ b)).le.trans (by linarith))
        (Nat.cast_nonneg _))

end OAI.NumberTheory.BSD.RADCOM.Sand
