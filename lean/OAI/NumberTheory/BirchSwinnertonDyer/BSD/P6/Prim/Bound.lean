module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Delta

/-!
# Bounds on the quadratic order
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common
open Nat (Primes)

variable [Plate]

theorem gA_neg : gA < 0 := by
  have e := congrArg Complex.re sq_gRoot
  simp [sq, gRoot_re] at e
  have : (gA : ℝ) < 0 := by nlinarith [gRoot_im_pos]
  exact_mod_cast this

theorem gNorm_gDelta_gt_one : 1 < gNorm gDelta := by
  suffices 1 < (gNorm gDelta : ℤ) by exact_mod_cast this
  rw [gNorm_formula, re_gDelta, im_gDelta]
  rcases gB_cases with h|h <;> simp [h] <;> linarith [gA_neg]

theorem finite_gNorm_le (n : ℕ) : {z | gNorm z ≤ n}.Finite := by
  let m : ℤ := n + 1
  refine Set.Finite.of_finite_image ?_ (QuadraticAlgebra.equivProd ..).injective.injOn
  refine ((Set.finite_Icc (-m) m).prod (Set.finite_Icc (-m) m)).subset ?_
  rintro _ ⟨z, hz : gNorm z ≤ n, rfl⟩
  change (-m ≤ z.re ∧ z.re ≤ m) ∧ -m ≤ z.im ∧ z.im ≤ m
  have hn : (gNorm z : ℤ) ≤ n := by exact_mod_cast hz
  rw [gNorm_formula] at hn
  have b : z.re ^ 2 + z.im ^ 2 ≤ 2 * n := by
    rcases gB_cases with k|k <;> rw [k] at hn <;>
      nlinarith [show gA ≤ -1 from by linarith [gA_neg], sq_nonneg (z.re + z.im)]
  unfold m
  constructor <;> constructor <;> nlinarith [sq_nonneg (z.re - 1), sq_nonneg (z.re + 1),
    sq_nonneg (z.im - 1), sq_nonneg (z.im + 1)]

theorem unit_mod_high {u : Gauss ℤ} {n : ℕ} (hn : 2 < n)
    (hu : gNorm u = 1) (he : gCast (ZMod n) u = 1) : u = 1 := by
  have h : (n : Gauss ℤ) ∣ u - 1 := (gCast_mod_eq_zero _).mp (by simp [he])
  by_contra hy
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero
    (gNorm_eq_zero.not.mpr (sub_ne_zero.mpr hy))) (map_dvd gNorm h)
  have hgt : (2 : ℝ)^2 < ‖gArch u - 1‖ ^ 2 := by
    rw [← map_one gArch, ← map_sub, gNorm_arch]
    rw [gNorm_natCast] at hle
    exact_mod_cast ((pow_lt_pow_left₀ hn (by simp) (by decide)).trans_le hle)
  have hu' : ‖gArch u‖ ^ 2 = 1 := by rw [gNorm_arch, hu, Nat.cast_one]
  apply hgt.not_ge
  apply pow_le_pow_left₀ (norm_nonneg _)
  refine (norm_sub_le ..).trans ?_
  rw [norm_one]; nlinarith

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim
