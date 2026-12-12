module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Coefficients.Product

/-!
# Growth for matrices with log limit

Like Coefficients.Polylog, PurePeriod.Soft etc.; a direct estimate for the
specific asymptotic form needed by CurveDetection.Anchor.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence Groups Matrix Set Filter _root_.Topology
open scoped Matrix.Norms.Elementwise

variable {n : Type} [Fintype n] [DecidableEq n]

variable {ι : Type*} {l : Filter ι}

open Asymptotics

lemma Stream.growth (U : Stream n) (z : ι → ℂ)
    {A B : ι → GL n ℂ} {a b} (ha : Tendsto A l (𝓝 a)) (hb : Tendsto B l (𝓝 b)) :
    (fun i => (A i * U.f (z i) * B i).val) =O[l] (fun i => (1 + ‖z i‖) ^ Fintype.card n) := by
  simp_rw [Units.val_mul,U.expanded, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.mul_smul,Matrix.smul_mul,div_eq_mul_inv,mul_smul]

  refine IsBigO.fun_sum (fun j m => ?_)
  have pow : (fun i => z i ^ j) =O[l] (fun i => (1 + ‖z i‖) ^ Fintype.card n) := by
    refine isBigO_of_le _ fun i => ?_
    rw [norm_pow,Real.norm_of_nonneg (by positivity)]
    exact (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) j).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _))
        (Finset.mem_range.mp m).le)
  have v := ((Units.continuous_val.tendsto _ |>.comp ha).mul_const (U.N ^ j)).mul
    (Units.continuous_val.tendsto _ |>.comp hb)
  simpa only [smul_eq_mul,mul_one] using! pow.smul
    ((v.const_smul (j.factorial : ℂ)⁻¹).isBigO_one ℝ)

def LogLimitBound (z : ι → ℂ) (l : Filter ι) (P : ι → GL n ℂ) :=
    ∃ k : ℕ,
      (fun i => (P i).val) =O[l] (fun i => (1 + ‖z i‖)^k) ∧
      (fun i => (P i)⁻¹.val) =O[l] (fun i => (1 + ‖z i‖)^k)

lemma sotto (z : ι → ℂ) {P : ι → GL n ℂ} {b} (h : Tendsto P l (𝓝 b)) :
    LogLimitBound z l P :=
  ⟨0, by simp_rw [pow_zero]; exact ((Units.continuous_val.tendsto _).comp h).isBigO_one ℝ,
   by simp_rw [pow_zero]; exact ((Units.continuous_val.tendsto _).comp h.inv).isBigO_one ℝ⟩

lemma Stream.sotto (U : Stream n) (z : ι → ℂ) (a : GL n ℂ)
    {P : ι → GL n ℂ} {b} (h : Tendsto (fun i => U.f (-z i) * a * P i) l (𝓝 b)) :
    LogLimitBound z l P := by
  refine ⟨Fintype.card n, ?_, ?_⟩
  · simpa [U.neg, _root_.mul_assoc] using U.growth z (tendsto_const_nhds (x := a⁻¹)) h
  · simpa [_root_.mul_assoc] using U.growth (fun i => -z i) h.inv (tendsto_const_nhds (x := a))

end OAI.AlgebraicGeometry.ZilberPink.Jacobi
