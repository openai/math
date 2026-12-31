module

public import OAI.ArithmeticGeometry.Langlands.WordFrame
public import OAI.ArithmeticGeometry.Langlands.Word.Red
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Expansion in an approximate basis
-/

@[expose] public section
noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.ApproxBasis

open LinearAlgebra.Langlands NumberTheory.Langlands

open Word
variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
local notation "p" => (resChar K : ℕ)

variable {ι : Type} [Fintype ι] {n k : ℕ} {f : ι → ι → K} (hf : ApproxBasis f k)
include hf

theorem expand (x : ι → K) :
    ∃ c : ι → K, ‖c‖ ≤ ‖x‖ * (p : ℝ)^k ∧ x = ∑ i, c i • f i := by
  classical
  choose v hv dual using hf.dual
  let G := (Matrix.of v).transpose
  have eq : G * Matrix.of f = 1 := by
    rw [mul_eq_one_comm]
    ext i j
    rw [Matrix.one_apply]
    exact dual j i
  refine ⟨G.vecMul x, ?_, ?_⟩
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
    exact (norm_dotProduct_le x (v i)).trans (mul_le_mul_of_nonneg_left (hv i) (norm_nonneg _))
  · calc
      x = (Matrix.of f).vecMul (G.vecMul x) := by rw [Matrix.vecMul_vecMul, eq, Matrix.vecMul_one]
      _ = _ := Matrix.vecMul_eq_sum ..

omit hf in
private theorem red_p : Red (p : K) (p : Word K n) := by
  exact ⟨p, by simp, map_natCast ..⟩

private theorem expand_small (n : ℕ) (y : ι → K) (hy : ‖y‖ ≤ ((p : ℝ)^k)⁻¹) :
    ∃ c : ι → Word K n, RedVec y (∑ i, c i • redVec n (f i)) := by
  obtain ⟨c, hc, rfl⟩ := hf.expand y
  have hp := (resChar_real_gt K).trans' zero_lt_one
  have h : ‖c‖ ≤ 1 :=
    hc.trans (by rwa [← le_div_iff₀ (pow_pos hp k), one_div])
  refine ⟨redVec n c, fun j ↦ ?_⟩
  rw [Finset.sum_apply, Finset.sum_apply]
  exact Red.sum fun i _ ↦ (redVec_self h i).mul (redVec_self (hf.norm_le i) j)

theorem expand_word (x : ι → Word K n) :
    ∃ c : ι → Word K n, (p : Word K n)^k • x = ∑ i, c i • redVec n (f i) := by
  obtain ⟨y, hy⟩ := exists_redVec x
  have h : ‖(p : K)^k • y‖ ≤ ((p : ℝ)^k)⁻¹ := by
    rw [norm_smul, norm_pow, norm_resChar, inv_pow]
    exact mul_le_of_le_one_right (by positivity) hy.norm_le
  obtain ⟨c, hc⟩ := hf.expand_small n _ h
  exact ⟨c, (hy.smul (red_p.pow k)).unique hc⟩

theorem expand_jitter (n : ℕ) (i : ι) (r : ι → K)
    (hr : dist r (f i) ≤ ((p : ℝ)^(k+1))⁻¹) :
    ∃ c : ι → Word K n,
      redVec n (f i) = redVec n r + ∑ j, c j • (p : Word K n) • redVec n (f j) := by
  have hp := resChar_real_gt K
  have pp := zero_lt_one.trans hp
  have h : ‖(p : K)⁻¹ • (f i - r)‖ ≤ ((p : ℝ)^k)⁻¹ := by
    rw [norm_smul, norm_inv, norm_resChar, inv_inv, ← dist_eq_norm, dist_comm,
      ← le_div_iff₀' pp, div_eq_mul_inv, ← mul_inv]
    rwa [← pow_succ]
  obtain ⟨c, hc⟩ := hf.expand_small n _ h
  have nz : (p : K) ≠ 0 := by rw [← norm_pos_iff, norm_resChar]; positivity
  replace hc := hc.smul red_p
  rw [smul_inv_smul₀ nz, Finset.smul_sum] at hc
  refine ⟨c, ?_⟩
  simp_rw [smul_comm _ (p : Word K n)]
  rw [← sub_eq_iff_eq_add, eq_comm]
  have h := (redVec_self (hf.norm_le i)).sub hc
  rw [sub_sub_cancel] at h
  exact h.eq

end OAI.ArithmeticGeometry.Langlands.ApproxBasis
