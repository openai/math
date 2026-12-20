module

public import OAI.NumberTheory.BSD.RADCOM.C05.Frames.Mat
public import OAI.NumberTheory.BSD.RADCOM.C05.Gauss.Translate
import OAI.NumberTheory.BSD.RADCOM.C05.Gauss.Signs

/-!
# Matrix perturbation: support and tail estimate
-/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal RealInnerProductSpace
open Topology
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.BSD.RADCOM.Gauss
open scoped Matrix Matrix.Norms.Frobenius

namespace OAI.NumberTheory.BSD.RADCOM.Frames.Perturb
public section

variable {m : ℕ}

/-- Constant plus symmetrization. -/
@[expose] def affine (Y : Mat m) : Mat m :=
  (2 : ℝ) • 1 + (2 : ℝ)⁻¹ • (Y + Yᵀ)

/-- Spectral tail surrogate. -/
@[expose] def cost (Y : Mat m) : ℝ := ‖Yᵀ * Y‖ ^ 2

private theorem contraction {Y : Mat m} (h : cost Y ≤ 1) (x : Half m) :
    (Y *ᵥ x) ⬝ᵥ (Y *ᵥ x) ≤ x ⬝ᵥ x := by
  let Z := Yᵀ * Y
  have hz : (Z *ᵥ x) ⬝ᵥ (Z *ᵥ x) ≤ x ⬝ᵥ x := by
    calc
      _ ≤ ‖Z‖^2 * (x ⬝ᵥ x) := by
        rw [mat_norm_sq, Finset.sum_mul, dotProduct]
        apply Finset.sum_le_sum; intro i _
        simpa only [sq,Matrix.mulVec,dotProduct] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (Z i) x
      _ ≤ _ := mul_le_of_le_one_left (dot_nonneg x) h
  have hq : x ⬝ᵥ Z *ᵥ x ≤ x ⬝ᵥ x := by
    have := dot_nonneg (x - Z *ᵥ x)
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub,
      dotProduct_comm (Z *ᵥ x) x] at this
    linarith
  dsimp only [Z] at hq
  rwa [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at hq

theorem support_affine {Y : Mat m} (h : cost Y ≤ 1) :
    (affine Y - 1).PosSemidef ∧ ‖affine Y‖ ^ 2 ≤ 16 * (m : ℝ) := by
  constructor
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.isHermitian_iff_isSymm]
    constructor
    · unfold Matrix.IsSymm affine
      rw [Matrix.transpose_sub,Matrix.transpose_add,Matrix.transpose_smul,
        Matrix.transpose_smul,Matrix.transpose_add, Matrix.transpose_transpose,
        Matrix.transpose_one, add_comm Y]
    · intro x
      rw [star_trivial, affine, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
        Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_add,
        Matrix.dotProduct_mulVec x (Yᵀ), Matrix.vecMul_transpose,
        dotProduct_comm (Y *ᵥ x) x, smul_eq_mul, smul_eq_mul]
      have := dot_nonneg (x + Y *ᵥ x)
      rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm (Y *ᵥ x) x] at this
      linarith [contraction h x]
  · have hy : ‖Y‖ ^ 2 ≤ (m : ℝ) := by
      rw [mat_norm_sq,Finset.sum_comm]
      calc
        _ ≤ ∑ _j : Fin m, (1 : ℝ) := by
          apply Finset.sum_le_sum; intro j _
          simpa [Matrix.mulVec, dotProduct, Pi.single_apply, sq] using
            contraction h (Pi.single j 1)
        _ = _ := by simp
    have hy' : ‖Y‖ ≤ ‖(1 : Mat m)‖ := by
      nlinarith [@mat_one_sq m, norm_nonneg (1 : Mat m)]
    have ha : ‖affine Y‖ ≤ 4 * ‖(1 : Mat m)‖ := by
      apply (norm_add_le _ _).trans
      rw [norm_smul,norm_smul,norm_inv]; norm_num
      have := norm_add_le Y Yᵀ
      rw [Matrix.frobenius_norm_transpose] at this
      linarith [norm_nonneg (1 : Mat m)]
    exact (pow_le_pow_left₀ (norm_nonneg _) ha 2).trans (by rw [mul_pow,mat_one_sq]; norm_num)

abbrev Flat (m : ℕ) := Fin m × Fin m → ℝ

@[expose] def pack : Flat m →ₗ[ℝ] Mat m where
  toFun x := Matrix.of fun i j ↦ x (i,j)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

@[expose] def fourth : ℝ := avg (gauss ℝ) (fun x ↦ x ^ 4)

theorem fourth_nonneg : 0 ≤ fourth :=
  avg_nonneg (by fun_prop) (by intros; positivity)

private theorem fourth_bound (a b c d : Fin m × Fin m) :
    avg (gauss (Flat m)) (fun x ↦ (x a * x b) * (x c * x d)) ≤ fourth := by
  calc
    _ ≤ avg (gauss (Flat m)) (fun x ↦ (x a ^ 4 + x b ^ 4 + x c ^ 4 + x d ^ 4) / 4) := by
      refine avg_mono (by fun_prop) (by fun_prop) ?_
      intro x
      linarith [sq_nonneg (x a * x b - x c * x d), sq_nonneg (x a ^ 2 - x b ^ 2),
        sq_nonneg (x c ^ 2 - x d ^ 2)]
    _ = fourth := by
      simp only [avg_div, avg_add,
        gauss_eval _ (f := fun x : ℝ ↦ x ^ 4) (by fun_prop), fourth]
      ring

private theorem fourth_zero {a b c d : Fin m × Fin m} (hb : b ≠ a) (hc : c ≠ a) (hd : d ≠ a) :
    avg (gauss (Flat m)) (fun x ↦ (x a * x b) * (x c * x d)) = 0 := by
  have h := avg_comp (preserving_sign (fun i ↦ if i = a then 1 else 0))
    (fun x ↦ (x a * x b) * (x c * x d)) (by fun_prop)
  simp [PermCharge.signVec, hb, hc, hd, avg_neg] at h
  linarith

theorem avg_cost_pack :
    avg (gauss (Flat m)) (fun x ↦ cost (pack x)) ≤ 2 * fourth * (m : ℝ)^3 := by
  have he (x : Flat m) : cost (pack x) =
      ∑ i, ∑ j, ∑ k, ∑ l, (x (k,i) * x (k,j)) * (x (l,i) * x (l,j)) := by
    rw [cost, mat_norm_sq]
    simp only [Matrix.mul_apply, sq, Finset.sum_mul]
    simp only [Finset.mul_sum]; rfl
  rw [avg_congr he]
  simp only [avg_sum]
  calc
    _ ≤ ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
        ((if i = j then fourth else 0) + (if k = l then fourth else 0)) := by
      refine Finset.sum_le_sum (fun i _ ↦ Finset.sum_le_sum (fun j _ ↦
        Finset.sum_le_sum (fun k _ ↦ Finset.sum_le_sum (fun l _ ↦ ?_))))
      have := fourth_bound (k,i) (k,j) (l,i) (l,j)
      split_ifs with hij hkl hkl
      · linarith [fourth_nonneg]
      · simpa only [add_zero] using this
      · simpa only [zero_add] using this
      · rw [fourth_zero (by simp [Ne.symm hij]) (by simp [Ne.symm hkl])
          (by simp [Ne.symm hkl]), add_zero]
    _ = _ := by
      simp [Finset.sum_add_distrib]
      ring

theorem cost_nonneg (Y : Mat m) : 0 ≤ cost Y := sq_nonneg _

theorem cost_smul (a : ℝ) (Y : Mat m) : cost (a • Y) = a^4 * cost Y := by
  rw [cost, cost, Matrix.transpose_smul, smul_mul_assoc, mul_smul_comm,
    norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

private theorem transpose_pleasant : Pleasant (fun Y : Mat m ↦ Yᵀ) :=
  Pleasant.linear (Matrix.transposeLinearEquiv (Fin m) (Fin m) ℝ ℝ).toLinearMap

@[fun_prop] theorem pleasant_affine : Pleasant (affine : Mat m → Mat m) :=
  (Pleasant.const _).add ((Pleasant.const _).smul (Pleasant.id.add transpose_pleasant))

@[fun_prop] theorem pleasant_cost : Pleasant (cost : Mat m → ℝ) :=
  (Pleasant.bilinear (LinearMap.mul ℝ (Mat m)) transpose_pleasant Pleasant.id).norm.pow 2

end
end OAI.NumberTheory.BSD.RADCOM.Frames.Perturb
