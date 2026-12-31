module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsErgoWeight

/-!
# A diagonal Sylvester estimate on matrices

If `A X + X B = Y` for positive diagonal matrices `A`, `B`, then
`2 √A X √B` is bounded by the norm of `Y`. No boundedness hypothesis on
`A`, `B` or `X`.

Proof by Cayley transform: conjugate the half-plane into the disk, then
use a geometric series with a sharp square-function bound. The proof
also works for weighted norms.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.MBd

set_option autoImplicit false

public section
noncomputable section

open Micro Filter
open MatOp (add_ap diag_mul_ap mul_diag_ap run_diag diag_mul_get mul_diag_get)
open scoped Topology

variable {I J : Type} {X Y : MatOp I J} {w : Wt I} {z : Wt J} {c : ℝ}

private theorem row_sq (p q u v : ℂ) (t : ℝ) (h : ‖p‖^2 + ‖q‖^2 = 1) :
    (t * ‖p*u + q*v‖)^2 ≤ (t * ‖u‖)^2 + (t * ‖v‖)^2 := by
  rw [mul_pow, mul_pow, mul_pow, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
  rw [norm_mul, norm_mul, ← one_mul (‖u‖^2 + _), ← h]
  linear_combination sq_nonneg (‖p‖ * ‖v‖ - ‖q‖ * ‖u‖)

/-- Fuse two norm bounds by orthogonal columns. -/
theorem fuse (hx : MBd w z X c) (hy : MBd w z Y c)
    {f g : Arr I} {p q : Arr J}
    (hf : ∀ i, ‖f i‖^2 + ‖g i‖^2 = 1)
    (hp : ∀ j, ‖p j‖^2 + ‖q j‖^2 = 1) :
    MBd w z (MatOp.diag p ⊚ X ⊚ MatOp.diag f + MatOp.diag q ⊚ Y ⊚ MatOp.diag g) c := by
  apply of_test
  intro x fx bx
  simp only [add_ap, diag_mul_ap, mul_diag_ap, run_diag]
  have F := (fx.diagOp f).fits w
  have G := (fx.diagOp g).fits w
  have e : wnorm w (diagOp f x)^2 + wnorm w (diagOp g x)^2 = wnorm w x ^ 2 := by
    apply (F.energy.add G.energy).unique
    convert bx.fits.energy using 1
    funext i
    simp only [diagOp_apply, norm_mul]
    linear_combination (w i * ‖x i‖)^2 * hf i
  refine ⟨hx.nonneg, fun s => ?_⟩
  refine le_trans ?_ ((add_le_add ((hx.ap F.self).bound s) ((hy.ap G.self).bound s)).trans ?_)
  · rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => row_sq _ _ _ _ _ (hp j)
  · rw [mul_pow, mul_pow, ← mul_add, e]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (wnorm_nonneg ..) bx.wnorm_le)

/-- Disk form. solve `X = p X f + q Y g`. -/
theorem fuse_fix (hy : MBd w z Y c)
    {f g : Arr I} {p q : Arr J}
    (hf : ∀ i, ‖f i‖^2 + ‖g i‖^2 = 1)
    (hp : ∀ j, ‖p j‖^2 + ‖q j‖^2 = 1)
    (small : ∀ j i, ‖p j * f i‖ < 1)
    (fix : ∀ j i, (1 - p j * f i) * X.get j i = q j * Y.get j i * g i) :
    MBd w z X c := by
  let Z (n : ℕ) : MatOp I J := ⟨fun j i => (1 - (p j * f i)^n) * X.get j i⟩
  have z0 : Z 0 = 0 := MatOp.ext fun j i => by
    simp only [Z, pow_zero, sub_self, zero_mul, MatOp.zero_get]
  have zs (n) : Z (n+1) =
      MatOp.diag p ⊚ Z n ⊚ MatOp.diag f + MatOp.diag q ⊚ Y ⊚ MatOp.diag g := by
    ext j i
    simp only [MatOp.add_get, diag_mul_get, mul_diag_get, Z, pow_succ]
    linear_combination fix j i
  have lim : Tendsto Z atTop (𝓝 X) := MatOp.tendsto_iff.mpr fun j i => by
    simpa only [sub_zero, one_mul] using
      ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (small j i)).const_sub 1).mul_const (X.get j i)
  refine of_tendsto lim (.of_forall fun n => ?_)
  induction n with
  | zero => rw [z0]; exact MBd.zero.mono hy.nonneg
  | succ n ih => rw [zs]; exact ih.fuse hy hf hp

private def cay (a : ℝ) : ℂ := (((a^2 - 1) / (a^2 + 1) : ℝ) : ℂ)
private def off (a : ℝ) : ℂ := (((2*a) / (a^2 + 1) : ℝ) : ℂ)

private theorem disk (a : ℝ) : ‖cay a‖^2 + ‖off a‖^2 = 1 := by
  simp only [cay, off, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  field_simp
  ring

private theorem small {a : ℝ} (ha : 0 < a) : ‖cay a‖ < 1 := by
  rw [cay, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (show 0 < a^2 + 1 by positivity),
    div_lt_one (by positivity)]
  exact abs_lt.mpr ⟨by linarith [pow_pos ha 2], by linarith⟩

private theorem cay_eq (a b : ℝ) :
    (1 - cay a * cay b) * (2 * (a:ℂ) * b) =
      off a * ((a:ℂ)^2 + (b:ℂ)^2) * off b := by
  unfold cay off
  norm_cast
  field_simp
  ring

/-- Sylvester bound, parameterized by the square roots. -/
theorem sylvester_sq (hy : MBd w z Y c) (a : Wt J) (b : Wt I)
    (eqn : ∀ j i, ((a j : ℂ)^2 + (b i : ℂ)^2) * X.get j i = Y.get j i) :
    MBd (w / b) (z * a) X (c/2) := by
  let Z := (1/2 : ℝ) • (MatOp.weight a⁻¹ ⊚ Y ⊚ MatOp.weight b⁻¹)
  have hz : MBd (w / b) (z * a) Z (c/2) := by
    have h1 := weight a⁻¹ (z * a)
    rw [mul_inv_cancel_right] at h1
    simpa only [one_mul, mul_one, ← div_eq_mul_inv, abs_of_pos (by norm_num : (0:ℝ) < 1/2),
      one_div_mul_eq_div] using (h1.mul (hy.mul (weight b⁻¹ w))).rsmul (1/2)
  apply hz.fuse_fix (fun i => disk (b i)) (fun j => disk (a j))
  · intro j i
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (small (b.pos i)).le).trans_lt (small (a.pos j))
  · intro j i
    simp only [Z, MatOp.smul_get, MatOp.weight_eq, diag_mul_get, mul_diag_get, Complex.real_smul,
      Wt.inv_apply, Complex.ofReal_inv, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat, ← eqn]
    have ha := Complex.ofReal_ne_zero.mpr (a.pos j).ne'
    have hb := Complex.ofReal_ne_zero.mpr (b.pos i).ne'
    field_simp
    linear_combination X.get j i * cay_eq (a j) (b i)

theorem sylvester (hy : MBd w z Y c) (A : Wt J) (B : Wt I)
    (eqn : ∀ j i, ((A j : ℂ) + B i) * X.get j i = Y.get j i) :
    MBd (w / B.rpow (1/2)) (z * A.rpow (1/2)) X (c/2) := by
  apply hy.sylvester_sq
  intro j i
  rw [Wt.rpow_apply, Wt.rpow_apply, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sq_sqrt (A.pos j).le,
    Real.sq_sqrt (B.pos i).le]
  exact eqn j i

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.MBd
