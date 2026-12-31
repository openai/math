module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius

/-!
# Coordinates on the compactified Kerr cylinder

The ambient chart has Cartesian coordinates `z : V 4`, with time `z 0` and space
`sp z = (2 - x) n` where `n` is on the unit sphere (`rad n = 1`). The radial variable
`x` is zero at infinity. We use the full smooth locus `x < 2` (the complement of
`sp z = 0`) here.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false
noncomputable section

open SmoothBranching SmoothBranching.Extensions

open scoped _root_.ContDiff

/-- Radial coordinate (zero at infinity). -/
def x (z : V 4) : ℝ := 2 - rad (sp z)

/-- Outward spatial unit vector. -/
def ang (z : V 4) : V 3 := dir (sp z)

/-- Inverse change, from polar to Cartesian. -/
def polar (t ρ : ℝ) (n : V 3) : V 4 := tx t ((2 - ρ) • n)

variable {z : V 4} {ρ : ℝ} {n : V 3}

lemma x_tx (t : ℝ) (y : V 3) : x (tx t y) = 2 - rad y := by rw [x, sp_tx]

lemma ang_tx (t : ℝ) (y : V 3) : ang (tx t y) = dir y := by rw [ang, sp_tx]

lemma two_sub_x (z : V 4) : 2 - x z = rad (sp z) := sub_sub_cancel _ _

lemma sub_x_smul_ang (z : V 4) : (2 - x z) • ang z = sp z := by
  rw [two_sub_x, ang, rad_smul_dir]

lemma x_lt_iff : x z < 2 ↔ sp z ≠ 0 := by rw [← rad_pos_iff, ← two_sub_x, sub_pos]

lemma rad_ang (hz : x z < 2) : rad (ang z) = 1 := rad_dir (x_lt_iff.mp hz)

lemma ang_dot (hz : x z < 2) : ang z ⬝ᵥ ang z = 1 := rad_eq_one.mp (rad_ang hz)

@[simp] lemma polar_zero (t ρ : ℝ) (n : V 3) : polar t ρ n 0 = t := rfl

lemma sp_polar (t ρ : ℝ) (n : V 3) : sp (polar t ρ n) = (2 - ρ) • n := sp_tx _ _

lemma x_polar (t : ℝ) (hρ : ρ < 2) (hn : rad n = 1) : x (polar t ρ n) = ρ := by
  rw [polar, x_tx, rad_smul, hn, mul_one, abs_of_pos (sub_pos.mpr hρ), sub_sub_cancel]

lemma ang_polar (t : ℝ) (hρ : ρ < 2) (hn : rad n = 1) : ang (polar t ρ n) = n := by
  rw [polar, ang_tx, dir_smul (sub_pos.mpr hρ), dir_eq hn]

@[simp] lemma polar_repr (z : V 4) : polar (z 0) (x z) (ang z) = z := by
  rw [polar, sub_x_smul_ang, tx_sp]

variable {k : ℕ∞ω}

lemma continuous_x : Continuous x :=
  continuous_const.sub (continuous_rad.comp continuous_sp)

lemma contDiffAt_x (hz : x z < 2) : ContDiffAt ℝ k x z :=
  contDiffAt_const.sub ((contDiffAt_rad (x_lt_iff.mp hz)).comp z contDiff_sp.contDiffAt)

lemma contDiffAt_ang (hz : x z < 2) : ContDiffAt ℝ k ang z :=
  (contDiffAt_dir (x_lt_iff.mp hz)).comp z contDiff_sp.contDiffAt

lemma differentiableAt_x (hz : x z < 2) : DifferentiableAt ℝ x z :=
  (contDiffAt_x hz).differentiableAt one_ne_zero

lemma differentiableAt_ang (hz : x z < 2) : DifferentiableAt ℝ ang z :=
  (contDiffAt_ang hz).differentiableAt one_ne_zero

lemma fderiv_x (hz : x z < 2) (v : V 4) :
    fderiv ℝ x z v = -(ang z ⬝ᵥ sp v) := by
  have h := x_lt_iff.mp hz
  have hd := (differentiableAt_rad h).hasFDerivAt.comp z
    (show HasFDerivAt sp (spCLM 3) z from (spCLM 3).hasFDerivAt)
  exact (DFunLike.congr_fun (hd.const_sub 2).fderiv v).trans (congrArg Neg.neg (fderiv_rad h (sp v)))

lemma fderiv_ang (hz : x z < 2) (v : V 4) :
    fderiv ℝ ang z v = (2 - x z)⁻¹ • (sp v - (ang z ⬝ᵥ sp v) • ang z) := by
  rw [two_sub_x]
  have h := x_lt_iff.mp hz
  have hd := (differentiableAt_dir h).hasFDerivAt.comp z
    (show HasFDerivAt sp (spCLM 3) z from (spCLM 3).hasFDerivAt)
  exact (DFunLike.congr_fun hd.fderiv v).trans (fderiv_dir h (sp v))

lemma pd_zero_x (hz : x z < 2) : pd 0 x z = 0 := by
  rw [pd, fderiv_x hz, sp_single_zero, dotProduct_zero, neg_zero]

lemma pd_succ_x (hz : x z < 2) (i : Fin 3) : pd i.succ x z = -ang z i := by
  rw [pd, fderiv_x hz, sp_single_succ, dotProduct_single, mul_one]

lemma pd_zero_ang (hz : x z < 2) : pd 0 ang z = 0 := by
  rw [pd, fderiv_ang hz, sp_single_zero, dotProduct_zero, zero_smul, sub_zero, smul_zero]

lemma pd_succ_ang (hz : x z < 2) (i : Fin 3) :
    pd i.succ ang z = (2 - x z)⁻¹ • ((Pi.single i 1 : V 3) - ang z i • ang z) := by
  rw [pd, fderiv_ang hz, sp_single_succ, dotProduct_single, mul_one]

lemma contDiff_polar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t ρ : E → ℝ} {n : E → V 3}
    (ht : ContDiff ℝ k t) (hρ : ContDiff ℝ k ρ) (hn : ContDiff ℝ k n) :
    ContDiff ℝ k (fun y => polar (t y) (ρ y) (n y)) :=
  ht.tx ((contDiff_const.sub hρ).smul hn)

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
