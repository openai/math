module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Hyp.CommonEmptyGeoHypAPI
public import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.ScopedNS

/-!
# Disk metric computations

We work with the empty model metric in stereographic coordinates. The main
calculations here are for two frames: first the collar frame near the wall,
then the global cylinder frame.

# I. Collar computation

Implementation of the FG collar formulas (`Collar.Theory`).

In matrix calculations we work blockwise and use the splitting along a unit vector.
For instance `det_frame` follows by factoring off the Householder reflection swapping
the unit vector with the initial axis. For the Jacobian we differentiate `col` and
`unit` directly; most of the calculation then reuses that same orthogonal splitting.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section
noncomputable section

section
namespace Collar
namespace Proof

open Matrix Cal

variable {F : Type} [Field F]

/-! ## Block formulas -/

section
variable (a : F) (b c : V3 F) (d : M3 F)

theorem smul_block (r : F) :
    r • block a b c d = block (r * a) (r • b) (r • c) (r • d) := by
  ext i j
  simp only [Matrix.smul_apply]
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [block_zero, block_succ, put_zero, put_succ, Pi.smul_apply, Matrix.smul_apply,
      smul_eq_mul]

theorem block_mul_diag (r : F) (e : M3 F) :
    block a b c d * block r 0 0 e = block (a*r) (b ᵥ* e) (r • c) (d*e) := by
  simp [block_mul]

theorem diag_mul_block (r : F) (e : M3 F) :
    block r 0 0 e * block a b c d = block (r*a) (r • b) (e *ᵥ c) (e*d) := by
  simp [block_mul]

theorem block_mul_border (e : M3 F) :
    block a b c d * border e = block a (b ᵥ* e) c (d*e) := by
  rw [border, block_mul_diag, mul_one, one_smul]

theorem border_mul_block (e : M3 F) :
    border e * block a b c d = block a b (e *ᵥ c) (e*d) := by
  rw [border, diag_mul_block, one_mul, one_smul]

theorem det_block_low :
    (block a 0 c d).det = a * d.det := by
  rw [det_succ_row_zero, Fin.sum_univ_succ]
  have hs : (block a 0 c d).submatrix Fin.succ Fin.succ = d := by
    ext
    rw [submatrix_apply, block_succ, put_succ]
  simp [put_succ, hs]

theorem det_border : (border d).det = d.det := by
  rw [border, det_block_low, one_mul]

theorem det_tilt (ω x : V3 F) : (tilt a ω x).det = 1 + a := by
  rw [tilt, det_block_low, det_one, mul_one]

theorem disk_g (X : V4 F) :
    g X = block (-1) 0 0 (factor (tail X) ^ 2 • 1) := by
  ext i j
  rw [g, diagonal_apply]
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [block_succ, put_succ, Ne.symm (Fin.succ_ne_zero _), Matrix.one_apply]

end

theorem rank_det {ι : Type} [Fintype ι] [DecidableEq ι] (u v : ι → F) :
    (1 + vecMulVec u v).det = 1 + v ⬝ᵥ u := by
  rw [vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow]

/-! ## Orthogonal splitting -/

theorem nn_transpose (w : V3 F) : (nn w)ᵀ = nn w := by
  rw [nn, transpose_vecMulVec]

theorem proj_transpose (w : V3 F) : (proj w)ᵀ = proj w := by
  rw [proj, transpose_sub, transpose_one, nn_transpose]

theorem nn_add_proj (w : V3 F) : nn w + proj w = 1 :=
  add_sub_cancel ..

theorem nn_mulVec (w x : V3 F) : nn w *ᵥ x = (w ⬝ᵥ x) • w := by
  rw [← nn_transpose, mulVec_transpose, nn, vecMul_vecMulVec, dotProduct_comm]

/-- Keeps the normal component unchanged, scales its complement. -/
def splitM (a : F) (w : V3 F) : M3 F := nn w + a • proj w

theorem splitM_one (w : V3 F) : splitM 1 w = 1 := by
  rw [splitM, one_smul, nn_add_proj]

section
variable {w : V3 F} (hw : w ⬝ᵥ w = 1)
include hw

theorem nn_w : nn w *ᵥ w = w := by rw [nn_mulVec, hw, one_smul]

theorem proj_w : proj w *ᵥ w = 0 := by
  rw [proj, sub_mulVec, one_mulVec, nn_w hw, sub_self]

theorem w_nn : w ᵥ* nn w = w := by rw [← nn_transpose, vecMul_transpose, nn_w hw]

theorem w_proj : w ᵥ* proj w = 0 := by rw [← proj_transpose, vecMul_transpose, proj_w hw]

theorem nn_nn : nn w * nn w = nn w :=
  (mul_vecMulVec (nn w) w w).trans (congrArg (vecMulVec · w) (nn_w hw))

theorem proj_nn : proj w * nn w = 0 := by
  rw [proj, sub_mul, one_mul, nn_nn hw, sub_self]

theorem nn_proj : nn w * proj w = 0 := by
  rw [proj, mul_sub, mul_one, nn_nn hw, sub_self]

theorem proj_proj : proj w * proj w = proj w := by
  rw [show proj w * proj w = proj w * (1 - nn w) from rfl, mul_sub, mul_one, proj_nn hw, sub_zero]

theorem w_splitM (a : F) : w ᵥ* splitM a w = w := by
  rw [splitM, vecMul_add, w_nn hw, vecMul_smul, w_proj hw, smul_zero, add_zero]

theorem proj_splitM (a : F) : proj w * splitM a w = a • proj w := by
  rw [splitM, mul_add, proj_nn hw, zero_add, Matrix.mul_smul, proj_proj hw]

theorem nn_splitM (a : F) : nn w * splitM a w = nn w :=
  (vecMulVec_mul w w _).trans (congrArg (vecMulVec w) (w_splitM hw a))

theorem splitM_mul (a b : F) : splitM a w * splitM b w = splitM (a*b) w := by
  rw [splitM, add_mul, nn_splitM hw, Matrix.smul_mul, proj_splitM hw, smul_smul]
  rfl

theorem det_splitM (a : F) : (splitM a w).det = a^2 := by
  by_cases ha : a = 0
  · rw [ha, splitM, zero_smul, add_zero, nn, det_vecMulVec, sq, zero_mul]
  have hd : splitM a w = a • (1 + vecMulVec ((a⁻¹-1) • w) w) := by
    rw [smul_vecMulVec, smul_add, smul_smul, mul_sub, mul_inv_cancel₀ ha, mul_one,
      ← nn, sub_smul, one_smul, splitM, proj, smul_sub]
    rw [← add_sub_assoc, add_comm (nn w), add_sub_assoc]
  rw [hd, det_smul, rank_det, dotProduct_smul, hw, smul_eq_mul, mul_one, add_sub_cancel,
    Fintype.card_fin]
  exact (congrArg (· * a⁻¹) (pow_succ a 2)).trans (mul_inv_cancel_right₀ ha _)

end

/-! ## Frame matrix -/

def swap (w : V3 F) : M4 F := block 0 w w (proj w)

theorem swap_eq (w : V3 F) :
    swap w = 1 + vecMulVec (put (-1) w) (put 1 (-w)) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [swap, block_succ, put_succ, proj, nn, vecMulVec_apply, Matrix.one_apply,
      Ne.symm (Fin.succ_ne_zero _), sub_eq_add_neg]

theorem det_swap {w : V3 F} (hw : w ⬝ᵥ w = 1) :
    (swap w).det = -1 := by
  rw [swap_eq, rank_det, dot_put, neg_dotProduct, hw, one_mul, add_neg_cancel_left]

theorem det_frame (y : F) {w : V3 F} (hw : w ⬝ᵥ w = 1) :
    (frame y w).det = - slope y * rad y ^ 2 := by
  have hf : frame y w = swap w * block (slope y) 0 0 (splitM (rad y) w) := by
    rw [swap, block_mul_diag, zero_mul, w_splitM hw, proj_splitM hw]; rfl
  rw [hf, det_mul, det_swap hw, det_block_low, det_splitM hw, ← mul_assoc, neg_one_mul]

theorem frame_splitM {w : V3 F} (hw : w ⬝ᵥ w = 1) (y a : F) :
    frame y w * border (splitM a w) =
      block 0 w (slope y • w) (rad y • a • proj w) := by
  rw [frame, block_mul_border, w_splitM hw, Matrix.smul_mul, proj_splitM hw]

/-- Generalized swap, useful both for the inverse and metric calculations. -/
def anti (a b c : F) (w : V3 F) : M4 F :=
  block 0 (a • w) (b • w) (c • proj w)

theorem frame_eq (y : F) (w : V3 F) :
    frame y w = anti 1 (slope y) (rad y) w := by
  rw [anti, one_smul]; rfl

theorem invFrame_eq (y : F) (w : V3 F) :
    invFrame y w = anti (slope y)⁻¹ 1 (rad y)⁻¹ w := by
  rw [anti, one_smul]; rfl

theorem anti_transpose (a b c : F) (w : V3 F) :
    (anti a b c w)ᵀ = anti b a c w := by
  rw [anti, block_transpose, transpose_smul, proj_transpose]; rfl

theorem diag_mul_anti (k l a b c : F) (w : V3 F) :
    block k 0 0 (l • 1) * anti a b c w = anti (k*a) (l*b) (l*c) w := by
  rw [anti, diag_mul_block, mul_zero, smul_mulVec, one_mulVec, Matrix.smul_mul, one_mul,
    smul_smul, smul_smul, smul_smul]
  rfl

theorem anti_mul {w : V3 F} (hw : w ⬝ᵥ w = 1) (a b c d e f : F) :
    anti a b c w * anti d e f w = block (a*e) 0 0 ((b*d) • nn w + (c*f) • proj w) := by
  rw [anti, anti, block_mul, smul_dotProduct, dotProduct_smul, hw, smul_eq_mul, smul_eq_mul,
    mul_one]
  simp only [zero_mul, zero_add, zero_smul, smul_vecMul, vecMul_smul, w_proj hw, smul_zero,
    smul_mulVec, mulVec_smul, proj_w hw]
  rw [smul_vecMulVec, vecMulVec_smul, Matrix.smul_mul, Matrix.mul_smul,
    proj_proj hw, smul_smul, smul_smul]
  rfl

/-! ## Tilt -/

theorem spin_smul (ω x : V3 F) (r : F) : spin ω (r • x) = r • spin ω x := by
  funext i
  simp only [spin, Pi.smul_apply, smul_eq_mul]
  simp only [mul_left_comm _ r, ← mul_sub, apply_ite (r * ·)]

theorem dot_spin (ω x : V3 F) : x ⬝ᵥ spin ω x = 0 := by
  simp [dotProduct, Fin.sum_univ_three, spin]
  ring

theorem det_wtilt (d0 : F) (ω : V3 F) {w : V3 F} (hw : w ⬝ᵥ w = 1) :
    (wtilt d0 ω w).det = 1 + d0 := by
  rw [wtilt, rank_det, dotProduct_sub, dotProduct_smul, hw, dot_spin, sub_zero,
    smul_eq_mul, mul_one]

theorem w_wtilt {w : V3 F} (hw : w ⬝ᵥ w = 1) (d0 : F) (ω : V3 F) :
    w ᵥ* wtilt d0 ω w = (1 + d0) • w := by
  rw [wtilt, vecMul_add, vecMul_one, vecMul_vecMulVec, dotProduct_sub, dot_spin,
    dotProduct_smul, hw, sub_zero, smul_eq_mul, mul_one, add_smul, one_smul]

theorem proj_wtilt {w : V3 F} (hw : w ⬝ᵥ w = 1) (d0 : F) (ω : V3 F) :
    proj w * wtilt d0 ω w = vecMulVec (-spin ω w) w + proj w := by
  have hs : proj w *ᵥ spin ω w = spin ω w := by
    rw [proj, sub_mulVec, one_mulVec, nn_mulVec, dot_spin, zero_smul, sub_zero]
  rw [wtilt, mul_add, mul_one, mul_vecMulVec, mulVec_sub, mulVec_smul,
    proj_w hw, smul_zero, zero_sub, hs, add_comm]

theorem tilt_frame {w : V3 F} (hw : w ⬝ᵥ w = 1) (y d0 : F) (ω : V3 F) :
    tilt d0 ω (rad y • w) * frame y w = frame y w * border (wtilt d0 ω w) := by
  rw [frame, block_mul_border, w_wtilt hw, Matrix.smul_mul, proj_wtilt hw, smul_add,
    tilt, block_mul, spin_smul, ← smul_neg, smul_vecMulVec]
  simp

theorem tang_neg (y : F) (w : V3 F) : tang (-y) w = tang y w := by
  simp only [tang, co, neg_sq]

/-! ## Radial and metric formulas -/

theorem ne_zero {w : V3 F} (hw : w ⬝ᵥ w = 1) : w ≠ 0 := by
  rintro rfl
  rw [zero_dotProduct] at hw
  exact zero_ne_one hw

variable [LinearOrder F] [IsStrictOrderedRing F]

theorem co_pos (y : F) : 0 < co y :=
  add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (sq_nonneg y) (by norm_num))

theorem two_add_pos {y : F} (hy : |y| < 2) : 0 < 2 + y :=
  neg_lt_iff_pos_add'.mp (abs_lt.mp hy).1

theorem rad_pos {y : F} (hy : |y| < 2) : 0 < rad y :=
  div_pos (sub_pos.mpr (abs_lt.mp hy).2) (two_add_pos hy)

theorem slope_neg {y : F} (hy : |y| < 2) : slope y < 0 :=
  div_neg_of_neg_of_pos (by norm_num) (pow_pos (two_add_pos hy) _)

theorem frame_invFrame {y : F} (hy : |y| < 2) {w : V3 F} (hw : w ⬝ᵥ w = 1) :
    frame y w * invFrame y w = 1 := by
  rw [frame_eq, invFrame_eq, anti_mul hw, one_mul, mul_inv_cancel₀ (slope_neg hy).ne,
    mul_inv_cancel₀ (rad_pos hy).ne', one_smul, one_smul, nn_add_proj]
  exact border_one

theorem invFrame_frame {y : F} (hy : |y| < 2) {w : V3 F} (hw : w ⬝ᵥ w = 1) :
    invFrame y w * frame y w = 1 :=
  mul_eq_one_comm.mp (frame_invFrame hy hw)

theorem dot_nonneg (x : V3 F) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem dot_ne {x : V3 F} (hx : x ≠ 0) : x ⬝ᵥ x ≠ 0 := by
  intro he
  apply hx
  funext i
  apply mul_self_eq_zero.mp
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (x j))).mp he i
    (Finset.mem_univ _)

theorem one_add_dot (x : V3 F) : 0 < 1 + x ⬝ᵥ x :=
  add_pos_of_pos_of_nonneg zero_lt_one (dot_nonneg x)

theorem factor_pos (x : V3 F) : 0 < factor x :=
  div_pos zero_lt_two (one_add_dot x)

theorem factor_pt {y : F} (hy : |y| < 2) {w : V3 F} (hw : w ⬝ᵥ w = 1) :
    co y * factor (rad y • w) = (2+y)^2 / 4 := by
  have hy' := (two_add_pos hy).ne'
  rw [factor, ← mul_div_assoc, div_eq_iff (one_add_dot _).ne', smul_dotProduct,
    dotProduct_smul, hw, smul_eq_mul, smul_eq_mul, mul_one, rad, co]
  field_simp
  ring

theorem z_pt {y : F} (hy : |y| < 2) {w : V3 F} (hw : w ⬝ᵥ w = 1) (t : F) :
    co y * z (pt y t w) = y := by
  rw [z, pt, tail_put, mul_sub, mul_one, factor_pt hy hw, co]
  ring

theorem scale_rad {y : F} (hy : |y| < 2) :
    rad y * ((2+y)^2 / 4) = 1 - y^2 / 4 := by
  rw [rad, sq, ← mul_div_assoc, ← mul_assoc, div_mul_cancel₀ _ (two_add_pos hy).ne']
  ring

theorem scale_slope {y : F} (hy : |y| < 2) :
    slope y * ((2+y)^2 / 4) = -1 := by
  rw [slope, ← mul_div_assoc, div_mul_cancel₀ _ (pow_pos (two_add_pos hy) _).ne']
  norm_num

theorem col_metric {y : F} (hy : |y| < 2) {w : V3 F} (hw : w ⬝ᵥ w = 1) (t : F) :
    co y ^ 2 • ((frame y w)ᵀ * g (pt y t w) * frame y w) = border (tang y w) := by
  -- Two scalar simplifications use the same identity.
  have hs (a : F) :
      co y ^ 2 * (a * (factor (rad y • w) ^ 2 * a)) = (a * ((2+y)^2 / 4))^2 := by
    rw [← factor_pt hy hw, mul_comm (_ ^ 2) a, ← mul_assoc a a, ← sq, mul_pow,
      mul_left_comm, ← mul_pow]
  rw [Matrix.mul_assoc, disk_g, pt, tail_put, frame_eq, anti_transpose, diag_mul_anti,
    anti_mul hw, smul_block, hs, scale_slope hy, neg_sq, one_pow, smul_zero, smul_add,
    smul_smul, smul_smul, hs, scale_rad hy, mul_one, one_mul, mul_neg_one]
  rfl

theorem col_shift {y : F} (hy : |y| < 2) {w : V3 F} (hw : w ⬝ᵥ w = 1)
    (t d0 : F) (ω : V3 F) :
    co y ^ 2 • ((frame y w)ᵀ * shift d0 ω (pt y t w) * frame y w) =
      border ((wtilt d0 ω w)ᵀ * tang y w * wtilt d0 ω w) := by
  have ht : tail (pt y t w) = rad y • w := tail_put ..
  rw [← border_mul, ← border_mul, ← border_transpose, ← col_metric hy hw t,
    Matrix.mul_smul, Matrix.smul_mul, shift, ht]
  apply congrArg (co y ^ 2 • ·)
  rw [← mul_assoc, ← mul_assoc, ← transpose_mul, mul_assoc, tilt_frame hw,
    transpose_mul]
  simp only [mul_assoc]

/-! ## Radius -/

variable [Streets F] [Spots F F] [City F]

theorem radius_nonneg (x : V3 F) : 0 ≤ radius x := rt_nonneg _

theorem radius_pos {x : V3 F} (hx : x ≠ 0) : 0 < radius x := rt_pos (dot_ne hx)

theorem radius_sq (x : V3 F) : radius x ^ 2 = x ⬝ᵥ x := by
  rw [radius, rt_sq, abs_of_nonneg (dot_nonneg _)]

theorem radius_smul (r : F) (x : V3 F) : radius (r • x) = |r| * radius x := by
  rw [radius, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul, rt_mul,
    ← sq, rt_sq_abs]
  rfl

theorem radius_unit {w : V3 F} (hw : w ⬝ᵥ w = 1) : radius w = 1 := by
  rw [radius, hw, rt_one]

theorem dot_unit {x : V3 F} (hx : x ≠ 0) : unit x ⬝ᵥ unit x = 1 := by
  rw [unit, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul, ← mul_inv,
    ← sq, radius_sq, inv_mul_cancel₀ (dot_ne hx)]

theorem unit_smul {r : F} (hr : 0 < r) (x : V3 F) : unit (r • x) = unit x := by
  rw [unit, radius_smul, abs_of_pos hr, smul_smul, _root_.mul_inv_rev,
    inv_mul_cancel_right₀ hr.ne']
  rfl

theorem unit_eq {w : V3 F} (hw : w ⬝ᵥ w = 1) : unit w = w := by
  rw [unit, radius_unit hw, inv_one, one_smul]

theorem radius_smul_unit (x : V3 F) : radius x • unit x = x := by
  rw [unit]
  by_cases hx : x = 0
  · rw [hx, smul_zero, smul_zero]
  · rw [smul_smul, mul_inv_cancel₀ (radius_pos hx).ne', one_smul]

theorem radius_polar {r : F} (hr : 0 < r) {w : V3 F} (hw : w ⬝ᵥ w = 1) :
    radius (r • w) = r := by
  rw [radius_smul, abs_of_pos hr, radius_unit hw, mul_one]

theorem unit_polar {r : F} (hr : 0 < r) {w : V3 F} (hw : w ⬝ᵥ w = 1) :
    unit (r • w) = w :=
  (unit_smul hr w).trans (unit_eq hw)

theorem one_add_radius (x : V3 F) : 0 < 1 + radius x :=
  add_pos_of_pos_of_nonneg zero_lt_one (radius_nonneg _)

/-! ## Coordinate inverse -/

theorem yOf_lower (x : V3 F) : -2 < yOf x := by
  rw [yOf, invRad, lt_div_iff₀ (one_add_radius x)]
  linarith only

theorem abs_yOf_lt {x : V3 F} (hx : x ≠ 0) : |yOf x| < 2 := by
  refine abs_lt.mpr ⟨yOf_lower x, ?_⟩
  rw [yOf, invRad, div_lt_iff₀ (one_add_radius x)]
  linarith only [radius_pos hx]

theorem rad_yOf (x : V3 F) : rad (yOf x) = radius x := by
  rw [rad, div_eq_iff (neg_lt_iff_pos_add'.mp (yOf_lower x)).ne', yOf, invRad]
  have := (one_add_radius x).ne'
  field_simp
  ring

theorem yOf_pt {y : F} (hy : |y| < 2) {w : V3 F} (hw : w ⬝ᵥ w = 1) :
    yOf (rad y • w) = y := by
  have := (two_add_pos hy).ne'
  rw [yOf, invRad, div_eq_iff (one_add_radius _).ne', radius_polar (rad_pos hy) hw, rad]
  field_simp
  ring

theorem col_put {w : V3 F} (hw : w ⬝ᵥ w = 1) (t y : F) :
    col t (put y w) = pt y t w := by
  rw [col, put_zero, tail_put, radius_unit hw, unit_eq hw, add_sub_cancel_right]

theorem invCol_col (p : F) {X : V4 F} (hy : |X 0| < 2) (hv : tail X ≠ 0) :
    invCol p (col p X) = X := by
  rw [invCol, col, pt, tail_put, put_zero, yOf_pt hy (dot_unit hv),
    unit_polar (rad_pos hy) (dot_unit hv), add_sub_cancel, add_sub_cancel_left,
    radius_smul_unit, put_tail]

theorem col_invCol {p : F} {X : V4 F} (hx : tail X ≠ 0) (ht : p < 1 + X 0) :
    col p (invCol p X) = X := by
  rw [col, invCol, tail_put, put_zero, radius_polar (sub_pos.mpr ht) (dot_unit hx),
    unit_polar (sub_pos.mpr ht) (dot_unit hx), pt, rad_yOf, radius_smul_unit,
    add_sub_cancel, add_sub_cancel_left, put_tail]

/-! ## Off-center matrices -/

theorem turn_unit {w : V3 F} (hw : w ⬝ᵥ w = 1) : turn w = 1 := by
  rw [turn, radius_unit hw, inv_one, one_smul, nn_add_proj]

omit [LinearOrder F] [IsStrictOrderedRing F] [City F] [Spots F F] in
theorem turn_eq (v : V3 F) : turn v = splitM (radius v)⁻¹ (unit v) := rfl

theorem turn_invTurn {v : V3 F} (hv : v ≠ 0) : turn v * invTurn v = 1 := by
  change turn v * splitM (radius v) (unit v) = 1
  rw [turn_eq, splitM_mul (dot_unit hv), inv_mul_cancel₀ (radius_pos hv).ne', splitM_one]

theorem invTurn_turn {v : V3 F} (hv : v ≠ 0) : invTurn v * turn v = 1 :=
  mul_eq_one_comm.mp (turn_invTurn hv)

theorem det_turn {v : V3 F} (hv : v ≠ 0) : (turn v).det = ((radius v)⁻¹)^2 :=
  det_splitM (dot_unit hv) _

theorem det_jacCol_pos {X : V4 F} (hy : |X 0| < 2) (hv : tail X ≠ 0) :
    0 < (jacCol X).det := by
  rw [jacCol, det_mul, det_border, det_frame _ (dot_unit hv), det_turn hv]
  exact mul_pos (mul_pos (neg_pos.mpr (slope_neg hy)) (pow_pos (rad_pos hy) _))
    (pow_pos (inv_pos.mpr (radius_pos hv)) _)

/-! ## Slide -/

theorem slide_eq (δ : F) (v : V3 F) :
    slide δ v = (radius v + δ) • unit v := by
  rw [slide, add_smul, radius_smul_unit]

theorem radius_slide {δ : F} {v : V3 F} (hv : v ≠ 0) (h : 0 < radius v + δ) :
    radius (slide δ v) = radius v + δ := by
  rw [slide_eq, radius_polar h (dot_unit hv)]

theorem unit_slide {δ : F} {v : V3 F} (hv : v ≠ 0) (h : 0 < radius v + δ) :
    unit (slide δ v) = unit v := by
  rw [slide_eq, unit_polar h (dot_unit hv)]

theorem col_slide {δ : F} {v : V3 F} (hv : v ≠ 0) (h : 0 < radius v + δ) (p y : F) :
    col p (put y (slide δ v)) = col (p + δ) (put y v) := by
  simp only [col, put_zero, tail_put, radius_slide hv h, unit_slide hv h]
  rw [add_assoc, add_comm δ]

end Proof

/-! ## Smoothness -/

namespace Proof

open Matrix Cal

variable {F : Type} [Spots F F]
  {ι : Type} [Fintype ι] [DecidableEq ι] {x : ι → F}

theorem nice_put {a : (ι → F) → F} {b : (ι → F) → V3 F}
    (ha : nice a x) (hb : niceV b x) :
    niceV (fun y => put (a y) (b y)) x := by
  intro i
  cases i using Fin.cases
  · exact ha
  · simp only [put_succ]
    exact hb _

theorem nice_block {a : (ι → F) → F} {b c : (ι → F) → V3 F} {d : (ι → F) → M3 F}
    (ha : nice a x) (hb : niceV b x) (hc : niceV c x) (hd : niceM d x) :
    niceM (fun y => block (a y) (b y) (c y) (d y)) x := by
  intro i j
  cases i using Fin.cases
  · exact nice_put ha hb j
  · rename_i i
    simp only [block_succ]
    exact nice_put (hc i) (hd i) j

variable [Field F] [Streets F] [Laws F F]

theorem nice_spin {u v : (ι → F) → V3 F} (hu : niceV u x) (hv : niceV v x) :
    niceV (fun y => spin (u y) (v y)) x := by
  intro i
  simp only [spin]
  split_ifs <;> exact ((hu _).mul (hv _)).sub ((hu _).mul (hv _))

theorem nice_nn {w : (ι → F) → V3 F} (hw : niceV w x) : niceM (fun y => nn (w y)) x :=
  fun i j => (hw i).mul (hw j)

theorem nice_project {w : (ι → F) → V3 F} (hw : niceV w x) :
    niceM (fun y => proj (w y)) x :=
  (niceM.const 1).sub (nice_nn hw)

variable [LinearOrder F] [IsStrictOrderedRing F] [City F]

omit [Laws F F] in
theorem nice_id : niceV (fun y => y) x := Cal.nice_proj

omit [Laws F F] in
theorem nice_tail (X : V4 F) : niceV tail X :=
  fun i => Cal.nice_proj i.succ

theorem nice_self_dot (v : V3 F) : nice (fun y => y ⬝ᵥ y) v :=
  nice_id.dot nice_id

theorem nice_factor (v : V3 F) : nice factor v :=
  (nice_const _).div ((nice_const _).add (nice_self_dot v)) (one_add_dot v).ne'

theorem nice_factor_tail (X : V4 F) : nice (fun Y => factor (tail Y)) X :=
  (nice_factor _).comp (nice_tail X)

theorem nice_g (X : V4 F) : niceM g X := by
  simp only [niceM, disk_g]
  exact nice_block (nice_const _) (niceV.const _) (niceV.const _)
    ((niceM.const _).smul ((nice_factor_tail X).pow 2))

theorem nice_z (X : V4 F) : nice z X :=
  (nice_factor_tail X).sub (nice_const 1)

theorem nice_shift (d0 : F) (ω : V3 F) (X : V4 F) : niceM (shift d0 ω) X := by
  have ht : niceM (fun Y => tilt d0 ω (tail Y)) X :=
    nice_block (nice_const _) (niceV.const _) (nice_spin (niceV.const ω) (nice_tail X)).neg
      (niceM.const _)
  exact (ht.transpose.mul (nice_g X)).mul ht

theorem nice_radius {v : V3 F} (hv : v ≠ 0) : nice radius v :=
  nice_rt (nice_self_dot _) (dot_ne hv)

theorem nice_unit {v : V3 F} (hv : v ≠ 0) : niceV unit v :=
  nice_id.smul ((nice_radius hv).inv (radius_pos hv).ne')

theorem nice_yOf {v : V3 F} (hv : v ≠ 0) : nice yOf v :=
  ((nice_const 2).mul ((nice_const 1).sub (nice_radius hv))).div
    ((nice_const 1).add (nice_radius hv)) (one_add_radius _).ne'

theorem nice_turn {v : V3 F} (hv : v ≠ 0) : niceM turn v :=
  (nice_nn (nice_unit hv)).add
    ((nice_project (nice_unit hv)).smul ((nice_radius hv).inv (radius_pos hv).ne'))

theorem nice_slide (δ : F) {v : V3 F} (hv : v ≠ 0) : niceV (slide δ) v :=
  nice_id.add ((nice_unit hv).smul (nice_const δ))

theorem nice_rad {X : V4 F} (hy : |X 0| < 2) :
    nice (fun Y => rad (Y 0)) X :=
  ((nice_const _).sub (nice_proj 0)).div ((nice_const _).add (nice_proj 0)) (two_add_pos hy).ne'

theorem nice_col (p : F) {X : V4 F} (hy : |X 0| < 2) (hv : tail X ≠ 0) :
    niceV (col p) X :=
  nice_put (((nice_const p).add ((nice_radius hv).comp (nice_tail X))).sub (nice_const 1))
    (((nice_unit hv).comp (nice_tail X)).smul (nice_rad hy))

theorem nice_invCol (p : F) {X : V4 F} (hx : tail X ≠ 0) :
    niceV (invCol p) X :=
  nice_put ((nice_yOf hx).comp (nice_tail X))
    (((nice_unit hx).comp (nice_tail X)).smul
      (((nice_const 1).add (nice_proj 0)).sub (nice_const p)))

/-! ## Derivatives -/

theorem D_self_dot (i : ι) (v : ι → F) :
    D i (fun y => y ⬝ᵥ y) v = 2 * v i := by
  simp only [dotProduct, D_sum (fun j => (nice_proj j).mul (nice_proj j)),
    D_mul (nice_proj _) (nice_proj _), D_proj]
  simp [Finset.sum_add_distrib, two_mul]

theorem D_radius {v : V3 F} (hv : v ≠ 0) (i : Fin 3) :
    D i radius v = unit v i := by
  have hr : 2 * radius v * D i radius v = 2 * v i := by
    simpa only [radius_sq, D_self_dot, Nat.cast_ofNat, Nat.reduceSub, pow_one]
      using (D_pow (nice_radius hv) 2 i).symm
  rw [mul_assoc] at hr
  exact (eq_inv_mul_iff_mul_eq₀ (radius_pos hv).ne').mpr (mul_left_cancel₀ two_ne_zero hr)

theorem D_unit {v : V3 F} (hv : v ≠ 0) (i j : Fin 3) :
    D i (fun y => unit y j) v = (radius v)⁻¹ * proj (unit v) j i := by
  rw [eq_inv_mul_iff_mul_eq₀ (radius_pos hv).ne', proj, Matrix.sub_apply, nn, vecMulVec_apply,
    mul_comm (unit v j), eq_sub_iff_add_eq', ← D_radius hv i]
  have he : (fun y : V3 F => radius y * unit y j) = (fun y => y j) :=
    funext fun y => congrFun (radius_smul_unit y) j
  rw [← D_mul (nice_radius hv) (nice_unit hv j), he, D_proj, Matrix.one_apply]
  simp only [eq_comm (a := i)]

theorem jac_unit {v : V3 F} (hv : v ≠ 0) :
    jacCal unit v = (radius v)⁻¹ • proj (unit v) := by
  ext j i
  exact D_unit hv i j

theorem D_tail_zero {X : V4 F} {f : V3 F → F} (hf : nice f (tail X)) :
    D 0 (fun Y => f (tail Y)) X = 0 := by
  rw [D_comp hf (nice_tail X)]
  simp [tail, D_proj, Ne.symm (Fin.succ_ne_zero _)]

theorem D_tail_succ {X : V4 F} {f : V3 F → F} (hf : nice f (tail X)) (i : Fin 3) :
    D i.succ (fun Y => f (tail Y)) X = D i f (tail X) := by
  rw [D_comp hf (nice_tail X)]
  simp [tail, D_proj]

theorem D_rad {X : V4 F} (hy : |X 0| < 2) (i : Fin 4) :
    D i (fun Y => rad (Y 0)) X = if i = 0 then slope (X 0) else 0 := by
  have hc : nice (fun _ => (2:F)) X := nice_const _
  have hp : nice (fun Y => Y 0) X := nice_proj 0
  simp only [rad, D_div (hc.sub hp) (hc.add hp) (two_add_pos hy).ne',
    D_sub hc hp, D_add hc hp, D_const, D_proj]
  split
  · rw [slope]
    congr 1
    ring
  · simp

theorem jac_col (p : F) {X : V4 F} (hy : |X 0| < 2) (hv : tail X ≠ 0) :
    jacCal (col p) X = jacCol X := by
  rw [jacCol, turn_eq, frame_splitM (dot_unit hv)]
  ext j i
  rw [jacCal, of_apply]
  cases j using Fin.cases
  · have r := nice_radius hv
    have hr := r.comp (nice_tail X)
    simp only [col, pt, put_zero, block_zero]
    rw [D_sub ((nice_const p).add hr) (nice_const 1), D_add (nice_const p) hr, D_const, D_const,
      zero_add, sub_zero]
    cases i using Fin.cases
    · exact D_tail_zero r
    · rw [D_tail_succ r, D_radius hv, put_succ]
  · rename_i j
    have u := nice_unit hv j
    simp only [col, pt, put_succ, block_succ, Pi.smul_apply, smul_eq_mul]
    rw [D_mul (nice_rad hy) (u.comp (nice_tail X)), D_rad hy]
    cases i using Fin.cases
    · rw [ite_eq_left rfl, D_tail_zero u, mul_zero, add_zero, put_zero]
    · rw [ite_eq_right (Fin.succ_ne_zero _), zero_mul, zero_add, D_tail_succ u, D_unit hv, put_succ]
      rfl

theorem jac_col_put {y : F} (hy : |y| < 2) {w : V3 F} (hw : w ⬝ᵥ w = 1) (t : F) :
    jacCal (col t) (put y w) = frame y w := by
  have hv : tail (put y w) ≠ 0 := by rw [tail_put]; exact ne_zero hw
  rw [jac_col _ hy hv, jacCol, put_zero, tail_put, unit_eq hw, turn_unit hw, border_one, mul_one]

theorem jac_slide (δ : F) {v : V3 F} (hv : v ≠ 0) :
    jacCal (slide δ) v = splitM (1 + δ * (radius v)⁻¹) (unit v) := by
  rw [splitM, add_smul, one_smul, ← add_assoc, nn_add_proj]
  ext j i
  have u := nice_unit hv j
  simp only [jacCal, of_apply, slide, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [D_add (nice_proj j) ((nice_const δ).mul u), D_const_mul _ u, D_unit hv,
    ← mul_assoc, D_proj, Matrix.add_apply, Matrix.one_apply]
  simp only [eq_comm (a := i), Matrix.smul_apply, smul_eq_mul]

theorem turn_slide {δ : F} {v : V3 F} (hv : v ≠ 0) (h : 0 < radius v + δ) :
    turn (slide δ v) * jacCal (slide δ) v = turn v := by
  have ha : (radius v + δ)⁻¹ * (1 + δ * (radius v)⁻¹) = (radius v)⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul₀ h.ne', add_mul, mul_inv_cancel₀ (radius_pos hv).ne']
  rw [turn_eq, turn_eq, radius_slide hv h, unit_slide hv h, jac_slide δ hv,
    splitM_mul (dot_unit hv), ha]

end Proof

theorem makeTheory : Theory where
  radius_nonneg := Proof.radius_nonneg
  radius_pos := Proof.radius_pos
  radius_sq := Proof.radius_sq
  radius_smul := Proof.radius_smul
  dot_unit := Proof.dot_unit
  radius_unit := Proof.radius_unit
  unit_smul := Proof.unit_smul
  radius_smul_unit := Proof.radius_smul_unit
  unit_eq := Proof.unit_eq
  co_pos := Proof.co_pos
  rad_pos := Proof.rad_pos
  rad_yOf := Proof.rad_yOf
  abs_yOf_lt := Proof.abs_yOf_lt
  yOf_pt := Proof.yOf_pt
  z_pt := Proof.z_pt
  col_put := Proof.col_put
  invCol_col := Proof.invCol_col
  col_invCol := Proof.col_invCol
  col_metric := Proof.col_metric
  tang_neg := Proof.tang_neg
  tilt_frame := Proof.tilt_frame
  col_shift := Proof.col_shift
  frame_invFrame := Proof.frame_invFrame
  invFrame_frame := Proof.invFrame_frame
  turn_unit := Proof.turn_unit
  turn_invTurn := Proof.turn_invTurn
  invTurn_turn := Proof.invTurn_turn
  det_border := Proof.det_border
  det_frame := Proof.det_frame
  det_turn := Proof.det_turn
  det_tilt := Proof.det_tilt
  det_wtilt := Proof.det_wtilt
  nice_radius := Proof.nice_radius
  nice_unit := Proof.nice_unit
  nice_turn := Proof.nice_turn
  nice_col := Proof.nice_col
  nice_invCol := Proof.nice_invCol
  nice_g := Proof.nice_g
  nice_z := Proof.nice_z
  nice_yOf := Proof.nice_yOf
  nice_shift := Proof.nice_shift
  D_radius := Proof.D_radius
  jac_unit := Proof.jac_unit
  jac_col := Proof.jac_col
  jac_col_put := Proof.jac_col_put
  det_jacCol_pos := Proof.det_jacCol_pos
  nice_slide := Proof.nice_slide
  radius_slide := Proof.radius_slide
  unit_slide := Proof.unit_slide
  col_slide := Proof.col_slide
  turn_slide := Proof.turn_slide

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Collar.makeTheory

end Collar
end

/-!
# II. The cylinder frame

Here we start the proof of `Hyp.API`. In stereographic coordinates, writing just
the spatial coordinate `x`, we have a conformal spatial metric
`f² dx²` (`f=2/(1+x²)`). For the cylinder frame we have chosen the
right-invariant convention on the sphere of unit quaternions. The resulting
spatial coframe can be written simply `f A dx` where

`C = (x × ·)`, `A = (1+C)(1-C)⁻¹`.

Here we exploit the Cayley transform formula and compute also the frame
connection and its transformation under rotations/reflections.
-/

section
namespace Hyp.Proof

open Matrix Collar Cal

/-! ## Linear algebra -/

section
variable {R : Type} [CommSemiring R] {ι κ : Type} [Fintype κ]

theorem outer_mulVec (u : ι → R) (v w : κ → R) :
    vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  rw [← transpose_vecMulVec, mulVec_transpose, vecMul_vecMulVec, dotProduct_comm]

theorem ext_bilinear [Fintype ι] {M N : Matrix ι κ R}
    (h : ∀ u v, u ⬝ᵥ M *ᵥ v = u ⬝ᵥ N *ᵥ v) : M = N := by
  classical
  refine ext_iff_mulVec.mpr fun v => ?_
  funext i
  simpa only [single_dotProduct, one_mul] using h (Pi.single i 1) v

theorem dot_transpose [Fintype ι] (u : κ → R) (M : Matrix ι κ R) (v : ι → R) :
    u ⬝ᵥ Mᵀ *ᵥ v = M *ᵥ u ⬝ᵥ v := by
  rw [dotProduct_mulVec, vecMul_transpose]

theorem dot_orth [DecidableEq κ] {A : Matrix κ κ R}
    (h : Aᵀ * A = 1) (u v : κ → R) :
    A *ᵥ u ⬝ᵥ A *ᵥ v = u ⬝ᵥ v := by
  rw [← dot_transpose, mulVec_mulVec, h, one_mulVec]

end

variable {F : Type} [Field F]

theorem spin_eq (u v : V3 F) : spin u v = u ⨯₃ v := by
  rw [cross_apply]
  funext i
  fin_cases i <;> rfl

theorem crossMat_eq (u : V3 F) :
    crossMat u = LinearMap.toMatrix' (crossProduct u) := by
  ext
  rw [LinearMap.toMatrix'_apply, crossMat, of_apply, spin_eq]

theorem C_mulVec (u v : V3 F) :
    crossMat u *ᵥ v = u ⨯₃ v := by
  rw [crossMat_eq, LinearMap.toMatrix'_mulVec]

theorem C_add (u v : V3 F) :
    crossMat (u + v) = crossMat u + crossMat v := by
  simp only [crossMat_eq, map_add]

theorem C_sub (u v : V3 F) :
    crossMat (u - v) = crossMat u - crossMat v := by
  simp only [crossMat_eq, map_sub]

theorem C_smul (r : F) (u : V3 F) : crossMat (r • u) = r • crossMat u := by
  simp only [crossMat_eq, map_smul]

theorem C_neg (u : V3 F) : crossMat (-u) = -crossMat u := by
  simp only [crossMat_eq, map_neg]

theorem C_transpose (u : V3 F) : (crossMat u)ᵀ = -crossMat u := by
  apply ext_bilinear
  intro v w
  rw [dot_transpose, neg_mulVec, C_mulVec, C_mulVec, cross_anticomm,
    triple_product_permutation, dotProduct_comm]

theorem C_cross (u v : V3 F) :
    crossMat (u ⨯₃ v) = vecMulVec v u - vecMulVec u v := by
  refine ext_iff_mulVec.mpr fun w => ?_
  rw [C_mulVec, cross_cross_eq_smul_sub_smul, sub_mulVec, outer_mulVec, outer_mulVec]

theorem C_mul (u v : V3 F) :
    crossMat u * crossMat v = vecMulVec v u - (u ⬝ᵥ v) • 1 := by
  refine ext_iff_mulVec.mpr fun w => ?_
  rw [← mulVec_mulVec, C_mulVec, C_mulVec, cross_cross_eq_smul_sub_smul',
    sub_mulVec, outer_mulVec, smul_mulVec, one_mulVec, dotProduct_comm v u]

theorem C_sq (u : V3 F) :
    crossMat u * crossMat u = nn u - (u ⬝ᵥ u) • 1 :=
  C_mul ..

theorem C_nn (u : V3 F) :
    crossMat u * nn u = 0 := by
  rw [nn, mul_vecMulVec, C_mulVec, cross_self]
  simp

theorem C_transform (R : M3 F) (u : V3 F) :
    Rᵀ * crossMat (R *ᵥ u) * R = R.det • crossMat u := by
  apply ext_bilinear
  intro v w
  rw [← mulVec_mulVec, ← mulVec_mulVec, dot_transpose, C_mulVec, smul_mulVec,
    C_mulVec, dotProduct_smul, triple_product_eq_det, triple_product_eq_det]
  have h : (![R *ᵥ v, R *ᵥ u, R *ᵥ w] : M3 F) = Matrix.of ![v,u,w] * Rᵀ := by
    ext i j
    change _ = (![v,u,w] i ᵥ* Rᵀ) j
    rw [vecMul_transpose]
    fin_cases i <;> rfl
  rw [h, det_mul, det_transpose, smul_eq_mul, mul_comm]
  rfl

theorem C_orth {R : M3 F} (h : Rᵀ * R = 1) (u : V3 F) :
    crossMat (R *ᵥ u) * R = R.det • (R * crossMat u) := by
  rw [← Matrix.mul_smul, ← C_transform, ← mul_assoc, ← mul_assoc,
    mul_eq_one_comm.mp h, one_mul]

/-! ## Cayley transform -/

/-- Cayley denominator. -/
def L (u : V3 F) : M3 F := 1 - crossMat u

theorem Lt (u : V3 F) : (L u)ᵀ = 1 + crossMat u := by
  rw [L, transpose_sub, transpose_one, C_transpose, sub_neg_eq_add]

theorem L_u (u : V3 F) : L u *ᵥ u = u := by
  rw [L, sub_mulVec, one_mulVec, C_mulVec, cross_self, sub_zero]

theorem Lt_u (u : V3 F) : (L u)ᵀ *ᵥ u = u := by
  rw [Lt, add_mulVec, one_mulVec, C_mulVec, cross_self, add_zero]

theorem L_comm (u : V3 F) : L u * (L u)ᵀ = (L u)ᵀ * L u := by
  rw [Lt, L, sub_mul, one_mul, mul_add, mul_one, mul_sub, mul_one,
    add_mul, one_mul]

theorem det_L (u : V3 F) : (L u).det = 1 + u ⬝ᵥ u := by
  rw [L, det_fin_three]
  simp [crossMat, spin, dotProduct, Fin.sum_univ_three, Pi.single_apply]
  ring

/-- Spatial scale at a point. -/
abbrev f (x : V4 F) : F := factor (tail x)

variable [LinearOrder F] [IsStrictOrderedRing F]

theorem factor_pos (u : V3 F) : 0 < factor u := Collar.Proof.factor_pos u

theorem f_pos (x : V4 F) : 0 < f x := factor_pos _

theorem factor_cancel (u : V3 F) : factor u * (1 + u ⬝ᵥ u) = 2 :=
  div_mul_cancel₀ _ (Collar.Proof.one_add_dot u).ne'

theorem L_unit (u : V3 F) : IsUnit (L u) :=
  (isUnit_iff_isUnit_det _).mpr (by
    rw [det_L]
    exact isUnit_iff_ne_zero.mpr (Collar.Proof.one_add_dot u).ne')

theorem L_plus (x : V4 F) :
    L (tail x) * (axes x + 1) = (2 : F) • 1 := by
  have ha : axes x + 1 = factor (tail x) • ((L (tail x))ᵀ + nn (tail x)) := by
    rw [axes, Lt, add_assoc (1 : M3 F), add_comm (crossMat _),
      smul_add _ (1 : M3 F),
      z, sub_smul, one_smul, add_right_comm, sub_add_cancel]
  rw [ha, Matrix.mul_smul]
  have hb (u : V3 F) : L u * ((L u)ᵀ + nn u) = (1 + u ⬝ᵥ u) • 1 := by
    rw [Lt, L, sub_mul, one_mul, mul_add, C_nn, add_zero,
      mul_add, mul_one, C_sq, add_smul, one_smul]
    abel
  rw [hb, smul_smul, factor_cancel]

theorem L_axes (x : V4 F) :
    L (tail x) * axes x = (L (tail x))ᵀ := by
  have h := L_plus x
  rw [mul_add, mul_one] at h
  rw [eq_sub_iff_add_eq.mpr h, Lt, L, two_smul]
  abel

theorem axes_L (x : V4 F) :
    axes x * L (tail x) = (L (tail x))ᵀ := by
  apply (L_unit (tail x)).mul_left_cancel
  rw [← mul_assoc, L_axes, L_comm]

theorem plus_L (x : V4 F) :
    (axes x + 1) * L (tail x) = (2 : F) • 1 := by
  rw [add_mul, one_mul, axes_L, ← L_plus x, mul_add, mul_one, L_axes]

theorem axes_t_mul (x : V4 F) : (axes x)ᵀ * axes x = 1 := by
  apply (L_unit (tail x)).mul_right_cancel
  rw [mul_assoc, axes_L, ← transpose_mul, L_axes, transpose_transpose, one_mul]

theorem axes_mul_t (x : V4 F) : axes x * (axes x)ᵀ = 1 :=
  mul_eq_one_comm.mp (axes_t_mul x)

theorem axes_det (x : V4 F) : (axes x).det = 1 := by
  apply ((isUnit_iff_isUnit_det _).mp (L_unit (tail x))).mul_left_cancel
  rw [← det_mul, L_axes, det_transpose, mul_one]

theorem axes_tail (x : V4 F) : axes x *ᵥ tail x = tail x := by
  apply mulVec_injective_iff_isUnit.mpr (L_unit (tail x))
  rw [mulVec_mulVec, L_axes, Lt_u, L_u]

theorem C_axes (x : V4 F) (u : V3 F) :
    crossMat (axes x *ᵥ u) * axes x = axes x * crossMat u := by
  rw [C_orth (axes_t_mul x), axes_det, one_smul]

/-! ## Frame algebra -/

theorem co_frame (x : V4 F) : coframe x * frame x = 1 := by
  rw [coframe, frame, border_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_inv_cancel₀ (f_pos x).ne', one_smul, axes_mul_t, border_one]

theorem frame_co (x : V4 F) : frame x * coframe x = 1 :=
  mul_eq_one_comm.mp (co_frame x)

theorem det_coframe (x : V4 F) : (coframe x).det = factor (tail x)^3 := by
  rw [coframe, Collar.Proof.det_border, det_smul, axes_det, mul_one, Fintype.card_fin]

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem eta4_block : (η4 : M4 F) = block (-1) 0 0 1 := by
  ext i j
  rw [η4, diagonal_apply]
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [block_succ, put_succ, Ne.symm (Fin.succ_ne_zero _), Matrix.one_apply]

theorem co_metric (x : V4 F) : (coframe x)ᵀ * η4 * coframe x = g x := by
  rw [coframe, eta4_block, border_transpose, Collar.Proof.border_mul_block, mulVec_zero,
    mul_one, Collar.Proof.block_mul_border, zero_vecMul, transpose_smul, Matrix.smul_mul,
    Matrix.mul_smul, axes_t_mul, smul_smul, Collar.Proof.disk_g, sq]

theorem frame_metric (x : V4 F) : (frame x)ᵀ * g x * frame x = η4 := by
  rw [← co_metric, ← mul_assoc, ← mul_assoc, ← transpose_mul, co_frame,
    transpose_one, one_mul, mul_assoc, co_frame, mul_one]

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem det_g (x : V4 F) : (g x).det = -(f x)^6 := by
  rw [Collar.Proof.disk_g, Collar.Proof.det_block_low, det_smul, det_one, mul_one,
    Fintype.card_fin, ← pow_mul, neg_one_mul]

theorem g_unit (x : V4 F) : IsUnit (g x).det :=
  isUnit_iff_ne_zero.mpr <| by rw [det_g]; exact neg_ne_zero.mpr (pow_ne_zero _ (f_pos x).ne')

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem g_symm (x : V4 F) : (g x).IsSymm :=
  isSymm_diagonal _

theorem spatial_sq (x : V4 F) : spatial x ⬝ᵥ spatial x + z x ^ 2 = 1 := by
  rw [spatial, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, z]
  have h := factor_cancel (tail x)
  rw [mul_add, mul_one] at h
  rw [eq_sub_iff_add_eq'.mpr h]
  ring

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem g_vsharp (x : V4 F) : g x *ᵥ vsharp x = v x := by
  rw [Collar.Proof.disk_g, vsharp, block_mulVec, mul_zero, zero_dotProduct, add_zero,
    zero_smul, zero_add, smul_mulVec, one_mulVec, smul_neg, ← neg_smul]
  rfl

theorem v_sharp (x : V4 F) : (g x)⁻¹ *ᵥ v x = vsharp x := by
  rw [← g_vsharp, mulVec_mulVec, nonsing_inv_mul _ (g_unit x), one_mulVec]

theorem v_sq (x : V4 F) : v x ⬝ᵥ vsharp x = 1 - z x ^ 2 := by
  rw [← eq_sub_iff_add_eq.mpr (spatial_sq x), v, vsharp, dot_put, mul_zero, zero_add,
    smul_dotProduct, dotProduct_neg, neg_smul_neg, spatial, smul_dotProduct, dotProduct_smul,
    smul_smul, sq]

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem border_vec (R : M3 F) (a : F) (x : V3 F) :
    border R *ᵥ put a x = put a (R *ᵥ x) := by
  rw [border, block_mulVec, one_mul, zero_dotProduct, add_zero, smul_zero, zero_add]

theorem v_frame (x : V4 F) : v x ᵥ* frame x = put 0 (-spatial x) := by
  rw [← mulVec_transpose, frame, border_transpose, transpose_smul, transpose_transpose,
    v, border_vec, smul_mulVec, mulVec_smul, axes_tail, smul_smul, mul_neg,
    sq, inv_mul_cancel_left₀ (f_pos x).ne', neg_smul]
  rfl

/-! ## Orthogonal transformations -/

section
omit [LinearOrder F] [IsStrictOrderedRing F]

variable {R : M3 F} (hR : Rᵀ * R = 1)
include hR

theorem factor_transform (τ : F) (x : V4 F) :
    factor (tail (transform τ R x)) = factor (tail x) := by
  rw [factor, transform, tail_put, dot_orth hR]; rfl

theorem z_transform (τ : F) (x : V4 F) : z (transform τ R x) = z x := by
  rw [z, factor_transform hR]; rfl

theorem v_transform (τ : F) (x : V4 F) :
    v (transform τ R x) = border R *ᵥ v x := by
  rw [v, factor_transform hR, v, border_vec, mulVec_smul, transform, tail_put]

theorem g_transform (τ : F) (x : V4 F) :
    (border R)ᵀ * g (transform τ R x) * border R = g x := by
  rw [Collar.Proof.disk_g, factor_transform hR, border_transpose,
    Collar.Proof.border_mul_block, Collar.Proof.block_mul_border,
    mulVec_zero, zero_vecMul, Matrix.mul_smul, mul_one, Matrix.smul_mul, hR]
  exact (Collar.Proof.disk_g _).symm

theorem spatial_transform (τ : F) (x : V4 F) :
    spatial (transform τ R x) = R *ᵥ spatial x := by
  rw [spatial, factor_transform hR, spatial, mulVec_smul, transform, tail_put]

end

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem frameRot_τ (R : M3 F) (τ : F) (x : V4 F) :
    frameRot R x = coframe (transform τ R x) * border R * frame x := by
  simp only [frameRot, coframe, axes, z, transform, tail_put]

theorem frame_transform (R : M3 F) (τ : F) (x : V4 F) :
    frame (transform τ R x) * frameRot R x = border R * frame x := by
  rw [frameRot_τ _ τ, ← mul_assoc, ← mul_assoc, frame_co, one_mul]

theorem co_transform (R : M3 F) (τ : F) (x : V4 F) :
    coframe (transform τ R x) * border R = frameRot R x * coframe x := by
  rw [frameRot_τ _ τ, mul_assoc (_ * border R), frame_co, mul_one]

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem orth_mul {A B : M3 F} (ha : Aᵀ * A = 1) (hb : Bᵀ * B = 1) :
    (A * B)ᵀ * (A * B) = 1 := by
  rw [transpose_mul, mul_assoc, ← mul_assoc Aᵀ, ha, one_mul, hb]

section
variable {R : M3 F} (hR : Rᵀ * R = 1)
include hR

theorem frameRot_eq (τ : F) (x : V4 F) :
    frameRot R x = border (axes (transform τ R x) * R * (axes x)ᵀ) := by
  rw [frameRot_τ _ τ, coframe, frame, border_mul, border_mul, factor_transform hR,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_inv_cancel₀ (f_pos x).ne', one_smul]

theorem frameRot_orth (x : V4 F) : (frameRot R x)ᵀ * frameRot R x = 1 := by
  have a : ((axes x)ᵀ)ᵀ * (axes x)ᵀ = 1 := by rw [transpose_transpose, axes_mul_t]
  rw [frameRot_eq hR 0, border_transpose, border_mul,
    orth_mul (orth_mul (axes_t_mul _) hR) a, border_one]

theorem det_frameRot (x : V4 F) : (frameRot R x).det = R.det := by
  rw [frameRot_eq hR 0, Collar.Proof.det_border, det_mul, det_mul,
    det_transpose, axes_det, axes_det, one_mul, mul_one]

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem axes_transform (τ : F) (x : V4 F) :
    axes (transform τ R x) * R =
      R * (z x • 1 + f x • (nn (tail x) + R.det • crossMat (tail x))) := by
  have hnn (u : V3 F) : nn (R *ᵥ u) * R = R * nn u := by
    rw [nn, nn, vecMulVec_mul, mul_vecMulVec, ← mulVec_transpose, mulVec_mulVec, hR, one_mulVec]
  rw [axes, z_transform hR, factor_transform hR, transform, tail_put]
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, hnn, C_orth hR,
    mul_one, one_mul, f]

theorem frameRot_rot (hd : R.det = 1) (x : V4 F) : frameRot R x = border R := by
  rw [frameRot_eq hR 0, axes_transform hR, hd, one_smul]
  change border (R * axes x * _) = _
  rw [mul_assoc, axes_mul_t, mul_one]

theorem frameRot_rev (hd : R.det = -1) (x : V4 F) :
    frameRot R x = border (R * ((axes x)ᵀ * (axes x)ᵀ)) := by
  rw [frameRot_eq hR 0, axes_transform hR, hd, neg_one_smul, mul_assoc]
  simp only [axes, transpose_add, transpose_smul, transpose_one,
    Collar.Proof.nn_transpose, C_transpose, f]

end

end Hyp.Proof
end

namespace Hyp.Proof

open Matrix Collar Cal Ext.EE.Spot

/-! ## Block algebra -/

variable {F : Type} [Field F]

/-- Spatial matrix with zero time components. -/
def hor (A : M3 F) : M4 F := block 0 0 0 A

theorem hor_add (A B : M3 F) : hor (A + B) = hor A + hor B := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [hor, block_succ, put_succ]

theorem hor_smul (r : F) (A : M3 F) : hor (r • A) = r • hor A := by
  rw [hor, hor, Collar.Proof.smul_block, mul_zero, smul_zero]

theorem hor_neg (A : M3 F) : hor (-A) = -hor A := by
  simpa only [neg_one_smul] using hor_smul (-1) A

theorem hor_transpose (A : M3 F) : (hor A)ᵀ = hor Aᵀ := block_transpose ..

theorem hor_border (A B : M3 F) : hor A * border B = hor (A * B) := by
  rw [hor, Collar.Proof.block_mul_border, zero_vecMul]; rfl

theorem border_hor (A B : M3 F) : border A * hor B = hor (A * B) := by
  rw [hor, Collar.Proof.border_mul_block, mulVec_zero]; rfl

theorem block_hor (a : F) (A B : M3 F) : block a 0 0 A * hor B = hor (A * B) := by
  rw [hor, Collar.Proof.diag_mul_block, mul_zero, smul_zero, mulVec_zero]; rfl

theorem block_vec (a : F) (A : M3 F) (u : V4 F) :
    block a 0 0 A *ᵥ u = put (a * u 0) (A *ᵥ tail u) := by
  rw [← put_tail u, block_mulVec, put_zero, tail_put, zero_dotProduct, add_zero,
    smul_zero, zero_add]

theorem hor_vec (A : M3 F) (u : V4 F) :
    hor A *ᵥ u = put 0 (A *ᵥ tail u) := by
  rw [hor, block_vec, zero_mul]

/-- Spatial part of a coordinate vector. -/
def b (i : Fin 4) : V3 F := tail (Pi.single i 1)

theorem hor_col (A : M3 F) (i : Fin 4) :
    (hor A).col i = put 0 (A *ᵥ b i) := by
  rw [← mulVec_single_one, hor_vec]; rfl

theorem border_col (A : M3 F) (i : Fin 4) :
    (border A).col i = put ((Pi.single i 1 : V4 F) 0) (A *ᵥ b i) := by
  rw [border, ← mulVec_single_one, block_vec, one_mul]; rfl

theorem put_dot (a : F) (x : V3 F) (v : V4 F) :
    put a x ⬝ᵥ v = a * v 0 + x ⬝ᵥ tail v := by
  rw [← put_tail v, dot_put, put_zero, tail_put]

theorem put_eval (x : V3 F) (i : Fin 4) :
    put 0 x i = x ⬝ᵥ b i := by
  have h := put_dot 0 x (Pi.single i 1)
  rwa [dotProduct_single, mul_one, zero_mul, zero_add] at h

theorem h_eq (x : V4 F) : h x = hor ((f x)^2 • 1) := by
  rw [h, Collar.Proof.disk_g, hor]
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [block_succ, put_succ, single, Ne.symm (Fin.succ_ne_zero _), f]

theorem g_hor (x : V4 F) (A : M3 F) :
    g x * hor A = hor (f x ^ 2 • A) := by
  rw [Collar.Proof.disk_g, block_hor, Matrix.smul_mul, one_mul]

theorem h_symm (x : V4 F) : (h x).IsSymm := by
  rw [h_eq, Matrix.IsSymm, hor_transpose, transpose_smul, transpose_one]

theorem h_apply (x : V4 F) (i j : Fin 4) :
    h x i j = f x ^ 2 * (b i ⬝ᵥ b j) := by
  change (h x).col j i = _
  rw [h_eq, hor_col, put_eval, smul_mulVec, one_mulVec, smul_dotProduct,
    smul_eq_mul, dotProduct_comm]

/-! ## Spatial Christoffels: algebraic part -/

/-- Spatial gradient of log f. -/
def p (x : V4 F) : V3 F := - spatial x

theorem v_apply (x : V4 F) (i : Fin 4) : v x i = f x * (p x ⬝ᵥ b i) := by
  rw [v, put_eval, smul_dotProduct, smul_eq_mul, p, spatial, neg_dotProduct,
    smul_dotProduct, smul_eq_mul, mul_neg, neg_mul, sq, mul_assoc]

def Christ (x : V4 F) (u : V3 F) : M3 F :=
  (p x ⬝ᵥ u) • 1 + crossMat (p x ⨯₃ u)

theorem Christ_vec (x : V4 F) (u w : V3 F) :
    Christ x u *ᵥ w =
    (p x ⬝ᵥ u) • w + (p x ⬝ᵥ w) • u - (u ⬝ᵥ w) • p x := by
  rw [Christ, add_mulVec, smul_mulVec, one_mulVec, C_mulVec, cross_cross_eq_smul_sub_smul,
    add_sub_assoc]

theorem g_Christ (x : V4 F) (a i j : Fin 4) :
    (g x * hor (Christ x (b i))) a j =
    (p x ⬝ᵥ b i) * h x j a + (p x ⬝ᵥ b j) * h x i a - (p x ⬝ᵥ b a) * h x i j := by
  rw [g_hor]
  change (hor _).col j a = _
  rw [hor_col, put_eval, smul_mulVec, Christ_vec]
  simp only [smul_dotProduct, sub_dotProduct, add_dotProduct, smul_eq_mul, h_apply]
  ring

theorem Christ_split (x : V4 F) (u : V3 F) :
    Christ x u = (p x ⬝ᵥ u) • 1 + (f x • crossMat (L (tail x) *ᵥ u) -
      f x • crossMat u) := by
  rw [L, sub_mulVec, one_mulVec, C_mulVec, ← smul_sub, ← C_sub,
    sub_right_comm, sub_self, zero_sub, ← C_smul, Christ, p, spatial,
    smul_neg]
  simp only [map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply]

/-! ## Differentiation -/

variable [Streets F] [Spots F F] [Laws F F]

theorem nice_border {A : V4 F → M3 F} {x : V4 F} (hA : niceM A x) :
    niceM (fun y => border (A y)) x :=
  Collar.Proof.nice_block (nice_const _) (niceV.const _) (niceV.const _) hA

theorem dm_block_diag (a : F) (A : V4 F → M3 F) (x : V4 F) (i : Fin 4) :
    dm (fun y => block a 0 0 (A y)) x i = hor (dm A x i) := by
  ext j k
  cases j using Fin.cases <;> cases k using Fin.cases <;>
    simp only [dm_apply, hor, block_zero, block_succ, put_zero, put_succ,
      Pi.zero_apply, D_const]

theorem dm_border (A : V4 F → M3 F) (x : V4 F) (i : Fin 4) :
    dm (fun y => border (A y)) x i = hor (dm A x i) :=
  dm_block_diag 1 A x i

theorem nice_C {u : V4 F → V3 F} {x : V4 F} (hu : niceV u x) :
    niceM (fun y => crossMat (u y)) x :=
  fun i j => Collar.Proof.nice_spin hu (niceV.const (Pi.single j 1)) i

theorem dm_C {u : V4 F → V3 F} {x : V4 F} (hu : niceV u x) (i : Fin 4) :
    dm (fun y => crossMat (u y)) x i = crossMat (dv u x i) := by
  ext j k
  simp only [dm_apply, crossMat, of_apply, spin, dv_apply]
  split_ifs <;>
    simp only [D_sub ((hu _).mul (nice_const _)) ((hu _).mul (nice_const _)),
      D_mul (hu _) (nice_const _), D_const, mul_zero, add_zero]

variable [LinearOrder F] [IsStrictOrderedRing F] [City F]

theorem nice_f (x : V4 F) : nice f x := Collar.Proof.nice_factor_tail x

theorem nice_spatial (x : V4 F) : niceV spatial x :=
  (Collar.Proof.nice_tail x).smul (nice_f x)

theorem nice_v (x : V4 F) : niceV v x :=
  Collar.Proof.nice_put (nice_const _) ((Collar.Proof.nice_tail x).smul ((nice_f x).pow 2).neg)

theorem nice_vsharp (x : V4 F) : niceV vsharp x :=
  Collar.Proof.nice_put (nice_const _) (Collar.Proof.nice_tail x).neg

theorem nice_axes (x : V4 F) : niceM axes x :=
  ((niceM.const _).smul (Collar.Proof.nice_z x)).add
    (((Collar.Proof.nice_nn (Collar.Proof.nice_tail x)).add
      (nice_C (Collar.Proof.nice_tail x))).smul (nice_f x))

theorem nice_frame (x : V4 F) : niceM frame x :=
  nice_border ((nice_axes x).transpose.smul ((nice_f x).inv (f_pos x).ne'))

theorem nice_coframe (x : V4 F) : niceM coframe x :=
  nice_border ((nice_axes x).smul (nice_f x))

theorem nice_transform (τ : F) (R : M3 F) (x : V4 F) : niceV (transform τ R) x :=
  Collar.Proof.nice_put ((nice_proj 0).add (nice_const τ))
    ((niceM.const R).mulVec (Collar.Proof.nice_tail x))

theorem nice_frameRot (R : M3 F) (x : V4 F) : niceM (frameRot R) x :=
  (((nice_coframe _).comp (nice_transform 0 R x)).mul (niceM.const _)).mul (nice_frame x)

omit [Laws F F] in
theorem dv_tail (x : V4 F) (i : Fin 4) : dv tail x i = b i := by
  funext j
  rw [dv_apply, b]
  simp only [tail, D_proj, Pi.single_apply, eq_comm (a := i)]

theorem jac_transform (τ : F) (R : M3 F) (x : V4 F) :
    Jac (transform τ R) x = border R := by
  ext j i
  change D i (fun y => transform τ R y j) x = (border R).col i j
  rw [border_col]
  cases j using Fin.cases
  · simp only [transform, put_zero]
    rw [D_add (nice_proj 0) (nice_const τ), D_proj, D_const, add_zero]
    simp only [Pi.single_apply, eq_comm (a := i)]
  · rename_i j
    simp only [transform, put_succ]
    change dv (fun y => R *ᵥ tail y) x i j = _
    rw [dv_mulVec (niceM.const R) (Collar.Proof.nice_tail x), dv_tail, dm_const,
      Pi.zero_apply, zero_mulVec, zero_add]

theorem D_f (x : V4 F) (i : Fin 4) : D i f x = v x i := by
  have ht := Collar.Proof.nice_tail x
  have hc (a : F) : nice (fun _ => a) x := nice_const _
  change D i (fun y => 2 / (1 + tail y ⬝ᵥ tail y)) x = _
  rw [D_div (hc 2) ((hc 1).add (ht.dot ht)) (Collar.Proof.one_add_dot _).ne',
    D_add (hc 1) (ht.dot ht), D_dotProduct ht ht, D_const, D_const,
    dv_tail, dotProduct_comm (b i), v, put_eval, smul_dotProduct,
    smul_eq_mul, factor, div_pow]
  ring

theorem D_z (x : V4 F) (i : Fin 4) : D i z x = v x i := by
  change D i (fun y => f y - 1) x = _
  rw [D_sub (nice_f x) (nice_const 1), D_const, sub_zero, D_f]

theorem dm_g (x : V4 F) (i : Fin 4) :
    dm g x i = (2 * (p x ⬝ᵥ b i)) • h x := by
  have hg : g = fun y : V4 F => block (-1) 0 0 (f y ^ 2 • 1) :=
    funext Collar.Proof.disk_g
  have hf := nice_f x
  rw [hg, dm_block_diag, dm_smul (hf.pow _) (niceM.const _), dm_const,
    Pi.zero_apply, smul_zero, add_zero, D_pow hf, Nat.cast_ofNat, D_f, v_apply, h_eq,
    ← hor_smul, smul_smul]
  rw [show (2:ℕ)-1 = 1 from rfl, pow_one,
    show 2 * f x * (f x * (p x ⬝ᵥ b i)) = 2 * (p x ⬝ᵥ b i) * f x ^ 2 by ring]

/-- Differentiate `L * (A + I) = 2I`. -/
theorem L_dm_axes (x : V4 F) (i : Fin 4) :
    L (tail x) * dm axes x i = crossMat (b i) * (axes x + 1) := by
  have hx := Collar.Proof.nice_tail x
  have hL : niceM (fun y => L (tail y)) x := (niceM.const _).sub (nice_C hx)
  have hd : dm (fun y => L (tail y)) x i = -crossMat (b i) := by
    simp only [L]
    rw [dm_sub (niceM.const _) (nice_C hx), dm_const, zero_sub,
      Pi.neg_apply, dm_C hx, dv_tail]
  have h := dm_mul hL ((nice_axes x).add (niceM.const 1)) i
  simp only [L_plus, dm_const, Pi.zero_apply, hd,
    dm_add (nice_axes x) (niceM.const 1), add_zero] at h
  rw [neg_mul] at h
  exact (neg_add_eq_zero.mp h.symm).symm

theorem dm_axes (x : V4 F) (i : Fin 4) :
    dm axes x i = f x • (axes x * crossMat (L (tail x) *ᵥ b i)) := by
  -- Multiply both sides on both sides by L to reveal the triple-product identity.
  apply (L_unit (tail x)).mul_left_cancel
  apply (L_unit (tail x)).mul_right_cancel
  rw [L_dm_axes, mul_assoc, plus_L, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul,
    Matrix.smul_mul, ← mul_assoc (L _), L_axes, C_transform, det_L, smul_smul,
    f, factor_cancel]

/-! ## Negative parity derivative -/

omit [Streets F] [Spots F F] [Laws F F] [City F] in
theorem dt_mul_left (x : V4 F) (u : V3 F) :
    (axes x)ᵀ * crossMat (axes x *ᵥ u) = crossMat u * (axes x)ᵀ := by
  rw [← mul_one ((axes x)ᵀ * _), ← axes_mul_t x, ← mul_assoc,
    mul_assoc (axes x)ᵀ, C_axes, ← mul_assoc, axes_t_mul, one_mul]

theorem d_axes_t (x : V4 F) (i : Fin 4) :
    dm (fun y => (axes y)ᵀ) x i =
      (-f x) • (crossMat (L (tail x) *ᵥ b i) * (axes x)ᵀ) := by
  rw [dm_transpose, dm_axes, transpose_smul, transpose_mul, C_transpose,
    neg_mul, smul_neg, neg_smul]

theorem d_axes_t' (x : V4 F) (i : Fin 4) :
    dm (fun y => (axes y)ᵀ) x i =
      (-f x) • ((axes x)ᵀ * crossMat ((L (tail x))ᵀ *ᵥ b i)) := by
  rw [d_axes_t, ← dt_mul_left, mulVec_mulVec, axes_L]

theorem d_square (x : V4 F) (i : Fin 4) :
    dm (fun y => (axes y)ᵀ * (axes y)ᵀ) x i =
      (2:F) • ((axes x)ᵀ * (axes x)ᵀ * -crossMat (f x • (axes x *ᵥ b i))) := by
  have h : (L (tail x))ᵀ *ᵥ b i + L (tail x) *ᵥ b i = (2:F) • b i := by
    rw [Lt, L, add_mulVec, sub_mulVec, one_mulVec, two_smul]
    abel
  have hA := (nice_axes x).transpose
  rw [dm_mul hA hA]
  conv_lhs => lhs; rw [d_axes_t']
  rw [d_axes_t, Matrix.smul_mul, Matrix.mul_smul, ← smul_add,
    mul_assoc, ← mul_add, ← add_mul, ← C_add, h, C_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_comm (-f x), ← dt_mul_left, ← mul_assoc,
    C_smul, mul_neg, Matrix.mul_smul, neg_smul]

omit [Streets F] [Spots F F] [Laws F F] [City F]
    [LinearOrder F] [IsStrictOrderedRing F] in
theorem gamma_col (x : V4 F) (i : Fin 4) :
    gamma ((coframe x).col i) = hor (-crossMat (f x • (axes x *ᵥ b i))) := by
  rw [coframe, border_col, smul_mulVec, gamma, tail_put]
  rfl

theorem dm_frameRot {R : M3 F} (h : Rᵀ * R = 1) (x : V4 F) (i : Fin 4) :
    dm (frameRot R) x i =
      (1 - R.det) • (frameRot R x * gamma ((coframe x).col i)) := by
  have hd : R.det ^ 2 = 1 := by
    rw [sq]
    simpa only [det_mul, det_transpose, det_one] using congrArg Matrix.det h
  rcases sq_eq_one_iff.mp hd with hd | hd
  · rw [funext (frameRot_rot h hd), hd, sub_self, zero_smul, dm_const, Pi.zero_apply]
  · have ht := (nice_axes x).transpose
    rw [funext (frameRot_rev h hd), hd, sub_neg_eq_add, one_add_one_eq_two,
      dm_border, dm_mul (niceM.const _) (ht.mul ht), dm_const, Pi.zero_apply,
      zero_mul, zero_add, d_square, Matrix.mul_smul, ← mul_assoc R,
      hor_smul, gamma_col, border_hor]

/-! ## Frame connection -/

theorem co_Christ (x : V4 F) (i : Fin 4) :
    dm coframe x i + gamma ((coframe x).col i) * coframe x =
      coframe x * hor (Christ x (b i)) := by
  have hco : coframe = fun y : V4 F => border (f y • axes y) := rfl
  rw [gamma_col, hco, dm_border, dm_smul (nice_f x) (nice_axes x), D_f, v_apply,
    dm_axes, hor_border, border_hor, ← hor_add]
  apply congrArg hor
  rw [C_smul, neg_mul, Matrix.mul_smul, Matrix.smul_mul, C_axes,
    Matrix.smul_mul, ← smul_smul, ← smul_add, ← smul_neg, ← smul_add]
  apply congrArg (f x • ·)
  rw [Christ_split, mul_add, Matrix.mul_smul, mul_one, mul_sub, Matrix.mul_smul,
    Matrix.mul_smul, add_assoc, ← sub_eq_add_neg]

theorem isMetric_g (x : V4 F) : IsMetricAt g x where
  nice := Collar.Proof.nice_g x
  eventually_isSymm := Filter.Eventually.of_forall g_symm
  det_ne := (g_unit x).ne_zero

theorem isMetric_G {x : V4 F} (hz : z x ≠ 0) : IsMetricAt G x where
  nice := (Collar.Proof.nice_g x).smul (((Collar.Proof.nice_z x).pow 2).inv (pow_ne_zero _ hz))
  eventually_isSymm := Filter.Eventually.of_forall fun y => (g_symm y).smul _
  det_ne := by
    rw [G, det_smul]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (pow_ne_zero _ hz))) (g_unit x).ne_zero

theorem D_z_inv {x : V4 F} (hz : z x ≠ 0) (i : Fin 4) :
    D i (fun y => (z y)⁻¹) x = -(z x)⁻¹ * (z x)⁻¹ * v x i := by
  rw [D_inv (Collar.Proof.nice_z x) hz, D_z, div_eq_mul_inv, ← inv_pow]
  ring

theorem dm_G {x : V4 F} (hz : z x ≠ 0) (i : Fin 4) :
    dm G x i = (z x ^ 2)⁻¹ •
      (dm g x i - (2 * (z x)⁻¹ * v x i) • g x) := by
  have hG : G = fun y : V4 F => (z y)⁻¹ ^ 2 • g y := by
    funext y; rw [G, inv_pow]
  have hn := (Collar.Proof.nice_z x).inv hz
  rw [hG, dm_smul (hn.pow _) (Collar.Proof.nice_g x), D_pow hn, D_z_inv hz]
  have aux (a b : F) :
      2 * a^(2-1) * (-a * a * b) = -(a^2 * (2 * a * b)) := by ring
  rw [Nat.cast_ofNat, aux, neg_smul, ← inv_pow, smul_sub, smul_smul, sub_eq_add_neg, add_comm]

variable [Algebra ℚ F]

omit [Laws F F] [LinearOrder F] [IsStrictOrderedRing F] [City F] in
theorem low {k : V4 F → M4 F} {x : V4 F} (hk : IsMetricAt k x) (a i j : Fin 4) :
    2 * (k x * christMat k x i) a j =
      dm k x i j a + dm k x j i a - dm k x a i j := by
  let B : M4 F := Matrix.of fun b c => dm k x i c b + dm k x c i b - dm k x b i c
  have h : christMat k x i = (Ext.EE.half : F) • ((k x)⁻¹ * B) := by
    ext r s
    rw [Matrix.smul_apply, Matrix.mul_apply]
    rfl
  have two : 2 * (Ext.EE.half : F) = 1 := by
    simpa only [map_mul, map_ofNat, map_one, Ext.EE.half]
      using congrArg (algebraMap ℚ F) (mul_inv_cancel₀ (two_ne_zero' ℚ))
  rw [h, Matrix.mul_smul, ← Matrix.mul_assoc, mul_nonsing_inv _ hk.det_ne.isUnit, one_mul,
    Matrix.smul_apply, smul_eq_mul, ← mul_assoc, two, one_mul]
  rfl

theorem christ_g (x : V4 F) (i : Fin 4) :
    christMat g x i = hor (Christ x (b i)) := by
  apply ((isUnit_iff_isUnit_det _).mpr (g_unit x)).mul_left_cancel
  ext a j
  apply mul_left_cancel₀ (two_ne_zero' F)
  rw [low (isMetric_g x), g_Christ]
  simp only [dm_g, Matrix.smul_apply, smul_eq_mul]
  ring

theorem christ_g_time (x : V4 F) (i j : Fin 4) :
    christ g x 0 i j = 0 := by
  change (christMat g x i).col j 0 = _
  rw [christ_g, hor_col, put_zero]

theorem co_conn (x : V4 F) (i : Fin 4) :
    dm coframe x i + gamma ((coframe x).col i) * coframe x =
      coframe x * christMat g x i := by
  rw [christ_g]
  exact co_Christ ..

theorem frame_conn (x : V4 F) (i : Fin 4) :
    dm frame x i + christMat g x i * frame x =
      frame x * gamma ((coframe x).col i) := by
  have h := dm_mul (nice_frame x) (nice_coframe x) i
  have hco : (fun y : V4 F => frame y * coframe y) = (fun _ => 1) := funext frame_co
  rw [hco, dm_const, Pi.zero_apply, eq_sub_iff_add_eq.mpr (co_conn x i),
    mul_sub, ← mul_assoc, frame_co, one_mul] at h
  have e := congrArg (· * frame x) h
  simp only [add_mul, sub_mul, zero_mul, mul_assoc, co_frame, mul_one] at e
  exact sub_eq_zero.mp (by rw [add_sub_assoc]; exact e.symm)

theorem christ_G {x : V4 F} (hz : z x ≠ 0) (i : Fin 4) :
    christMat G x i = christMat g x i - (z x)⁻¹ •
      (v x i • (1 : M4 F) + vecMulVec (Pi.single i 1) (v x) -
        vecMulVec (vsharp x) (g x i)) := by
  have h := isMetric_G hz
  apply ((isUnit_iff_isUnit_det _).mpr h.det_ne.isUnit).mul_left_cancel
  ext a j
  apply mul_left_cancel₀ (two_ne_zero' F)
  rw [low h, G, Matrix.smul_mul, mul_sub, Matrix.mul_smul, mul_sub,
    mul_add, Matrix.mul_smul, mul_one, mul_vecMulVec, mul_vecMulVec, mulVec_single_one, g_vsharp]
  simp only [dm_G hz, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul,
    vecMulVec_apply, col_apply]
  rw [← mul_add, ← mul_sub, mul_left_comm (2 : F) ((z x ^ 2)⁻¹)]
  apply congrArg ((z x ^ 2)⁻¹ * ·)
  rw [(g_symm x).apply j a, (g_symm x).apply i a, mul_sub, low (isMetric_g x)]
  ring

/-! ## Radial geodesics -/

omit [Streets F] [Spots F F] [Laws F F] [City F]
    [LinearOrder F] [IsStrictOrderedRing F] [Algebra ℚ F] in
theorem Christ_radial (x : V4 F) (u : V3 F) :
    Christ x u *ᵥ (-tail x) = (p x ⬝ᵥ (-tail x)) • u := by
  have hp : p x = f x • (-tail x) := (smul_neg _ _).symm
  rw [Christ_vec, hp, smul_dotProduct, smul_eq_mul, mul_comm, ← smul_smul,
    dotProduct_comm _ u, add_sub_cancel_left]

theorem christ_g_radial (x : V4 F) (i : Fin 4) :
    christMat g x i *ᵥ vsharp x =
      (p x ⬝ᵥ (-tail x)) • (hor (1 : M3 F)).col i := by
  rw [christ_g, vsharp, hor_vec, tail_put, Christ_radial, hor_col, one_mulVec]
  funext j
  cases j using Fin.cases <;> simp [put_succ]

theorem radialCol {x : V4 F} (hz : z x ≠ 0) (i : Fin 4) :
    christMat G x i *ᵥ vsharp x =
      ((p x ⬝ᵥ (-tail x)) • hor (1 : M3 F) -
        ((z x)⁻¹ * (v x ⬝ᵥ vsharp x)) • (1 : M4 F)).col i := by
  have hv : g x i ⬝ᵥ vsharp x = v x i := congrFun (g_vsharp x) i
  rw [← mulVec_single_one, christ_G hz, sub_mulVec, christ_g_radial, smul_mulVec, sub_mulVec,
    add_mulVec, smul_mulVec, one_mulVec, outer_mulVec, outer_mulVec, hv,
    add_sub_cancel_left, sub_mulVec, smul_mulVec,
    smul_mulVec, mulVec_single_one, one_mulVec, smul_smul]

theorem sum_col {R : Type} [CommSemiring R] {ι κ : Type} [Fintype ι]
    (x : ι → R) (A : Matrix κ ι R) :
    ∑ i, x i • A.col i = A *ᵥ x := by
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, col_apply, smul_eq_mul]
  exact dotProduct_comm ..

theorem christ_G_radial {x : V4 F} (hz : z x ≠ 0) :
    ∃ a : F, (∑ i, vsharp x i • christMat G x i) *ᵥ vsharp x = a • vsharp x := by
  refine ⟨(p x ⬝ᵥ (-tail x)) - (z x)⁻¹ * (v x ⬝ᵥ vsharp x), ?_⟩
  simp only [sum_mulVec, smul_mulVec, radialCol hz]
  rw [sum_col, sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, sub_smul]
  rw [hor_vec, one_mulVec, vsharp, tail_put]

end Hyp.Proof

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
