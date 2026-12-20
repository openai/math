module
public import OAI.NumberTheory.BSD.RADCOM.MRP.Initial.Support
public import OAI.NumberTheory.BSD.RADCOM.Region.Theory
import OAI.NumberTheory.BSD.RADCOM.Region.Tangent
import OAI.NumberTheory.BSD.RADCOM.C05.Post.WorldBasic

/-!
# Pair capacity and tangent inverse calculations
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.MRP.Initial

open C05 Post Energy Sheet OAI.NumberTheory.HeckeWeil.AR
open scoped Classical

open QMat (unitRow unitCol)

variable {T : Tower} {C : Sheet} {W : World T C} {R : ℕ}

theorem atom_sq (e) : atom e = (unitRow e).sq := by
  apply HMat.ext
  rw [atom_cov]
  simp

theorem zero_cost (s : Finset ℕ) : (HMat.diagId s).IsCost 0 :=
  HMat.isCost_zero (HMat.diagId_nonneg s)

theorem cap_scalar [HMat.RegionTheory] (s : Finset ℕ) {w : ℝ} (hw : 0 ≤ w) :
    (HMat.diagId s).capacity 0 (w • HMat.diagId s) = w ^ s.card := by
  rw [(zero_cost s).capacity_smul _ hw, HMat.capacity_zero_cost,
    HMat.relDelta_self (HMat.diagId_nonneg s)]
  simp

theorem tinv_scalar (s : Finset ℕ) (w : ℝ) :
    (HMat.diagId s).tinv 0 (w • HMat.diagId s) = w⁻¹ • HMat.diagId s := by
  rw [HMat.tinv_smul]
  congr 1
  apply HMat.ext
  rw [HMat.tinv_zero_cost (.refl _), HMat.mat_diagId, QMat.pinv_diagId]

private theorem tinv_test [HMat.RegionTheory] {s : Finset ℕ} {F A J : HMat ℕ}
    (h : (HMat.diagId s).IsCost F)
    (hp : 0 < (HMat.diagId s).capacity F A) (hj : J.On s)
    (ht : F.mat * J.mat = 0) (e : A.mat * J.mat = (HMat.diagId s).mat - (1/2 : ℝ) • F.mat) :
    (HMat.diagId s).tinv F A = J := by
  apply HMat.ext
  have z := h.tinv_mul_apply hp (QMat.colLE_diagId.mpr hj.rows) ht
  rw [QMat.mul_assoc, e, QMat.mul_sub, QMat.mul_smul, h.tinv_orthogonal, smul_zero, sub_zero] at z
  exact (QMat.rowLE_diagId.mp (h.tinv_rowLE A)).mul_diagId.symm.trans z

namespace AxisPair

theorem cost_zero (a : AxisPair) : a.I.IsCost 0 := zero_cost _

theorem I_mul_I (a : AxisPair) : a.I.mat * a.I.mat = a.I.mat :=
  (HMat.on_diagId _).cols.mul_diagId

theorem rowLE_x (a : AxisPair) : (unitRow a.x).RowLE a.I.mat :=
  QMat.rowLE_diagId.mpr (QMat.cols_unitRow a.x_mem)

theorem I_quad_x (a : AxisPair) : a.I.quad (unitRow a.x).adj = 1 := by
  rw [HMat.quad, I, HMat.mat_diagId, QMat.adj_adj, (QMat.cols_unitRow a.x_mem).mul_diagId]
  simp

namespace Good

variable {a : AxisPair} (h : a.Good W)
include h

theorem cost : a.I.IsCost a.wall.wt := by
  have d := h.singleton.kcost
  rw [Face.cost_singleton] at d
  exact d

theorem rowLE : a.wall.v.RowLE a.I.mat :=
  QMat.rowLE_diagId.mpr h.v_ray.cols

theorem not_zero : ¬a.wall.v.RowLE (0 : HMat ℕ).mat :=
  fun d => h.v_ne (QMat.rowLE_zero.mp d)

theorem v_x : a.wall.v * unitCol a.x = 1 := by
  simp [wall, QMat.add_mul, QMat.unitRow_mul_unitCol, h.ne.symm]

theorem v_y : a.wall.v * unitCol a.y = 1 := by
  simp [wall, QMat.add_mul, QMat.unitRow_mul_unitCol, h.ne]

theorem v_v : a.wall.v * a.wall.v.adj = (1 : QMat Unit Unit) + 1 := by
  change a.wall.v * (unitRow a.x + unitRow a.y).adj = _
  rw [QMat.adj_add, QMat.adj_unitRow, QMat.adj_unitRow, QMat.mul_add, h.v_x, h.v_y]

theorem I_quad : a.I.quad a.wall.v.adj = 2 := by
  rw [HMat.quad, I, HMat.mat_diagId, QMat.adj_adj, h.v_ray.cols.mul_diagId, h.v_v]
  rw [QMat.tr_add]
  norm_num

theorem wt_quad_x : a.wall.wt.quad (unitRow a.x).adj = 1 := by
  have d := congrArg QMat.adj h.v_x
  rw [QMat.adj_mul, QMat.adj_unitCol, QMat.adj_one] at d
  rw [HMat.quad, QMat.adj_adj, wt, HMat.mat_sq, QMat.adj_unitRow, ← QMat.mul_assoc, d,
    QMat.one_mul, h.v_x]
  simp

theorem not_x : ¬(unitRow a.x).RowLE a.wall.wt.mat := by
  intro hx
  have ht : a.wall.wt.mat * (unitCol a.x - unitCol a.y) = 0 := by
    rw [wt, HMat.mat_sq, QMat.mul_assoc, QMat.mul_sub, h.v_x, h.v_y, sub_self, QMat.mul_zero]
  have d := hx.mul_eq_zero ht
  rw [QMat.mul_sub, QMat.unitRow_mul_unitCol_self, QMat.unitRow_mul_unitCol,
    ite_eq_right h.ne, sub_zero] at d
  have := congrArg QMat.tr d
  simp at this

theorem I_mul_wt : a.I.mat * a.wall.wt.mat = a.wall.wt.mat :=
  h.wt_valid.on.rows.diagId_mul

theorem wt_mul_I : a.wall.wt.mat * a.I.mat = a.wall.wt.mat :=
  h.wt_valid.on.cols.mul_diagId

theorem wt_mul_wt : a.wall.wt.mat * a.wall.wt.mat = a.wall.wt.mat + a.wall.wt.mat := by
  rw [wt, HMat.mat_sq, QMat.mul_assoc, ← QMat.mul_assoc a.wall.v, h.v_v,
    QMat.add_mul, QMat.one_mul, QMat.mul_add]

variable [HMat.RegionTheory]

theorem cap_base {w : ℝ} (hw : 0 ≤ w) : a.I.capacity 0 (w • a.I) = w ^ 2 := by
  simp [I, cap_scalar _ hw, axes, h.ne]

theorem cap_base_pos {w : ℝ} (hw : 0 < w) : 0 < a.I.capacity 0 (w • a.I) := by
  rw [h.cap_base hw.le]
  positivity

theorem cap_face {w : ℝ} (hw : 0 < w) : a.I.capacity a.wall.wt (w • a.I) = 2 * w := by
  have d := a.cost_zero.capacity_slope (h.cap_base_pos hw) h.rowLE h.not_zero
  have e : a.I.tinv 0 (w • a.I) = w⁻¹ • a.I := tinv_scalar ..
  rw [wt, ← zero_add a.wall.v.sq, d, h.cap_base hw.le, e, HMat.smul_quad, h.I_quad]
  field_simp

theorem cap_cut (A) : a.I.capacity 0 (A - a.wall.wt) =
    max (a.I.capacity 0 A - a.I.capacity a.wall.wt A) 0 := by
  rw [wt]
  simpa only [one_smul, zero_add] using a.cost_zero.capacity_ray_cut A h.rowLE h.not_zero one_pos

theorem cap_cut_base {w : ℝ} (hw : 2 < w) :
    a.I.capacity 0 (w • a.I - a.wall.wt) = w ^ 2 - 2 * w := by
  have hw0 : 0 < w := by linarith
  rw [h.cap_cut, h.cap_base hw0.le, h.cap_face hw0, max_eq_left]
  nlinarith

theorem tinv_minus : a.I.tinv 0 ((4 : ℝ) • a.I - a.wall.wt) =
    (1/4 : ℝ) • a.I + (1/8 : ℝ) • a.wall.wt := by
  apply tinv_test a.cost_zero
  · rw [← I, h.cap_cut_base (by norm_num)]
    norm_num
  · exact ((HMat.on_diagId _).smul _).add (h.wt_valid.on.smul _)
  · simp
  · change _ = a.I.mat - _
    rw [HMat.mat_zero, smul_zero, sub_zero]
    simp only [HMat.mat_sub, HMat.mat_add, HMat.mat_smul, QMat.sub_mul, QMat.mul_add,
      QMat.smul_mul, QMat.mul_smul, I_mul_I, h.I_mul_wt, h.wt_mul_I, h.wt_mul_wt]
    module

theorem tinv_plus : a.I.tinv a.wall.wt ((4 : ℝ) • a.I) =
    (1/4 : ℝ) • a.I - (1/8 : ℝ) • a.wall.wt := by
  apply tinv_test h.cost
  · rw [← I, h.cap_face (by norm_num)]
    norm_num
  · exact ((HMat.on_diagId _).smul _).sub (h.wt_valid.on.smul _)
  · simp only [HMat.mat_sub, HMat.mat_smul, QMat.mul_sub, QMat.mul_smul, h.wt_mul_I, h.wt_mul_wt]
    module
  · change _ = a.I.mat - _
    simp only [HMat.mat_sub, HMat.mat_smul, QMat.smul_mul, QMat.mul_sub, QMat.mul_smul,
      I_mul_I, h.I_mul_wt]
    module

/-- Face capacity after shifting by a width along the x axis. -/
theorem cap_face_shift (u : ℝ) :
    a.I.capacity a.wall.wt ((4 : ℝ) • a.I - u • atom a.x) = max (8 - u) 0 := by
  have d := h.cap_face (show (0 : ℝ) < 4 by norm_num)
  have hp : 0 < a.I.capacity a.wall.wt ((4 : ℝ) • a.I) := by rw [d]; norm_num
  rw [atom_sq, sub_eq_add_neg, ← neg_smul,
    h.cost.capacity_ray_of_pos hp a.rowLE_x h.not_x,
    h.cost.capacity_slope hp a.rowLE_x h.not_x,
    d, h.tinv_plus, HMat.sub_quad, HMat.smul_quad, HMat.smul_quad, I_quad_x, h.wt_quad_x]
  congr 1
  ring

theorem cap_base_shift (u : ℝ) :
    a.I.capacity 0 ((4 : ℝ) • a.I - u • atom a.x) = max (16 - u * 4) 0 := by
  have hp := h.cap_base_pos (show (0 : ℝ) < 4 by norm_num)
  have hn : ¬(unitRow a.x).RowLE (0 : HMat ℕ).mat := by
    intro hx
    exact h.not_x (hx.trans (by simp))
  have e : a.I.tinv 0 ((4 : ℝ) • a.I) = (4 : ℝ)⁻¹ • a.I := tinv_scalar ..
  rw [atom_sq, sub_eq_add_neg, ← neg_smul,
    a.cost_zero.capacity_ray_of_pos hp a.rowLE_x hn,
    a.cost_zero.capacity_slope hp a.rowLE_x hn,
    h.cap_base (by norm_num), e, HMat.smul_quad, I_quad_x]
  congr 1
  ring

end Good
end AxisPair
end OAI.NumberTheory.BSD.RADCOM.MRP.Initial
