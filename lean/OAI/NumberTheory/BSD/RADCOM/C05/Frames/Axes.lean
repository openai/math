module

public import OAI.NumberTheory.BSD.RADCOM.C05.Frames.Calibration

/-!

# Split covariance tests on two axes

Pure covariance tests indexed by (block, side).
Basic properties and scales. Monotonicity of b on these tests.

-/

@[expose] public section
noncomputable section

open Filter
open scoped RealInnerProductSpace Topology

namespace OAI.NumberTheory.BSD.RADCOM.Frames

open OAI.NumberTheory.BSD.RADCOM.Gauss OAI.NumberTheory.RankCircuits.Growth

universe u v w

open Room Arena.Valid
open scoped Fast

variable {κ : Bool → ℝ}

abbrev Axis := Bool × Bool

namespace Axis
def x (i : Axis) : ℝ := if i.2 then 0 else 1
def y (i : Axis) : ℝ := if i.2 then 1 else 0

theorem x_nn (i) : 0 ≤ x i := by unfold x; split <;> norm_num
theorem y_nn (i) : 0 ≤ y i := by unfold y; split <;> norm_num
theorem xy (i) : x i * y i = 0 := by unfold x y; split <;> norm_num
end Axis

section

variable {A : Arena κ} {m : ℕ}

namespace Plan

variable (p : Plan A m)

abbrev resize (a b : ℝ) : Plan A m :=
  p.pre (a • LinearMap.id) (b • LinearMap.id)

theorem resize_L (a b z) :
    (p.resize a b).L z = (a • (p.L z).1, b • (p.L z).2) := by
  change p.L (a • z.1, b • z.2) = _
  simp only [Shape.L_apply, map_smul]

theorem resize_c (a b z) : (p.resize a b).c z = (a*b) • p.c z :=
  p.c_scale a b z.1 z.2

theorem resize_test (a b i z) :
    (p.resize a b).test i z = p.test i (a • z.1, b • z.2) := rfl

theorem resize_S (a b) : (p.resize a b).S = (a*b)^2 * p.S := by
  simp only [Shape.S, p.resize_c, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, avg_pull]

theorem resize_E [A.Valid] {a b} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (p.resize a b).E ≤ (a^4 + b^4) * p.E := by
  rw [Shape.E, Shape.E, ← avg_const_mul]
  exact amono _ fun _ => by rw [resize_L]; exact env_scale ha hb _ _

def axis (i : Axis) : A.T := (p.resize i.x i.y).T i.1

theorem good_axis [A.Valid] (i) : A.good (p.axis i) :=
  Shape.good_T ..

theorem resize_T (a b i) :
    (p.resize a b).T i = a^2 • p.axis (i,false) + b^2 • p.axis (i,true) := by
  have hx (t : ℝ) (x) : p.test i (t • x, 0) = t^2 • p.test i (x, 0) := by
    rw [← quad_scale, Prod.smul_mk, smul_zero]
  have hy (t : ℝ) (y) : p.test i (0, t • y) = t^2 • p.test i (0, y) := by
    rw [← quad_scale, Prod.smul_mk, smul_zero]
  simp only [axis, Axis.x, Axis.y, Shape.T, quad_param]
  simp only [p.resize_test, smul_zero, hx, hy, ← Finset.smul_sum]
  simp

theorem T_axis (i) : p.T i = p.axis (i,false) + p.axis (i,true) := by
  have h : (p.resize 1 1).T i = p.T i := by
    unfold resize
    rw [one_smul]; rfl
  rw [← h, p.resize_T, one_pow, one_smul, one_smul]

theorem sum_axis : ∑ i, p.axis i = p.K := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Shape.K, p.T_axis]
  abel

/-- Sum over all pairs. -/
theorem axis_pair (B : A.T →ₗ[ℝ] A.T →ₗ[ℝ] ℝ) :
    ∑ i : Axis × Axis, B (p.axis i.1) (p.axis i.2) = B p.K p.K := by
  rw [Fintype.sum_prod_type, ← p.sum_axis, map_sum B, LinearMap.sum_apply]
  simp only [map_sum]

theorem axis_mono {B C : A.T →ₗ[ℝ] A.T →ₗ[ℝ] ℝ}
    (h : ∀ i j z z', B (A.test i z) (A.test j z') ≤ C (A.test i z) (A.test j z'))
    (i j) : B (p.axis i) (p.axis j) ≤ C (p.axis i) (p.axis j) := by
  have hh := amono (gauss (Param m)) fun z => amono (gauss (Param m)) fun z' =>
    show B ((p.resize i.x i.y).test i.1 z) ((p.resize j.x j.y).test j.1 z') ≤
      C ((p.resize i.x i.y).test i.1 z) ((p.resize j.x j.y).test j.1 z') from h ..
  simp only [avg_pull] at hh
  exact hh

end Plan

variable [A.Valid]

theorem Arena.Move.g_pol {h h' : A.Grade} (t : A.Move h h') (i z z') :
    ‖A.g h ((A.test i).associated z z')‖ ≤ ‖A.g h' ((A.test i).associated z z')‖ := by
  apply cancel_sq (norm_nonneg _)
  have key (v) : ⟪A.g h' ((A.test i).associated z z'), t.inc v⟫ =
      ⟪A.g h ((A.test i).associated z z'), v⟫ := by
    rw [pol_formula]
    simp only [map_smul, map_sub, real_inner_smul_left, inner_sub_left,
      t.inner_g (good_test ..)]
  rw [← real_inner_self_eq_norm_sq, ← key]
  exact (real_inner_le_norm ..).trans_eq (by rw [t.norm_inc])

namespace Plan

variable (p : Plan A m)

theorem e_axis (i j) :
    A.e (p.axis i) (p.axis j) ≤ A.b p.h (p.axis i) (p.axis j) :=
  p.axis_mono (fun _ _ _ _ => by
    rw [Arena.Valid.b_test]
    exact le_add_of_nonneg_right (mul_nonneg (by
      unfold kij; split
      · exact (k_pos (A := A) _).le
      · exact le_rfl) (sq_nonneg _))) i j

theorem b_axis_mono {h'} (t : A.Move p.h h') (i j) :
    A.b p.h (p.axis i) (p.axis j) ≤ A.b h' (p.axis i) (p.axis j) :=
  p.axis_mono (fun _ _ _ _ => by
    rw [Arena.Valid.b_test, Arena.Valid.b_test]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (t.g_pol ..) _) (by
        unfold kij; split
        · exact (k_pos (A := A) _).le
        · exact le_rfl))) i j

end Plan

end

variable {A : ℕ → Arena κ} [∀ n, (A n).Valid] {u : Line}
  {m : ℕ → ℕ} {p : Plans A m}

abbrev Plans.resize (p : Plans A m) (a b : ℝ) : Plans A m := fun n => (p n).resize a b

namespace Balanced

variable (h : Balanced u p)
include h

theorem resize_E {a b} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    u.g (fun n => ((p n).resize a b).E) ≺ 1 := by
  apply u.small (fun _ => Shape.E_nn _)
  gtrop u [fun n => (p n).resize_E ha hb, h.env]

theorem resize_e {a b} (ha : 0 ≤ a) (hb : 0 ≤ b) (i j) :
    u.g (fun n => (A n).e (((p n).resize a b).T i) (((p n).resize a b).T j)) ≼ 1 := by
  gtrop u [e_T_asym u h.sound (h.resize_E ha hb) i j,
    fun n => (p n).resize_S a b, h.S]

theorem e_pure (i j s : Bool) :
    u.g (fun n => (A n).e ((p n).axis (i,s)) ((p n).axis (j,s))) ≺ 1 := by
  let a : Axis := (i,s)
  change u.g (fun n => (A n).e (((p n).resize a.x a.y).T i) (((p n).resize a.x a.y).T j)) ≺ 1
  gtrop u [e_T_asym u h.sound (h.resize_E a.x_nn a.y_nn) i j,
    fun n => (p n).resize_S a.x a.y, a.xy]

theorem e_K :
    u.g (fun n => (A n).e (p n).K (p n).K) ≼ 1 := by
  gtrop u [h.e_T_bound true true, h.e_T_bound true false,
    h.e_T_bound false true, h.e_T_bound false false]
    with [Shape.K, map_add, LinearMap.add_apply]

end Balanced

end OAI.NumberTheory.BSD.RADCOM.Frames
