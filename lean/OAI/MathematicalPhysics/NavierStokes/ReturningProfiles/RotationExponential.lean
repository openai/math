module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.OrthogonalTransformations
public import OAI.Analysis.VectorCalculus.PlanarTurns
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.QuaternionRotation
import OAI.Analysis.VectorCalculus.Adjugate
import Mathlib.Analysis.Normed.Algebra.QuaternionExponential

/-!
# Angular parametrization of rotations

For working locally around the identity or globally assigning an axis and
angle to an arbitrary proper rotation. Angles in radians, orientation by
the right-hand rule. Constructed using quaternion spin with analytic
dependence.
-/

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles

open scoped Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
open Topology Filter Real Analysis.VectorCalculus.ISynth

private abbrev half (v : R3) : Rotor :=
  ⟨NormedSpace.exp (Rotor.im ((2 : ℝ)⁻¹ • v)),
    by rw [Metric.mem_sphere, dist_zero_right, Quaternion.norm_exp, Rotor.re_im]; simp⟩

/-- Rotation with angular vector `v`. -/
def expRot (v : R3) : O3 := Rotor.spin (half v)

@[simp] theorem det_expRot (v : R3) : O3.det (expRot v) = 1 := Rotor.det_spin _

@[fun_prop] theorem contDiff_expRot {n} : ContDiff ℝ n (fun v => O3.op (expRot v)) := by
  simp only [expRot, Rotor.op_spin, half]
  refine Rotor.contDiff_rot.comp ((?_ : ContDiff ℝ n NormedSpace.exp).comp
    (Rotor.im.contDiff.comp (by fun_prop)))
  exact contDiff_iff_contDiffAt.mpr fun _ => (NormedSpace.exp_analytic _).contDiffAt

@[fun_prop] theorem continuous_expRot : Continuous expRot :=
  O3.isometry_op.isEmbedding.continuous_iff.mpr (contDiff_expRot (n := 1)).continuous

variable {a : R3}

private theorem half_smul (ha : ‖a‖ = 1) (t : ℝ) :
    (half (t • a)).val = ↑(cos (t / 2)) + Rotor.im (sin (t / 2) • a) := by
  dsimp only [half]
  rw [smul_smul, ← div_eq_inv_mul, Quaternion.exp_of_re_eq_zero _ (Rotor.re_im _),
    Rotor.norm_im, norm_smul, ha, mul_one, Real.norm_eq_abs, cos_abs]
  rw [← map_smul, smul_smul]
  have aux (x : ℝ) : sin |x| / |x| * x = sin x := by
    rcases lt_trichotomy x 0 with h | rfl | h
    · rw [abs_of_neg h, sin_neg, neg_div_neg_eq]
      exact div_mul_cancel₀ _ h.ne
    · simp
    · rw [abs_of_pos h, div_mul_cancel₀ _ h.ne']
  rw [aux]

theorem expRot_smul (ha : ‖a‖ = 1) (t : ℝ) :
    expRot (t • a) = turnIso ha t := by
  apply LinearIsometryEquiv.ext
  intro x
  rw [expRot, Rotor.spin_apply, half_smul ha, turnIso_apply]
  rw [map_add, Rotor.vec_real, Rotor.vec_im, zero_add]
  simp only [Quaternion.re_add, Quaternion.re_coe, Rotor.re_im, add_zero]
  rw [cross_smul_left, cross_smul_left, cross_smul_right,
    cross_cross_right, dot_self, ha]
  have c : cos t = 1 - 2 * sin (t / 2) ^ 2 := by
    linarith [cos_add (t / 2) (t / 2), sin_sq_add_cos_sq (t / 2),
      show cos (t / 2 + t / 2) = cos t by rw [add_halves]]
  have s : sin t = sin (t / 2) * cos (t / 2) + cos (t / 2) * sin (t / 2) := by
    simpa using sin_add (t / 2) (t / 2)
  rw [turn, c, s]
  module

@[simp] theorem expRot_zero : expRot 0 = 1 := by
  simpa using show expRot ((0 : ℝ) • (unitVec 0)) = 1 from
    (expRot_smul (by simp) _).trans (LinearIsometryEquiv.ext (by simp))

theorem exists_unit_dir (v : R3) : ∃ a : R3, ‖a‖ = 1 ∧ ‖v‖ • a = v := by
  by_cases h : v = 0
  · exact ⟨unitVec 0, by simp, by simp [h]⟩
  · exact ⟨‖v‖⁻¹ • v, by simp [norm_smul, h], smul_inv_smul₀ (norm_ne_zero_iff.mpr h) _⟩

theorem expRot_smul_add (v : R3) (t u : ℝ) :
    expRot ((t + u) • v) = expRot (t • v) * expRot (u • v) := by
  obtain ⟨a, ha, e⟩ := exists_unit_dir v
  rw [← e]
  simp only [smul_smul, expRot_smul ha, add_mul]
  exact LinearIsometryEquiv.ext fun x => (turn_turn ha _ _ x).symm

theorem expRot_neg (v : R3) : expRot (-v) = (expRot v)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by simpa using (expRot_smul_add v (-1) 1).symm)

theorem O3.dot_map (Q : O3) (u v : R3) : dot (Q u) (Q v) = dot u v := by
  simp [dot_eq_inner]

theorem O3.cross_map (Q : O3) (u v : R3) :
    cross (Q u) (Q v) = O3.det Q • Q (cross u v) := by
  have h (w : R3) :
      dot (cross (Q u) (Q v)) w = dot (O3.det Q • Q (cross u v)) w := by
    obtain ⟨z, rfl⟩ := Q.surjective w
    rw [dot_smul_left, O3.dot_map]
    exact triple_mat (O3.op Q) u v z
  ext i
  simpa using h (unitVec i)

theorem expRot_conj (Q : O3) (v : R3) :
    Q * expRot v * Q⁻¹ = expRot (O3.det Q • Q v) := by
  obtain ⟨a, ha, e⟩ := exists_unit_dir v
  have hb : ‖O3.det Q • Q a‖ = 1 := by simp [norm_smul, ha]
  rw [← e, map_smul, smul_comm, expRot_smul ha, expRot_smul hb]
  apply LinearIsometryEquiv.ext; intro z
  obtain ⟨x, rfl⟩ := Q.surjective z
  simp only [LinearIsometryEquiv.coe_mul, LinearIsometryEquiv.coe_inv,
    Function.comp_apply, LinearIsometryEquiv.symm_apply_apply, turnIso_apply]
  simp only [turn, map_add, map_smul, cross_smul_left, dot_smul_left, O3.cross_map, O3.dot_map]
  rcases O3.det_sign Q with h | h <;> rw [h] <;> module

private theorem spin_angle (q : Rotor) :
    ∃ v, ‖v‖ = 2 * arccos q.1.re ∧ expRot v = Rotor.spin q := by
  obtain ⟨a, ha, e⟩ := exists_unit_dir (Rotor.vec q.1)
  have n := Rotor.norm_sq q.1
  have un : ‖q.1‖ = 1 := by simp
  rw [un, one_pow] at n
  let t := 2 * arccos q.1.re
  have ht : 0 ≤ t := mul_nonneg (by norm_num) (arccos_nonneg _)
  refine ⟨t • a, ?_, ?_⟩
  · rw [norm_smul, ha, mul_one, Real.norm_eq_abs, abs_of_nonneg ht]
  · apply congrArg Rotor.spin
    apply Subtype.ext
    rw [half_smul ha, show t / 2 = arccos q.1.re by dsimp only [t]; ring]
    have h := sq_le_sq.mp (show q.1.re ^ 2 ≤ 1 ^ 2 by
      linarith [sq_nonneg ‖Rotor.vec q.1‖])
    rw [abs_one, abs_le] at h
    rw [cos_arccos h.1 h.2, sin_arccos,
      sub_eq_iff_eq_add'.mpr n, Real.sqrt_sq (norm_nonneg _), e]
    exact Rotor.parts _

theorem exists_expRot {Q : O3} (h : O3.det Q = 1) : ∃ v, expRot v = Q :=
  let ⟨q, e⟩ := Rotor.surj Q h
  let ⟨_, _, hv⟩ := spin_angle q
  ⟨_, hv.trans e⟩

theorem map_nhds_expRot : map expRot (𝓝 0) = 𝓝 1 := by
  apply le_antisymm
  · exact expRot_zero ▸ continuous_expRot.continuousAt
  · intro s hs
    obtain ⟨δ, hδ, hs⟩ := Metric.mem_nhds_iff.mp (mem_map.mp hs)
    rw [← Rotor.spin.map_one]
    apply SO3.open_spin.nhds_le
    apply mem_map.mpr
    have hc : Continuous (fun q : Rotor ↦ 2 * arccos q.1.re) :=
      continuous_const.mul (continuous_arccos.comp
        (Quaternion.continuous_re.comp continuous_subtype_val))
    have h0 : 2 * arccos (1 : Rotor).val.re < δ := by
      change 2 * arccos 1 < δ; simpa
    filter_upwards [(isOpen_lt hc continuous_const).mem_nhds h0] with q hq
    obtain ⟨v, h, e⟩ := spin_angle q
    change Rotor.spin q ∈ s
    exact e ▸ hs (mem_ball_zero_iff.mpr (h.trans_lt hq))

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles
