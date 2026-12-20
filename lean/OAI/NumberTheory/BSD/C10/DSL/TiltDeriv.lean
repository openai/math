module
public import OAI.NumberTheory.BSD.C10.DSL.Tilt
public import Mathlib.Analysis.Calculus.Deriv.Basic
import OAI.NumberTheory.BSD.C09.Quaternion.Calculus
import Mathlib.Analysis.Calculus.Deriv.Slope

public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10.AuxList

open scoped Matrix Matrix.Norms.Frobenius Quaternion RealInnerProductSpace
open Filter Topology QHerm

variable {A : Idx} (s : AuxList A) {f : ℝ → QHerm A} {t : ℝ} {D : QHerm A}

theorem hasDerivAt_res (hf : HasDerivAt f D t) :
    HasDerivAt (fun u => s.res (f u)) (- D.cong s.Rᴴ) t :=
  ((congCLM s.Rᴴ).hasFDerivAt.comp_hasDerivAt t hf).const_sub _

theorem hasDerivAt_res_det (hf : HasDerivAt f D t) (h : (s.res (f t)).PD) :
    HasDerivAt (fun u => (s.res (f u)).det)
      (- (s.res (f t)).det * ⟪s.tilt (f t), D⟫) t := by
  refine (PD.hasDerivAt_det (f := fun u => s.res (f u)) h (s.hasDerivAt_res hf)).congr_deriv ?_
  rw [inner_neg_right, tilt, inner_cong_left, mul_neg, neg_mul]

theorem hasDerivAt_res_det_pow (hf : HasDerivAt f D t) (h : (s.res (f t)).PD) (n : ℕ) :
    HasDerivAt (fun u => (s.res (f u)).det ^ n)
      (- ((s.res (f t)).det ^ n) * (n * ⟪s.tilt (f t), D⟫)) t := by
  refine ((s.hasDerivAt_res_det hf h).pow n).congr_deriv ?_
  cases n
  · simp
  · rw [pow_succ, Nat.add_sub_cancel]; ring

theorem hasDerivAt_up (hf : HasDerivAt f D t) (h : (s.res (f t)).PD) :
    HasDerivAt (fun u => s.up (f u)) (D.cong (s.jet (f t))) t := by
  rw [hasDerivAt_iff_m, cong_m]
  refine (hasDerivAt_iff_tendsto_slope (f := fun u => (s.up (f u)).m)).mpr ?_
  have hj : Tendsto (fun u => s.jet (f u)) (𝓝[≠] t) (𝓝 (s.jet (f t))) :=
    ((s.continuousAt_jet h).comp hf.continuousAt).continuousWithinAt
  have hs := (hasDerivAt_iff_tendsto_slope (f := fun u => (f u).m)).mp (hasDerivAt_iff_m.mp hf)
  refine ((hj.mul hs).mul tendsto_const_nhds).congr' ?_
  filter_upwards [hf.continuousAt.continuousWithinAt (s.isOpen_res.mem_nhds h)]
    with u (hu : (s.res (f u)).PD)
  rw [slope_def_module, slope_def_module, Matrix.mul_smul, Matrix.smul_mul,
    s.up_sub_up_m hu h]

private theorem hasDerivAt_line (X D : QHerm A) :
    HasDerivAt (fun t : ℝ => X + t • D) D 0 := by
  simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const D).const_add X

theorem hasDerivAt_up_line {X : QHerm A} (h : (s.res X).PD) (D : QHerm A) :
    HasDerivAt (fun t : ℝ => s.up (X + t • D)) (D.cong (s.jet X)) 0 := by
  simpa using s.hasDerivAt_up (hasDerivAt_line X D) (by simpa)

theorem hasDerivAt_res_det_pow_line {X : QHerm A} (h : (s.res X).PD)
    (D : QHerm A) (n : ℕ) :
    HasDerivAt (fun t : ℝ => (s.res (X + t • D)).det ^ n)
      (- ((s.res X).det ^ n) * (n * ⟪s.tilt X, D⟫)) 0 := by
  simpa using s.hasDerivAt_res_det_pow (hasDerivAt_line X D) (by simpa) n

theorem hasDerivAt_down (hf : HasDerivAt f D t) (h : 0 ≤ f t) :
    HasDerivAt (fun u => s.down (f u)) (D.cong (s.jet (-f t))) t := by
  refine (s.hasDerivAt_up (f := fun x => -f x) hf.neg (s.pd_res_neg h)).neg.congr_deriv ?_
  apply ext; simp

end OAI.NumberTheory.BSD.C10.AuxList
