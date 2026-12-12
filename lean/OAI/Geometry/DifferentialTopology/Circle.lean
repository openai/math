import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import OAI.Geometry.DifferentialTopology.SphereCharts

/-!
Parametrize the unit circle by turns and choose a local inverse on a half-open interval of length
one.
-/

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

abbrev UnitCircle := UnitSphere ℂ

open scoped Real

def circleParam (t : ℝ) : UnitCircle := Real.fourierChar t

variable {x y : ℝ}

@[simp] lemma circleParam_zero : circleParam 0 = 1 := Real.fourierChar.map_zero_eq_one

@[simp] lemma circleParam_add (x y : ℝ) : circleParam (x+y) = circleParam x * circleParam y :=
  Real.fourierChar.map_add_eq_mul ..

@[simp] lemma circleParam_neg (x : ℝ) : circleParam (-x) = (circleParam x)⁻¹ :=
  Real.fourierChar.map_neg_eq_inv x

lemma circleParam_eq : circleParam x = circleParam y ↔ ∃m : ℤ, x = y+m :=
 Circle.exp_eq_exp.trans <| by
   refine exists_congr (fun m : ℤ => ?_)
   rw [mul_comm (m : ℝ), ←mul_add, mul_right_inj' (show 2*π ≠ 0 from by positivity)]

lemma circleParam_iff : circleParam x = circleParam y ↔ ∃m : ℤ, x-y = m := by
  simp_rw[circleParam_eq, sub_eq_iff_eq_add']

lemma circleParam_eq_of_close (h:|x-y|<1): circleParam x=circleParam y ↔ x=y:= by
 refine ⟨fun a => ?_, by rintro rfl; rfl⟩
 obtain ⟨m, e⟩ := circleParam_iff.mp a
 rw[e] at h
 have t:|m|<1:=by exact_mod_cast h
 rw [abs_lt] at t
 rw[← sub_eq_zero, e, show m = 0 by omega, Int.cast_zero]

@[simp] lemma circleParam_int (m : ℤ) : circleParam m = 1 :=
  ((circleParam_eq (y := 0)).mpr ⟨m, by simp⟩).trans circleParam_zero

@[simp] lemma circleParam_one : circleParam 1 = 1 := by
  simpa only [Int.cast_one] using circleParam_int 1

lemma circleParam_surj : Surjective circleParam := by
 intro z
 obtain ⟨a, h⟩ := Circle.exp_surjective z
 refine ⟨a/(2*π), ?_⟩
 unfold circleParam Real.fourierChar; change Circle.exp _ = _
 rwa [show (2*π : ℝ)*(a/(2*π)) = a from by field_simp]

lemma circleParam_val (t : ℝ) : (circleParam t).val =
    Complex.exp ((2*π*t : ℝ)*Complex.I) := rfl

@[fun_prop] lemma smoothAt_circleParam (t : ℝ) : SmoothAt circleParam t := by
 refine SmoothAt.of_embed_comp ?_;change SmoothAt (fun u => (circleParam u).val) _
 simp_rw [circleParam_val]
 change SmoothAt (fun t => Complex.exp (Complex.ofRealCLM (2*π*t)*Complex.I)) _
 exact .of_contDiff (by fun_prop)

lemma der_circleParam (t : ℝ) :
    HasDerivAt (fun x : ℝ => (circleParam x).val) ((circleParam t).val * ((↑(2*π : ℝ))*Complex.I))
      t := by
 simpa only [circleParam_val, mul_one] using ((((hasDerivAt_id' t).const_mul
         (2*π)).ofReal_comp).mul_const Complex.I).cexp

lemma smoothAt_circleParam.ambientDerivRule (t u : ℝ) :
    ambientDeriv circleParam t u = u • ((circleParam t).val * ((↑(2*π : ℝ))*Complex.I)) := by
 erw [←deriv_embed_apply, ambientDeriv_low, (der_circleParam t).hasFDerivAt.fderiv]
 rfl

lemma localDim_unitCircle (x : UnitCircle) : localDim x = 1 := by
 have e := localDim_unitSphere x
 rw[Complex.finrank_real_complex] at e;omega

lemma regularAt_circleParam (t : ℝ) : DifferentialTopology.RegularAt circleParam t := by
 refine ImmersionAt.regular_of_dim ⟨smoothAt_circleParam t, ?_⟩ (by rw[localDim_unitCircle, localDim_low];simp)
 intro v _ h
 rw [smoothAt_circleParam.ambientDerivRule, smul_eq_zero] at h
 exact h.resolve_right (mul_ne_zero (UnitSphere.coe_ne_zero _)
     (mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) Complex.I_ne_zero))

lemma circleParam_inj_Ico (x : ℝ) : InjOn circleParam (Ico x (x+1)) := by
 intro _ a _ b; exact (circleParam_eq_of_close (abs_lt.mpr (by constructor<;>linarith [a.1, a.2, b.1, b.2]))).mp

lemma circleParam_Ico (x : ℝ) (q : UnitCircle) : ∃t, t ∈ Ico x (x+1) ∧ circleParam t = q := by
 obtain ⟨y, rfl⟩ := circleParam_surj q
 obtain ⟨m, w, _⟩ := existsUnique_sub_zsmul_mem_Ico zero_lt_one y x
 refine ⟨_, w, circleParam_iff.mpr ⟨-m, ?_⟩⟩
 simp only [zsmul_eq_mul, Int.cast_neg]
 ring

def angle (a : ℝ) (z : UnitCircle) : ℝ := (circleParam_Ico a z).choose

lemma angle_mem (a : ℝ) (z : UnitCircle) : angle a z ∈ Ico a (a+1) :=
  (circleParam_Ico a z).choose_spec.1

@[simp] lemma circleParam_angle (a : ℝ) (z : UnitCircle) : circleParam (angle a z) = z :=
  (circleParam_Ico a z).choose_spec.2

lemma angle_circleParam {a : ℝ} (w : x ∈ Ico a (a+1)) : angle a (circleParam x) = x :=
 circleParam_inj_Ico a (angle_mem ..) w (circleParam_angle ..)

lemma smoothInverseAt_circleParam {a : ℝ} (w : x ∈ Ioo a (a+1)) :
    SmoothInverseAt circleParam (angle a) x := by
 obtain ⟨q, h⟩ := (regularAt_circleParam x).smoothInverseAt
 have e : angle a =ᶠ[𝓝 (circleParam x)] q := by
    have d:q (circleParam x)∈Ioo a (a+1):= by rw[h.left_apply];exact w
    filter_upwards [h.right, h.smooth_inverse.cont.eventually (isOpen_Ioo.mem_nhds d)] with v u p
    exact (congrArg (angle a) u).symm.trans (angle_circleParam ⟨p.1.le, p.2⟩)
 exact h.congr .rfl e

lemma angle_gt {a : ℝ} {z : UnitCircle} (e : z ≠ circleParam a) : angle a z ∈ Ioo a (a+1) :=
 ⟨(angle_mem ..).1.lt_of_ne fun h => e (by rw[h, circleParam_angle]), (angle_mem ..).2⟩

lemma regularAt_angle {a : ℝ} {z : UnitCircle} (e : z ≠ circleParam a) :
    DifferentialTopology.RegularAt (angle a) z := by
 rw[← circleParam_angle a z]
 exact (smoothInverseAt_circleParam (angle_gt e)).flip.regularAt

@[fun_prop] lemma smoothAt_angle {a : ℝ} {z : UnitCircle} (e : z ≠ circleParam a) :
    SmoothAt (angle a) z :=
  (regularAt_angle e).smoothAt

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]

variable {p q : X→UnitCircle} {z : X}

@[fun_prop] lemma smoothAt_ofReal (x : ℝ) : SmoothAt (fun y : ℝ => (y : ℂ)) x :=
  .lin Complex.ofRealCLM _

@[fun_prop] lemma smoothAt_re (x : ℂ) : SmoothAt Complex.re x := .lin Complex.reCLM _

@[fun_prop] lemma smoothAt_im (x : ℂ) : SmoothAt Complex.im x := .lin Complex.imCLM _

end

end OAI.Geometry.DifferentialTopology
