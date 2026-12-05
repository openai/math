module

public import OAI.DifferentialTopology.OrthogonalSplitting
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The circle parametrized by turns and its local inverse. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

abbrev unitCircle := unitSphere ℂ

open scoped Real

/-- The unit circle parametrized in turns. -/
def circleParam (t : ℝ) : unitCircle := Real.fourierChar t

variable {x y : ℝ}

@[simp] lemma circleParam_zero : circleParam 0 = 1 := Real.fourierChar.map_zero_eq_one
@[simp] lemma circleParam_add (x y : ℝ) : circleParam (x+y) = circleParam x * circleParam y := Real.fourierChar.map_add_eq_mul ..
@[simp] lemma circleParam_neg (x : ℝ) : circleParam (-x) = (circleParam x)⁻¹ := Real.fourierChar.map_neg_eq_inv x

lemma circleParam_eq : circleParam x = circleParam y ↔ ∃ m : ℤ, x = y+m :=
 Circle.exp_eq_exp.trans <| by
   refine exists_congr (fun m : ℤ =>?_)
   rw [mul_comm (m : ℝ), ←mul_add, mul_right_inj' (show 2*π ≠ 0 from by positivity)]

lemma circleParam_iff : circleParam x = circleParam y ↔ ∃ m :
    ℤ, x-y = m := by simp_rw[circleParam_eq, sub_eq_iff_eq_add']

lemma circleParam_eq_of_close (h :|x-y|<1) : circleParam x = circleParam y ↔ x = y := by
 refine ⟨fun a =>?_, by rintro rfl; rfl⟩
 obtain ⟨m, e⟩ := circleParam_iff.mp a
 rw[e] at h
 have t :|m|<1 := by exact_mod_cast h
 rw [abs_lt] at t
 rw[← sub_eq_zero, e, show m = 0 by omega, Int.cast_zero]

@[simp] lemma circleParam_int (m : ℤ) : circleParam m = 1 := ((circleParam_eq (y := 0)).mpr ⟨m, by simp⟩).trans circleParam_zero
@[simp] lemma circleParam_one : circleParam 1 = 1 := by simpa only [Int.cast_one] using circleParam_int 1

lemma circleParam_inj_Icc (p : y<x+1) : InjOn circleParam (Icc x y) := by
 intro _ a _ b; exact (circleParam_eq_of_close (abs_lt.mpr (by constructor<;>linarith [a.1, a.2, b.1, b.2]))).mp
lemma circleParam_surj : Surjective circleParam := by
 intro z
 obtain ⟨a, h⟩ := Circle.exp_surjective z
 refine ⟨a/(2*π),?_⟩
 unfold circleParam Real.fourierChar; change Circle.exp _ = _
 rwa [show (2*π : ℝ)*(a/(2*π)) = a from by field_simp]

lemma circleParam_val (t : ℝ) : (circleParam t).val =
    Complex.exp ((2*π*t : ℝ)*Complex.I) := rfl

@[fun_prop] lemma smoothAt_circleParam (t : ℝ) : SmoothAt circleParam t := by
 refine SmoothAt.of_embed ?_; change SmoothAt (fun u => (circleParam u).val) _
 simp_rw [circleParam_val]
 change SmoothAt (fun t => Complex.exp (Complex.ofRealCLM (2*π*t)*Complex.I)) _
 exact .of_contDiff (by fun_prop)

lemma der_circleParam (t : ℝ) :
    HasDerivAt (fun x : ℝ => (circleParam x).val) ((circleParam t).val * ((↑(2*π : ℝ))*Complex.I)) t := by
 simpa only [circleParam_val, mul_one] using ((((hasDerivAt_id' t).const_mul (2*π)).ofReal_comp).mul_const Complex.I).cexp

@[tangent_differential] lemma smoothAt_circleParam.differentialRule (t u : ℝ) :
    differential circleParam t u = u • ((circleParam t).val * ((↑(2*π : ℝ))*Complex.I)) := by
 erw [←differential_comp_embed, differential_eq_fderiv, (der_circleParam t).hasFDerivAt.fderiv]
 rfl

lemma size_unitCircle (x : unitCircle) : localDim x = 1 := by
 have e := size_unitSphere x
 rw[Complex.finrank_real_complex] at e; omega
lemma localDiffeoAt_circleParam (t : ℝ) : LocalDiffeoAt circleParam t := by
 refine ImmersionAt.localDiffeoAt_of_dim_eq ⟨smoothAt_circleParam t,?_⟩ (by rw[size_unitCircle, localDim_eq_finrank]; simp)
 intro v _ h
 rw [smoothAt_circleParam.differentialRule, smul_eq_zero] at h
 exact h.resolve_right (mul_ne_zero (unitSphere.ne _) (mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) Complex.I_ne_zero))

lemma circleParam_inj_Ico (x : ℝ) : InjOn circleParam (Ico x (x+1)) := by
 intro _ a _ b; exact (circleParam_eq_of_close (abs_lt.mpr (by constructor<;>linarith [a.1, a.2, b.1, b.2]))).mp

lemma circleParam_Ico (x : ℝ) (q : unitCircle) : ∃ t, t ∈ Ico x (x+1) ∧ circleParam t = q := by
 obtain ⟨y, rfl⟩ := circleParam_surj q
 obtain ⟨m, w, _⟩ := existsUnique_sub_zsmul_mem_Ico zero_lt_one y x
 refine ⟨_, w, circleParam_iff.mpr ⟨-m,?_⟩⟩
 simp only [zsmul_eq_mul, Int.cast_neg]
 ring

/-- Angle in [a,a+1). -/
def argumentLift (a : ℝ) (z : unitCircle) : ℝ := (circleParam_Ico a z).choose
lemma argumentLift_mem (a : ℝ) (z : unitCircle) : argumentLift a z ∈ Ico a (a+1) :=
    (circleParam_Ico a z).choose_spec.1
@[simp] lemma circleParam_argumentLift (a : ℝ) (z : unitCircle) : circleParam (argumentLift a z) = z := (circleParam_Ico a z).choose_spec.2

lemma argumentLift_circleParam {a : ℝ} (w : x ∈ Ico a (a+1)) : argumentLift a (circleParam x) = x :=
 circleParam_inj_Ico a (argumentLift_mem ..) w (circleParam_argumentLift ..)

lemma inverseGerms_circleParam {a : ℝ} (w : x ∈ Ioo a (a+1)) : InverseGerms circleParam
    (argumentLift a) x := by
 obtain ⟨q, h⟩ := (localDiffeoAt_circleParam x).inverseGerms
 have e: argumentLift a =ᶠ[𝓝 (circleParam x)] q:=by
    have d : q (circleParam x) ∈ Ioo a (a+1) := by rw[h.leftInverse_apply]; exact w
    filter_upwards [h.rightInverseNear, h.inverseSmoothAt.continuousAt.eventually (isOpen_Ioo.mem_nhds d)] with v u p
    exact (congrArg (argumentLift a) u).symm.trans (argumentLift_circleParam ⟨p.1.le, p.2⟩)
 exact h.congrNear .rfl e

lemma argumentLift_gt {a : ℝ} {z : unitCircle} (e : z ≠ circleParam a) :
    argumentLift a z ∈ Ioo a (a+1) :=
 ⟨(argumentLift_mem ..).1.lt_of_ne fun h => e (by rw[h, circleParam_argumentLift]), (argumentLift_mem ..).2⟩

lemma localDiffeoAt_argumentLift {a : ℝ} {z : unitCircle} (e : z ≠ circleParam a) :
    LocalDiffeoAt (argumentLift a) z := by
 rw[← circleParam_argumentLift a z]
 exact (inverseGerms_circleParam (argumentLift_gt e)).flip.localDiffeoAt

@[fun_prop] lemma smoothAt_argumentLift {a : ℝ} {z : unitCircle} (e : z ≠ circleParam a) : SmoothAt (argumentLift a) z := (localDiffeoAt_argumentLift e).smoothAt

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]

variable {p q : X → unitCircle} {z : X}

@[fun_prop] lemma SmoothAt.circle_mul (a : SmoothAt p z) (b : SmoothAt q z) :
    SmoothAt (fun u => p u * q u) z :=.of_embed <|
 .if' (f := fun u => (p u).val * (q u).val) (by rfl) (a.thenComp (.sphere_inclusion _)|>.mul (b.thenComp (.sphere_inclusion _)))
@[fun_prop] lemma SmoothAt.unitCircle_inv (x : unitCircle) : SmoothAt Inv.inv x := by
 apply SmoothAt.of_embed; change SmoothAt (fun x : unitCircle => x.val⁻¹) _
 exact (.sphere_inclusion x : SmoothAt Subtype.val x).recip (unitSphere.ne x)

@[fun_prop] lemma smoothAt_ofReal (x : ℝ) : SmoothAt (fun y : ℝ => (y : ℂ)) x :=.lin Complex.ofRealCLM _
@[fun_prop] lemma smoothAt_re (x : ℂ) : SmoothAt Complex.re x :=.lin Complex.reCLM _
@[fun_prop] lemma smoothAt_im (x : ℂ) : SmoothAt Complex.im x :=.lin Complex.imCLM _

@[tangent_differential] lemma smoothAt_ofReal.differentialRule (x t : ℝ) : differential (fun y : ℝ => (y : ℂ)) x t = (t : ℂ) := differential_apply_lin Complex.ofRealCLM ..
@[tangent_differential] lemma smoothAt_re.differentialRule (x v : ℂ) : differential Complex.re x v = v.re := differential_apply_lin Complex.reCLM ..
@[tangent_differential] lemma smoothAt_im.differentialRule (x v : ℂ) : differential Complex.im x v = v.im := differential_apply_lin Complex.imCLM ..

end DifferentialTopology

end

end

end OAI
