module

public import OAI.DifferentialTopology.Handles.WhitneyDisk.Bigon
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace OAI

@[expose] public section

/-! Diffeomorphism of the plane onto the open lens, product over its first coordinate. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles.WhitneyDisk

def sigmoid (x : ℝ) := Real.exp x / (1+Real.exp x)
def logit (x : ℝ) := Real.log (x/(1-x))
@[simp] lemma logit_sigmoid (x) : logit (sigmoid x) = x := by
 unfold logit sigmoid
 rw[show _/(1- _) = Real.exp x by field_simp; ring, Real.log_exp]
lemma sigmoid_logit {x : ℝ} (h : x ∈ Ioo 0 1) : sigmoid (logit x) = x := by
 unfold sigmoid logit
 have v : 0<1-x := sub_pos.mpr h.2
 rw[Real.exp_log (div_pos h.1 v)]
 field_simp
 ring
lemma sigmoid_mem_unitInterval (x) : sigmoid x ∈ Ioo 0 1 :=
 ⟨by unfold sigmoid; positivity, (div_lt_one (by positivity)).mpr <|lt_add_of_pos_left _ one_pos⟩
@[simp] lemma sigmoid_zero : sigmoid 0 = 1/2 := by unfold sigmoid; norm_num
lemma sigmoid_half {x} (v : 1/2<sigmoid x) : 0<x := by
 unfold sigmoid at v
 rw [←Real.one_lt_exp_iff]
 linarith [(lt_div_iff₀ (show 0<1+Real.exp x from by positivity)).mp v]
@[fun_prop] lemma smoothAt_sigmoid (x) : SmoothAt sigmoid x := SmoothAt.of_contDiff (by unfold sigmoid; fun_prop (disch := intros; positivity))
@[fun_prop] lemma smoothAt_logit {x} (h : x ∈ Ioo 0 1) : SmoothAt logit x := smoothAt_iff.mpr
   ((isOpen_Ioo.eventually_mem h).mono fun z ht => by
      have p := sub_pos.mpr ht.2
      have := ht.1
      unfold logit; fun_prop (disch := positivity))

def signedSigmoid (x : ℝ) := 2*sigmoid x-1
def inverseSignedSigmoid (t : ℝ) := logit ((1+t)/2)
@[simp] lemma signedSigmoid_zero : signedSigmoid 0 = 0 := by simp [signedSigmoid]
lemma signedSigmoid_sq_lt_one (x) : signedSigmoid x ^2<1 := by
 have i := sigmoid_mem_unitInterval x
 unfold signedSigmoid; nlinarith [i.1, i.2]
lemma signedSigmoid_inverse {t} (h : t^2<1) : signedSigmoid (inverseSignedSigmoid t) = t := by
 unfold signedSigmoid inverseSignedSigmoid; rw[sigmoid_logit ⟨by nlinarith, by nlinarith⟩]; ring
@[simp] lemma inverse_signedSigmoid (x) : inverseSignedSigmoid (signedSigmoid x) = x := by simp [inverseSignedSigmoid, signedSigmoid]

def relativeHeight (z : ℂ) := (z.im-z.re^2)/(1-z.re^2)
def planeToBigon (x : ℂ) :=
    toComplex (signedSigmoid x.re) ((signedSigmoid x.re)^2+(1-(signedSigmoid x.re)^2)*sigmoid x.im)
def bigonToPlane (z : ℂ) := toComplex (inverseSignedSigmoid z.re) (logit (relativeHeight z))
lemma relativeHeight_in {z} (h : z ∈ openBigon) : relativeHeight z ∈ Ioo 0 1 := by
 obtain ⟨a, b⟩ := h
 have v := sub_pos.mpr (a.trans b)
 exact ⟨div_pos (sub_pos.mpr a) v, (div_lt_one v).mpr (by linarith)⟩
lemma planeToBigon_in (x) : planeToBigon x ∈ openBigon := by
 simp only [planeToBigon, openBigon, mem_ofPred_eq, toComplex_im, toComplex_re]
 have h := sigmoid_mem_unitInterval x.im
 constructor
 · exact lt_add_of_pos_right _ (mul_pos (sub_pos.mpr (signedSigmoid_sq_lt_one _)) h.1)
 have := mul_lt_mul_of_pos_left h.2 (sub_pos.mpr (signedSigmoid_sq_lt_one x.re)); linarith

@[simp] lemma relativeHeight_planeToBigon (x) : relativeHeight (planeToBigon x) = sigmoid x.im := by

 simp [relativeHeight, planeToBigon, mul_div_cancel_left₀ _ (sub_pos.mpr (signedSigmoid_sq_lt_one x.re)).ne']
@[simp] lemma bigonToPlane_planeToBigon (x) : bigonToPlane (planeToBigon x) = x := by
 simp only [bigonToPlane, relativeHeight_planeToBigon, logit_sigmoid]
 simp [planeToBigon]
lemma planeToBigon_bigonToPlane {z} (h : z ∈ openBigon) : planeToBigon (bigonToPlane z) = z := by
 have l := h.1.trans h.2
 apply Complex.ext
 · simp [planeToBigon, bigonToPlane, signedSigmoid_inverse l]
 simp [planeToBigon, bigonToPlane, signedSigmoid_inverse l, sigmoid_logit (relativeHeight_in h)]
 unfold relativeHeight
 have := sub_pos.mpr l
 field_simp
 ring
@[fun_prop] lemma smoothAt_signedSigmoid (x) : SmoothAt signedSigmoid x := by unfold signedSigmoid; fun_prop
@[fun_prop] lemma smoothAt_planeToBigon (x) : SmoothAt planeToBigon x := by unfold planeToBigon; fun_prop
lemma smoothAt_inverseSignedSigmoid {t} (h : t^2<1) : SmoothAt inverseSignedSigmoid t :=
   (SmoothAt.thenComp (f := fun t => (1+t)/2) (by fun_prop (disch := norm_num)) <|
         smoothAt_logit (show (1+t)/2 ∈ Ioo 0 1 from ⟨by nlinarith, by nlinarith⟩))
@[fun_prop] lemma smoothAt_bigonToPlane {z} (h : z ∈ openBigon) : SmoothAt bigonToPlane z := by
 have v : SmoothAt relativeHeight z := by
   have : 1-z.re^2 ≠ 0 := (sub_pos.mpr (h.1.trans h.2)).ne'
   unfold relativeHeight
   fun_prop (disch := assumption)
 exact smoothAt_toComplex ((show SmoothAt Complex.re z by fun_prop).thenComp (smoothAt_inverseSignedSigmoid (h.1.trans h.2)))
       (v.thenComp (smoothAt_logit (relativeHeight_in h)))
lemma diffeoOn_planeToBigon (K) : DiffeoOn planeToBigon K :=
 ⟨fun x _ => LeftInverseGerm.immersionAt (g := bigonToPlane) (f := planeToBigon) (x := x) ⟨smoothAt_planeToBigon _, smoothAt_bigonToPlane (planeToBigon_in _),

   Eventually.of_forall bigonToPlane_planeToBigon⟩|>.localDiffeoAt_of_dim_eq (by simp),
  (show LeftInverse bigonToPlane planeToBigon from bigonToPlane_planeToBigon).injective.injOn⟩

end DifferentialTopology.Handles.WhitneyDisk

end

end

end OAI
