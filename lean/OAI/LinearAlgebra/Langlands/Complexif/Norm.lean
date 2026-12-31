module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import OAI.LinearAlgebra.Langlands.Complexif.ComplexificationBasic

/-!
# Normed complexification

Norm via the identification with real operators out of ℂ.
-/

@[expose] public section

noncomputable section

namespace OAI.LinearAlgebra.Langlands
namespace Complexif

variable {E F V : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F] [SeminormedAddCommGroup V] [NormedSpace ℂ V]

/-- Real-linear operator taking `z` to real part after multiplying by `z`. -/
def op : Complexif E →+ ℂ →L[ℝ] E where
  toFun x := Complex.reCLM.smulRight x.re - Complex.imCLM.smulRight x.im
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [smul_add]; abel

lemma op_apply (x : Complexif E) (z : ℂ) : op x z = (z • x).re := rfl

lemma op_injective : Function.Injective (op (E := E)) := by
  intro x y h
  have he (z : ℂ) := DFunLike.congr_fun h z
  ext
  · simpa [op_apply] using he 1
  · simpa [op_apply] using he Complex.I

instance : SeminormedAddCommGroup (Complexif E) :=
  SeminormedAddCommGroup.induced _ _ op

instance {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] :
    NormedAddCommGroup (Complexif E') :=
  NormedAddCommGroup.induced _ _ op op_injective

lemma norm_op (x : Complexif E) : ‖op x‖ = ‖x‖ := rfl

instance : NormedSpace ℂ (Complexif E) where
  toModule := inferInstance
  norm_smul_le z x := by
    rw [← norm_op]
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    intro w
    rw [op_apply, smul_smul, ← op_apply]
    apply (op x).le_opNorm _ |>.trans
    rw [norm_op, norm_mul]
    exact le_of_eq (by ring)

lemma norm_re_le (x : Complexif E) : ‖x.re‖ ≤ ‖x‖ := by
  simpa [op_apply, norm_op] using (op x).le_opNorm 1

lemma norm_im_le (x : Complexif E) : ‖x.im‖ ≤ ‖x‖ := by
  simpa [op_apply, norm_op] using (op x).le_opNorm Complex.I

@[simp]
lemma norm_incl (x : E) : ‖incl x‖ = ‖x‖ := by
  apply le_antisymm _ (norm_re_le (incl x))
  rw [← norm_op]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro z
  simpa [op_apply, norm_smul, mul_comm] using
    mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm z) (norm_nonneg x)

lemma norm_le (x : Complexif E) : ‖x‖ ≤ ‖x.re‖ + ‖x.im‖ := by
  simpa [x.re_add_im, norm_smul] using norm_add_le (incl x.re) (Complex.I • incl x.im)

/-- Real component. -/
def reL : Complexif E →L[ℝ] E :=
  reLM.mkContinuous 1 (fun x => by rw [one_mul]; exact x.norm_re_le)

/-- Imaginary component. -/
def imL : Complexif E →L[ℝ] E :=
  imLM.mkContinuous 1 (fun x => by rw [one_mul]; exact x.norm_im_le)

/-- Inclusion. -/
def inclL : E →L[ℝ] Complexif E :=
  incl.mkContinuous 1 (by simp)

@[continuity, fun_prop] lemma continuous_re : Continuous (re (E := E)) := reL.continuous
@[continuity, fun_prop] lemma continuous_im : Continuous (im (E := E)) := imL.continuous
@[continuity, fun_prop] lemma continuous_incl : Continuous (incl (E := E)) := inclL.continuous

lemma continuous_of {X : Type*} [TopologicalSpace X] {f : X → Complexif E}
    (hr : Continuous fun x => (f x).re) (hi : Continuous fun x => (f x).im) :
    Continuous f := by
  have h := (continuous_incl.comp hr).add (continuous_incl.comp hi |>.const_smul Complex.I)
  exact h.congr (fun x => (f x).re_add_im)

/-- Identification with pairs as a real topological vector space. -/
def pairL : Complexif E ≃L[ℝ] E × E where
  toEquiv := pair
  map_add' _ _ := rfl
  map_smul' _ _ := Prod.ext (real_smul_re ..) (real_smul_im ..)
  continuous_toFun := continuous_re.prodMk continuous_im
  continuous_invFun := continuous_of continuous_fst continuous_snd

instance [T0Space E] : T0Space (Complexif E) :=
  pairL.toHomeomorph.symm.t0Space

instance [CompleteSpace E] : CompleteSpace (Complexif E) :=
  (completeSpace_congr (e := (pairL (E := E)).toEquiv)
    (pairL (E := E)).isUniformEmbedding).mpr inferInstance

/-- Complexification of a real operator. -/
def mapL (f : E →L[ℝ] F) : Complexif E →L[ℂ] Complexif F where
  toLinearMap := map f.toLinearMap
  cont := continuous_of (f.continuous.comp continuous_re) (f.continuous.comp continuous_im)

/-- Extension of a real operator to a complex space. -/
def liftL (f : E →L[ℝ] V) : Complexif E →L[ℂ] V where
  toLinearMap := lift f.toLinearMap
  cont := (f.continuous.comp continuous_re).add
    ((f.continuous.comp continuous_im).const_smul Complex.I)

lemma liftL_apply (f : E →L[ℝ] V) (x : Complexif E) :
    liftL f x = f x.re + Complex.I • f x.im := rfl

end Complexif
end OAI.LinearAlgebra.Langlands
