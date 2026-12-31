module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Minus.KernelLT
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.KernelTilt
import OAI.Analysis.Langlands.LaplaceConvolution
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RapidTools

/-!
# Compact mollification
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio


namespace Minus

open Analysis.Langlands

open Complex MeasureTheory Set
open scoped ComplexOrder

open Real (smoothTransition)
open scoped ContDiff

def base (x : ℝ) := smoothTransition (1 - (1000*x)^2)
def cloud (x : ℝ) : ℂ := base x

lemma base_smooth : ContDiff ℝ ∞ base := Real.smoothTransition.contDiff.comp (by fun_prop)

lemma base_support {x} (hx : base x ≠ 0) : x ∈ Icc (-0.001) 0.001 := by
  have h : 0 < 1 - (1000*x)^2 := lt_of_not_ge fun le => hx
    (Real.smoothTransition.zero_of_nonpos le)
  constructor
  · nlinarith [sq_nonneg (1000*x+1)]
  · nlinarith [sq_nonneg (1000*x-1)]

lemma cloud_rapid (a δ) : Rapid (tilt a δ) cloud :=
  Rapid.compact (ofRealCLM.contDiff.comp base_smooth)
    (by unfold tilt cone; fun_prop)
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc (fun x hx =>
      base_support (fun h => hx (by simp [cloud,h]))))

lemma cloud_neg (x) : cloud (-x) = cloud x := by simp [cloud,base]

lemma cloud_pos (a : ℝ) : 0 < laplace cloud a := by
  let f x := Real.exp (a*x) * base x
  have c : Continuous f := (show Continuous (fun x => Real.exp (a*x)) by fun_prop).mul
    base_smooth.continuous
  have k : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc (fun x hx =>
      base_support (fun h => hx (by simp [f,h])))
  have e : laplace cloud a = ↑(∫ x, f x) := by
    simp [laplace,cloud,f,← integral_complex_ofReal]
  rw [e]
  exact_mod_cast integral_pos_of_integrable_nonneg_nonzero (μ := volume) (x := 0) c
    (c.integrable_of_hasCompactSupport k)
    (fun x => mul_nonneg (by positivity) (Real.smoothTransition.nonneg _)) (by simp [f,base])

def ray (x : ℝ) : ℝ := ∫ y, term y * base (x-y)

lemma ray_eq : (fun x => (ray x : ℂ)) = fun x => ∫ y, term y * cloud (x-y) := by
  funext x
  simp [cloud,ray,← integral_complex_ofReal]

lemma ray_sign {x} (hx : 0.541 ≤ x) : ray x ≤ 0 := by
  refine integral_nonpos (fun y => ?_)
  by_cases h : base (x-y) = 0
  · simp [h]
  exact mul_nonpos_of_nonpos_of_nonneg (term_sign (by linarith [(base_support h).2]))
    (Real.smoothTransition.nonneg _)

lemma ray_rapid : Rapid (tilt 1 (1/2)) (fun x => (ray x : ℂ)) := by
  rw [ray_eq]
  exact rapid_conv (termLT (by norm_num)).1 (termLT (by norm_num)).1 (by norm_num)
    (cloud_rapid _ _)

lemma ray_lt {z : ℂ} (hz : 0 < z.re) :
    laplace (fun x => (ray x : ℂ)) z = kernel z * laplace cloud z := by
  rw [ray_eq, ← (termLT hz).2]
  exact laplace_mul_convolution (termLT hz).1 ((cloud_rapid _ _).li one_pos le_rfl)

end Minus

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
