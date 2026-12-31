module

public import OAI.Analysis.Langlands.SchwartzAffine
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Slicing a Schwartz function
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Topology Filter
open scoped SchwartzMap ContDiff

namespace OAI.Analysis.Langlands

variable {X E F V W : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

private lemma slice_jet (f : 𝓢(X × E, V)) (x : X) (y : E) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun z ↦ f (x, z)) y‖ ≤ ‖iteratedFDeriv ℝ n f (x,y)‖ := by
  let L := ContinuousLinearMap.inr ℝ X E
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one (by simp [L, Prod.norm_def])
  have hc : ContDiff ℝ ∞ (fun a ↦ f ((x,0) + a)) :=
    (f.smooth ⊤).comp (contDiff_const.add contDiff_id)
  have h := norm_jet_comp_clm hc L n y
  rw [iteratedFDeriv_comp_add_left] at h
  simp only [Function.comp_def, L, ContinuousLinearMap.inr_apply, Prod.mk_add_mk,
    add_zero, zero_add] at h
  exact h.trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL))

/-- Slice fixing first variable. -/
def slice (f : 𝓢(X × E, V)) (x : X) : 𝓢(E, V) where
  toFun y := f (x,y)
  smooth' := by exact (f.smooth ⊤).comp (by fun_prop)
  decay' k n := by
    refine ⟨SchwartzMap.seminorm ℝ k n f, fun y ↦ ?_⟩
    have hy : ‖y‖ ≤ ‖(x,y)‖ := by simp [Prod.norm_def]
    exact le_trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hy k)
      (slice_jet f x y n) (norm_nonneg _) (by positivity)) (f.le_seminorm ℝ k n _)

@[simp] lemma slice_apply (f : 𝓢(X × E, V)) (x : X) (y : E) :
    slice f x y = f (x,y) := rfl

lemma schwartzBound_slice (f : 𝓢(X × E, V)) (x : X) (N k : ℕ) :
    ‖x‖ ^ k * schwartzBound N (slice f x) ≤ schwartzBound (k+N) f := by
  rcases (show 0 ≤ ‖x‖ ^ k by positivity).eq_or_lt with h|h
  · rw [← h, zero_mul]; positivity
  rw [← le_div_iff₀' h]
  refine schwartzBound_le_of_bound (by positivity) (fun i hi n hn y ↦ ?_)
  rw [le_div_iff₀' h, ← mul_assoc]
  have hp : ‖x‖ ^ k * ‖y‖ ^ i ≤ ‖(x,y)‖ ^ (k+i) := by
    rw [pow_add, Prod.norm_def]
    gcongr <;> simp
  refine (mul_le_mul hp (slice_jet f x y n) (norm_nonneg _) (by positivity)).trans ?_
  exact (f.le_seminorm ℝ (k+i) n _).trans
    (seminorm_le_schwartzBound (by omega) (by omega) f)

variable [FiniteDimensional ℝ E]

@[fun_prop] lemma continuous_slice {A : Type*} [TopologicalSpace A]
    {f : A → 𝓢(X × E, V)} (hf : Continuous f) {x : A → X} (hx : Continuous x) :
    Continuous fun a ↦ slice (f a) (x a) := by
  refine continuous_iff_continuousAt.mpr fun a ↦ tendsto_schwartz' (fun N ↦ ?_)
    (fun y ↦ (hf.eval (hx.prodMk continuous_const)).tendsto a)
  obtain ⟨C, hC⟩ := schwartzBound_eventually_le (hf.tendsto a) N
  refine ⟨C, hC.mono fun i hi ↦ le_trans ?_ hi⟩
  simpa using schwartzBound_slice (f i) (x i) N 0

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 V] [SMulCommClass ℝ 𝕜 V]

/-- Slice at a fixed `x`, as a continuous linear map. -/
def sliceCLM (x : X) : 𝓢(X × E, V) →L[𝕜] 𝓢(E, V) where
  toFun f := slice f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_slice continuous_id continuous_const

@[simp] lemma sliceCLM_apply (f : 𝓢(X × E, V)) (x : X) :
    sliceCLM 𝕜 x f = slice f x := rfl

end OAI.Analysis.Langlands
