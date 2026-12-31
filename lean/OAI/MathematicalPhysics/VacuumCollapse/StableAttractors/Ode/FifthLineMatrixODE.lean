module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEDefs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Linear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Coeff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFirstZero -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

/-!
# Fundamental matrix

A wrapper of `Ode.prop` for use with real matrix coefficients, including
their ODE action on complex vectors (wave amplitudes). The time-dependent
coefficient is continuous **near** the interval between s and t (either order).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode

set_option autoImplicit false

public section
noncomputable section

open Set MeasureTheory
open scoped Topology Matrix Matrix.Norms.Elementwise
open scoped Accelerate

variable {ι : Type*} [Fintype ι]

/-- Coefficient continuous near the interval. -/
@[expose] def MatCoeff (A : ℝ → Matrix ι ι ℝ) (s t : ℝ) :=
  ∀ r ∈ uIcc s t, ContDiffAt ℝ 0 A r

variable {A : ℝ → Matrix ι ι ℝ} {s t u : ℝ}

theorem MatCoeff.symm (h : MatCoeff A s t) : MatCoeff A t s := by
  unfold MatCoeff; rw [uIcc_comm]; exact h

theorem MatCoeff.mono (h : MatCoeff A s t) {s' t' : ℝ} (hs : s' ∈ uIcc s t)
    (ht : t' ∈ uIcc s t) : MatCoeff A s' t' :=
  fun _ hr => h _ (uIcc_subset_uIcc hs ht hr)

variable [DecidableEq ι]

/-- Matrix to continuous-linear map. -/
@[expose] def asCLM : Matrix ι ι ℝ ≃L[ℝ] ((ι → ℝ) →L[ℝ] (ι → ℝ)) :=
  (Matrix.toLin'.trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv

/-- Advance from time `s` to `t` under `y' = A y`. -/
@[expose] def matProp (A : ℝ → Matrix ι ι ℝ) (s t : ℝ) : Matrix ι ι ℝ :=
  asCLM.symm (prop (fun r => asCLM (A r)) s t)

lemma asCLM_prop : asCLM (matProp A s t) = prop (fun r => asCLM (A r)) s t :=
  asCLM.apply_symm_apply _

@[simp] theorem matProp_self : matProp A s s = 1 := by
  apply asCLM.injective
  rw [asCLM_prop, prop_self]
  apply ContinuousLinearMap.ext; exact fun v => (Matrix.one_mulVec v).symm

private lemma asCLM_mul (A B : Matrix ι ι ℝ) :
    asCLM (A * B) = (asCLM A).comp (asCLM B) :=
  ContinuousLinearMap.ext fun v => (Matrix.mulVec_mulVec v A B).symm

private lemma lift_deriv {f : ℝ → Matrix ι ι ℝ} {v : Matrix ι ι ℝ} {r : ℝ}
    (h : HasDerivAt (fun x => asCLM (f x)) (asCLM v) r) :
    HasDerivAt f v r := by
  have g : HasDerivAt (fun x => asCLM.symm (asCLM (f x))) (asCLM.symm (asCLM v)) r :=
    (asCLM (ι := ι)).symm.hasFDerivAt.comp_hasDerivAt r h
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using g

namespace MatCoeff

variable (h : MatCoeff A s t)
include h

private lemma coeff : Coeff (fun r => asCLM (A r)) s t :=
  fun _ hr => (asCLM (ι := ι)).contDiff.contDiffAt.comp _ (h _ hr)

theorem deriv_right : HasDerivAt (matProp A s) (A t * matProp A s t) t := by
  apply lift_deriv
  simp only [asCLM_mul, asCLM_prop]
  exact h.coeff.hasDerivAt

theorem deriv_left : HasDerivAt (fun r => matProp A r t) (-(matProp A s t * A s)) s := by
  apply lift_deriv
  simp only [map_neg, asCLM_mul, asCLM_prop]
  exact h.coeff.hasDerivAt_left

theorem prop_trans (h' : MatCoeff A t u) : matProp A t u * matProp A s t = matProp A s u := by
  apply asCLM.injective
  rw [asCLM_mul, asCLM_prop, asCLM_prop, asCLM_prop, h.coeff.prop_trans h'.coeff]

theorem continuousAt : ContinuousAt (Function.uncurry (matProp A)) (s, t) :=
  asCLM.symm.continuous.continuousAt.comp h.coeff.continuousAt

/-- Duhamel representation of a solution. -/
theorem duhamel {f g : ℝ → ι → ℝ}
    (hg : IntervalIntegrable g volume s t)
    (hf : ∀ r ∈ uIcc s t, HasDerivWithinAt f (A r *ᵥ f r + g r) (uIcc s t) r) :
    f t = matProp A s t *ᵥ f s + ∫ r in s..t, matProp A r t *ᵥ g r := by
  simpa only [← asCLM_prop] using! h.coeff.duhamel hg hf

-- begin internal
-- Identify on complex vectors by differentiating the same fundamental matrix.

private def cx : Matrix ι ι ℝ →L[ℝ] (ι → ℂ) →L[ℝ] (ι → ℂ) :=
  let complexify : Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℂ :=
    Complex.ofRealCLM.toLinearMap.mapMatrix
  let mv : Matrix ι ι ℂ →ₗ[ℂ] ((ι → ℂ) →ₗ[ℂ] (ι → ℂ)) :=
    Matrix.toLin'.toLinearMap
  LinearMap.toContinuousBilinearMap <|
    LinearMap.restrictScalarsₗ ℝ ℂ (ι → ℂ) (ι → ℂ) ℝ ∘ₗ
      mv.restrictScalars ℝ ∘ₗ complexify

private lemma cx_coeff : Coeff (fun r => cx (A r)) s t :=
  fun _ hr => (cx (ι := ι)).contDiff.contDiffAt.comp _ (h _ hr)

private lemma cx_prop (x : ι → ℂ) :
    cx (matProp A s t) x = prop (fun r => cx (A r)) s t x := by
  let f r := cx (matProp A s r) x
  have e : f s = x := by
    change (matProp A s s).map Complex.ofReal *ᵥ x = x
    rw [matProp_self, Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one, Matrix.one_mulVec]
  change f t = _
  rw [h.cx_coeff.eq_prop_apply (f := f), e]
  intro r hr
  apply HasDerivAt.hasDerivWithinAt
  change HasDerivAt f ((A r).map Complex.ofRealHom *ᵥ (matProp A s r).map Complex.ofRealHom *ᵥ x) r
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul (f := Complex.ofRealHom)]
  exact ((ContinuousLinearMap.apply ℝ _ x).comp cx).hasFDerivAt.comp_hasDerivAt _
    (h.mono left_mem_uIcc hr).deriv_right

private lemma cx_f (g : ℝ → ι → ℂ) (x : ι → ℂ) :
    (matProp A s t).map Complex.ofReal *ᵥ x +
      (∫ r in s..t, (matProp A r t).map Complex.ofReal *ᵥ g r) =
    prop (fun r => cx (A r)) s t x + ∫ r in s..t, prop (fun r => cx (A r)) r t (g r) :=
  congrArg₂ _ (h.cx_prop x)
    (intervalIntegral.integral_congr fun _ hr => (h.mono hr right_mem_uIcc).cx_prop _)

-- end internal

/-- Complex Duhamel representation using the same real fundamental matrix. -/
theorem duhamelC {f g : ℝ → ι → ℂ}
    (hg : IntervalIntegrable g volume s t)
    (hf : ∀ r ∈ uIcc s t,
      HasDerivWithinAt f ((A r).map Complex.ofReal *ᵥ f r + g r) (uIcc s t) r) :
    f t = (matProp A s t).map Complex.ofReal *ᵥ f s +
      ∫ r in s..t, (matProp A r t).map Complex.ofReal *ᵥ g r := /-impl-/ by
  rw [h.cx_f]
  exact h.cx_coeff.duhamel hg hf

/-- Complex Duhamel formula solves the ODE. -/
theorem derivC {g : ℝ → ι → ℂ} (hg : ∀ r ∈ uIcc s t, ContDiffAt ℝ 0 g r) (x : ι → ℂ) :
    let f := fun u => (matProp A s u).map Complex.ofReal *ᵥ x +
      ∫ r in s..u, (matProp A r u).map Complex.ofReal *ᵥ g r
    HasDerivAt f ((A t).map Complex.ofReal *ᵥ f t + g t) t := /-impl-/ by
  have c : ∀ᶠ u in 𝓝 t, MatCoeff A s u :=
    eventually_all_uIcc continuousAt_const continuousAt_id fun _ hr =>
      continuousAt_snd.eventually ((h _ hr).eventually (by decide))
  intro f
  rw [show f t = _ from h.cx_f g x]
  refine (h.cx_coeff.duhamel_hasDerivAt hg x).congr_of_eventuallyEq ?_
  exact c.mono fun _ H => H.cx_f g x

end MatCoeff

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode
