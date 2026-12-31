module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.HK.Q1HKExtra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.HK.Q1HK
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Differentiating the constraints on an actual curve of fields

The derivative follows at a point as soon as the lower and principal
jets differentiate there. Use this on straight lines (`Covariance`),
or deduce jet differentiation from regularity in space and parameter
(`dphi_deriv`, used constructing the closed right inverse).
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.HK

set_option autoImplicit false
open scoped Accelerate FastAdditive
open Filter Topology

section Partial

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {t : ℝ} {x : X 3} {f : ℝ → X 3 → E} {g : X 3 → E}

private theorem deriv_pd (i : Fin 3)
    (hf : CAt 2 (Function.uncurry f) (t, x))
    (hf' : ∀ᶠ y in 𝓝 x, HasDerivAt (fun s => f s y) (g y) t) :
    HasDerivAt (fun s => pd i (f s) x) (pd i g x) t := by
  have hg : g =ᶠ[𝓝 x] fun y => pd () (fun s => f s y) t := hf'.mono fun _ h => h.deriv.symm
  rw [pd_congr i hg, ← pd_interchange f hf]
  exact (hf.pd_snd i le_rfl).left.diff1.hasDerivAt

private theorem deriv_pd_pd (i j : Fin 3)
    (hf : CAt 3 (Function.uncurry f) (t, x))
    (hf' : ∀ᶠ y in 𝓝 x, HasDerivAt (fun s => f s y) (g y) t) :
    HasDerivAt (fun s => pd i (pd j (f s)) x) (pd i (pd j g) x) t := by
  refine deriv_pd i (hf.pd_snd j le_rfl) ?_
  filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id) (hf.ev (by simp)),
    eventually_eventually_nhds.mpr hf'] with y hy hy'
  change CAt 3 (Function.uncurry f) (t, y) at hy
  exact deriv_pd j (hy.lower (by decide)) hy'

end Partial

variable (Λ : ℝ) {t : ℝ} {x : X 3} {v : ℝ → CData (X 3)} {dv : CData (X 3)}

theorem dphi_deriv_of_jet (hp : 0 < ((v t).1 x).det)
    (hJ : HasDerivAt (fun s => valJet (v s) x) (valJet dv x) t)
    (hL : HasDerivAt (fun s => L (v s) x) (L dv x) t) :
    HasDerivAt (fun s => phi Λ (v s) x) (dphi Λ (v t) dv x) t := by
  have hN : CAt ⊤ (Function.uncurry (N Λ)) (valJet (v t) x) :=
    (smooth_N hp Λ (jet (v t) x)).chain
      (f := fun j => (Λ, j)) (contDiffAt_const.prodMk contDiffAt_id)
  have h := (hN.diff le_top).hasFDerivAt.comp_hasDerivAt t (f := fun s => valJet (v s) x) hJ
  exact hL.add h

/-- Linearization gives the pointwise derivative along curves. -/
theorem dphi_deriv
    (hp : 0 < ((v t).1 x).det)
    (hH : CAt 3 (fun z : ℝ × X 3 => (v z.1).1 z.2) (t, x))
    (hK : CAt 2 (fun z : ℝ × X 3 => (v z.1).2 z.2) (t, x))
    (dH : ∀ᶠ y in 𝓝 x, HasDerivAt (fun s => (v s).1 y) (dv.1 y) t)
    (dK : ∀ᶠ y in 𝓝 x, HasDerivAt (fun s => (v s).2 y) (dv.2 y) t) :
    HasDerivAt (fun s => phi Λ (v s) x) (dphi Λ (v t) dv x) t := by
  have hJ : HasDerivAt (fun s => valJet (v s) x) (valJet dv x) t := by
    refine dH.self_of_nhds.prodMk (HasDerivAt.prodMk ?_ dK.self_of_nhds)
    exact hasDerivAt_pi.mpr fun i =>
      deriv_pd i (f := fun s => (v s).1) (hH.lower (by decide)) dH
  have hL : HasDerivAt (fun s => L (v s) x) (L dv x) t := by
    refine HasDerivAt.prodMk ?_ (hasDerivAt_pi.mpr ?_)
    · apply HasDerivAt.fun_sum
      intro i _
      apply HasDerivAt.fun_sum
      intro j _
      exact hasDerivAt_pi.mp (hasDerivAt_pi.mp
        (deriv_pd_pd i j (f := fun s => (v s).1) hH dH) i) j
    · intro i
      apply HasDerivAt.fun_sum
      intro j _
      exact hasDerivAt_pi.mp (hasDerivAt_pi.mp
        (deriv_pd j (f := fun s => (v s).2) hK dK) i) j
  exact dphi_deriv_of_jet Λ hp hJ hL

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.HK
