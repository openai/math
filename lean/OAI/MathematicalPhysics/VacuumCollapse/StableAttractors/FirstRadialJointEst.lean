module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEJointIntegral
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Est.CalcEst
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEVariableIntegral

/-!
# Rules for `est` for `Joint`

`Joint k f p x` controls derivatives of each order `≤ k` near
`(p,x)`; differentiate only in the second variable, with joint
continuity including dependence on the first. The radial construction
uses this extensively to track parameter dependence of solutions.
Here we enable synthesis through the usual calculus operations.

Includes `JointEst.integral` for variable endpoint integrals and
`Joint.succ_of_deriv` for bootstrapping. The `est` rule for integrals
asks joint regularity also in the integration variable; if the
endpoints are fixed and avoiding that, use `joint_intervalIntegral`
directly.

```
example (a b : P → E → ℝ) (ha : Joint k a p x) (hb : Joint k b p x)
    {f : P → ℝ → ℝ} (hf : ∀ y, Joint k f p y) :
    Joint k (fun t y => ∫ v in a t y..b t y, f t (v * (a t y)^2)) p x := by
  est
```

Some side goals are `Continuous` for pure parameters (for local
continuity, supply a `Joint` fact manually via `joint_const_space`).
Composition rule changes spatial variable only, not the parameter;
for reparameterization use `Joint.param'` manually.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate FastAdditive
@[expose] public section
noncomputable section

open scoped Est

attribute [estimate f +k] Joint
attribute [est_weaken] Joint.of_le
attribute [est] Joint.prodMk Joint.fst Joint.snd Joint.add Joint.sub Joint.neg Joint.mul
  Joint.smul Joint.clm_apply
attribute [est high] joint_id joint_const
attribute [est low] Joint.comp
attribute [est 1] joint_const_param

namespace JointEst

open Set

variable {P E F : Type*} [TopologicalSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {k : ℕ∞} {p : P} {x : E}
  {f g : P → E → ℝ}

@[est 500] lemma param {f : P → F} (hf : Continuous f) :
    Joint k (fun t (_ : E) => f t) p x :=
  joint_const_space (.of_forall fun _ => hf.continuousAt)

@[est] lemma exp (hf : Joint k f p x) : Joint k (fun t y => Real.exp (f t y)) p x :=
  hf.post' contDiff_id.exp

@[est] lemma log (hf : Joint k f p x) (hz : f p x ≠ 0) :
    Joint k (fun t y => Real.log (f t y)) p x :=
  hf.post (contDiffAt_id.log hz)

@[est] lemma sqrt (hf : Joint k f p x) (hz : f p x ≠ 0) :
    Joint k (fun t y => Real.sqrt (f t y)) p x :=
  hf.post (contDiffAt_id.sqrt hz)

@[est] lemma inv (hf : Joint k f p x) (hz : f p x ≠ 0) :
    Joint k (fun t y => (f t y)⁻¹) p x :=
  hf.post (contDiffAt_id.inv hz)

@[est] lemma div (hf : Joint k f p x) (hg : Joint k g p x) (hz : g p x ≠ 0) :
    Joint k (fun t y => f t y / g t y) p x := by
  simp only [div_eq_mul_inv]
  exact hf.mul (inv hg hz)

@[est] lemma pow (hf : Joint k f p x) (n : ℕ) :
    Joint k (fun t y => f t y ^ n) p x :=
  hf.post' (contDiff_id.pow n)

@[est] lemma fderiv {f : P → E → F} (hf : Joint (k+1) f p x) :
    Joint k (fun t y => fderiv ℝ (f t) y) p x :=
  hf.fderiv le_rfl

@[est] lemma deriv {f : P → ℝ → F} {x : ℝ} (hf : Joint (k+1) f p x) :
    Joint k (fun t y => deriv (f t) y) p x :=
  (hf.fderiv le_rfl).clm_apply joint_const

/-- Variable-endpoint integral, by pulling the interval back to `[0,1]`. -/
@[est] lemma integral [CompleteSpace F] {f : P → E → ℝ → F} {a b : P → E → ℝ}
    (ha : Joint k a p x) (hb : Joint k b p x)
    (hf : ∀ z ∈ uIcc (a p x) (b p x),
      Joint k (fun t (y : E × ℝ) => f t y.1 y.2) p (x, z)) :
    Joint k (fun t y => ∫ v in a t y..b t y, f t y v) p x :=
  joint_intervalIntegral' ha hb hf

end JointEst

open Filter
open scoped Topology

/-- Successor rule using the one-dimensional derivative. -/
lemma Joint.succ_of_deriv {P F : Type*} [TopologicalSpace P]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ∞} {p : P} {x : ℝ} {f g : P → ℝ → F}
    (hf : Joint 0 f p x) (hg : Joint k g p x)
    (h : ∀ᶠ z in 𝓝 (p, x), HasDerivAt (f z.1) (g z.1 z.2) z.2) :
    Joint (k+1) f p x := by
  rw [joint_succ_iff]
  refine ⟨hf, h.mono fun _ hh => hh.differentiableAt, ?_⟩
  let L := ContinuousLinearMap.smulRightL ℝ ℝ F (.id ℝ ℝ)
  exact (hg.post' L.contDiff).congr (h.mono fun _ hh => hh.hasFDerivAt.fderiv)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
