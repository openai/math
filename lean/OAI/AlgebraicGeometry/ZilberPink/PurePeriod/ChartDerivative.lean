module

public import OAI.AlgebraicGeometry.ZilberPink.AG.ChartDeriv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Derivatives in charts by testing on curves
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence Analytic
open Matrix Set Filter Topology
open AG

variable {X I : Type} [TopologicalSpace X]

section Defs

/-- The coefficient of a log vector field. -/
def spoke [DecidableEq I] (b : Finset I) (i : I) (u : I → ℂ) :=
  if i ∈ b then u i else 1

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [DecidableEq I] [Fintype I]

/-- Coordinate derivative. -/
def ax (z : X → I → ℂ) (i : I) (f : X → E) (x : X) :=
  chartDeriv z f x (Pi.single i 1)

/-- Log coordinate derivative. -/
def wheel (z : X → I → ℂ) (b : Finset I) (i : I) (f : X → E) (x : X) :=
  spoke b i (z x) • ax z i f x

lemma chartDeriv_single (z : X → I → ℂ) (f : X → E) (x : X) (i) (a) :
    chartDeriv z f x (Pi.single i a) = a • ax z i f x := by
  rw [ax, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]

lemma wheel_eq (z : X → I → ℂ) (b) (i) (f : X → E) (x) :
    wheel z b i f x = chartDeriv z f x (Pi.single i (spoke b i (z x))) :=
  (chartDeriv_single ..).symm

end Defs

variable [Plots X] [Fintype I] {z : X → I → ℂ}

lemma curve {x} (hz : HolIsoAt z x) (v : I → ℂ) :
    ∃ c : ℂ → X, c 0 = x ∧ HolAt c 0 ∧ HasDerivAt (fun t => z (c t)) v 0 := by
  let f (t : ℂ) := z x + t • v
  have e : f 0 = z x := by simp [f]
  have hf : HolAt f 0 := holAt_iff.mpr (by unfold f; fun_prop)
  refine ⟨fun t => localInv z x (f t), by simp only [e,localInv_apply hz],
    (e.symm ▸ (holIsoAt_localInv hz).holAt : HolAt (localInv z x) (f 0)).comp hf, ?_⟩
  have d : HasDerivAt f v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℂ)).smul_const v).const_add (z x)
  exact d.congr_of_eventuallyEq ((localInv_right hz).comp_tendsto (e ▸ hf.continuousAt.tendsto))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [Plots E] [IsHolModel E] [CompleteSpace E]

lemma along {c : ℂ → X} (hz : HolIsoAt z (c 0)) (hc : HolAt c 0) {v}
    (hv : HasDerivAt (fun t => z (c t)) v 0) {f : X → E} (hf : HolAt f (c 0)) :
    HasDerivAt (fun t => f (c t)) (chartDeriv z f (c 0) v) 0 :=
  ((hasFDerivAt_chartDeriv hz hf).comp_hasDerivAt (l := f ∘ localInv z (c 0)) _ hv).congr_of_eventuallyEq
    (((localInv_left hz).symm.fun_comp f).comp_tendsto hc.continuousAt)

end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
