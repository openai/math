module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.ChartDerivativeOps
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Some more derivative rules
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence Analytic
open Matrix Set Filter Topology
open AG
variable {X I : Type} [TopologicalSpace X] [Fintype I] {x : X} {z : X → I → ℂ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

variable [Plots X] [NormedSpace ℝ E] [Plots E] [IsHolModel E] [CompleteSpace E] {f g : X → E}

lemma chart_add (hz : HolIsoAt z x) (hf : HolAt f x) (hg : HolAt g x) (v) :
    chartDeriv z (fun y => f y + g y) x v = chartDeriv z f x v + chartDeriv z g x v :=
  DFunLike.congr_fun ((hasFDerivAt_chartDeriv hz hf).add
    (hasFDerivAt_chartDeriv hz hg)).fderiv _

lemma chart_sub (hz : HolIsoAt z x) (hf : HolAt f x) (hg : HolAt g x) (v) :
    chartDeriv z (fun y => f y - g y) x v = chartDeriv z f x v - chartDeriv z g x v :=
  DFunLike.congr_fun ((hasFDerivAt_chartDeriv hz hf).sub
    (hasFDerivAt_chartDeriv hz hg)).fderiv _

variable [DecidableEq I]

lemma ax_add (hz : HolIsoAt z x) (hf : HolAt f x) (hg : HolAt g x) (i) :
    ax z i (fun y => f y + g y) x = ax z i f x + ax z i g x :=
  chart_add hz hf hg _

lemma ax_sub (hz : HolIsoAt z x) (hf : HolAt f x) (hg : HolAt g x) (i) :
    ax z i (fun y => f y - g y) x = ax z i f x - ax z i g x :=
  chart_sub hz hf hg _

lemma ax_smul {a : X → ℂ} (hz : HolIsoAt z x) (ha : HolAt a x) (hf : HolAt f x) (i) :
    ax z i (fun y => a y • f y) x = a x • ax z i f x + ax z i a x • f x :=
  chart_smul hz ha hf _

omit [Plots X] [NormedSpace ℝ E] [Plots E] [IsHolModel E] [CompleteSpace E] in
lemma ax_const (z : X → I → ℂ) (i : I) (c : E) (x) : ax z i (fun _ => c) x = 0 :=
  chart_const ..

lemma ax_sum {J : Type} (hz : HolIsoAt z x) {f : J → X → E} (hf : ∀ j, HolAt (f j) x)
    (t : Finset J) (i) :
    ax z i (fun y => ∑ j ∈ t, f j y) x = ∑ j ∈ t, ax z i (f j) x := by
  classical
  induction t using Finset.induction with
  | empty => simp only [Finset.sum_empty,ax_const]
  | insert j t h ih =>
    simp only [Finset.sum_insert h]
    rw [ax_add hz (hf _) (.sum fun j _ => hf j),ih]

lemma ax_symm (hz : HolIsoAt z x) (hf : HolAt f x) (i j) :
    ax z i (ax z j f) x = ax z j (ax z i f) x := by
  obtain ⟨g,hg,eq⟩ := chart_rep hz hf
  have e (i j : I) : ax z i (ax z j f) x =
      fderiv ℂ (fderiv ℂ g) (z x) (Pi.single i 1) (Pi.single j 1) := by
    let L := ContinuousLinearMap.apply ℂ E (Pi.single j 1 : I → ℂ)
    rw [ax,chartDeriv_eq hz (ax z j f) (g := L ∘ fderiv ℂ g)
      ((eventually_chartDeriv_eq hz f eq).fun_comp L),
      (L.hasFDerivAt.comp _ hg.fderiv.differentiableAt.hasFDerivAt).fderiv]
    rfl
  rw [e,e]
  exact hg.contDiffAt.isSymmSndFDerivAt le_rfl _ _

end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
