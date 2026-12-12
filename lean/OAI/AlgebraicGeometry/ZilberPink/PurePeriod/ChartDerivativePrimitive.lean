module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.ChartDerivativeOps
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import OAI.NumberTheory.Transcendence.Geo.Analytic.SCV

/-!
# Poincaré lemma, chart interface
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence Analytic
open Matrix Set Filter Topology
open AG
variable {X I : Type} [TopologicalSpace X] [Fintype I] {x : X} {z : X → I → ℂ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

variable [Plots X] [NormedSpace ℝ E] [Plots E] [IsHolModel E] [CompleteSpace E] [FiniteDimensional ℂ E]
    [DecidableEq I] {A : I → X → E}

lemma axis_primitive (hz : HolIsoAt z x) (ha : ∀ i, HolAt (A i) x)
    (h : ∀ᶠ y in 𝓝 x, ∀ i j, ax z i (A j) y = ax z j (A i) y) :
    ∃ f : X → E, HolAt f x ∧ ∀ᶠ y in 𝓝 x, ∀ i, ax z i f y = A i y := by
  let L : (I → E) →L[ℂ] (I → ℂ) →L[ℂ] E := LinearMap.toContinuousLinearMap
    { toFun := fun a => LinearMap.toContinuousLinearMap
        { toFun := fun v => ∑ i, v i • a i
          map_add' := by simp [add_smul,Finset.sum_add_distrib]
          map_smul' := by simp [mul_smul,Finset.smul_sum] }
      map_add' := by intros; ext; simp [smul_add,Finset.sum_add_distrib]
      map_smul' := by
        intros; ext
        simp [Finset.smul_sum]
        exact Finset.sum_congr rfl fun _ _ => smul_comm .. }
  let B y i := A i y
  have b : HolAt B x := RegAt.pi ha
  obtain ⟨g,hg,eq⟩ := chart_rep hz b
  let w := L ∘ g
  have ev : ∀ᶠ t in 𝓝 (z x), DifferentiableAt ℝ w t ∧
      ∀ u v, fderiv ℝ w t u v = fderiv ℝ w t v u := by
    rw [← hz.map_nhds_eq,eventually_map]
    filter_upwards [hz.holAt.continuousAt.eventually hg.eventually_analyticAt,
      eventually_chartDeriv_eq hz B eq,hz.eventually,b.eventually,h] with y hy e hs hb k
    rw [Function.comp_apply] at e
    have D := (L.hasFDerivAt.comp _ hy.differentiableAt.hasFDerivAt).restrictScalars ℝ
    rw [← e] at D
    have d (u v) : fderiv ℝ w (z y) u v =
        ∑ i, ∑ j, v i • u j • ax z j (A i) y := by
      unfold w
      rw [D.fderiv]
      change ∑ i, v i • chartDeriv z B y u i = _
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← chart_apply hs hb,chart_sum,Finset.smul_sum]
    refine ⟨D.differentiableAt, fun u v => ?_⟩
    rw [d,d,Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [smul_comm,k]
  obtain ⟨r,hr,p⟩ := Metric.mem_nhds_iff.mp ev
  obtain ⟨f,hf⟩ := (convex_ball (z x) r).exists_forall_hasFDerivAt_of_fderiv_symmetric
    Metric.isOpen_ball (fun _ ht => (p ht).1.differentiableWithinAt) (fun _ ht => (p ht).2)
  have mem := Metric.ball_mem_nhds (z x) hr
  have hf' : AnalyticAt ℂ f (z x) :=
    analyticAt_iff.mpr (eventually_of_mem mem fun _ ht => (hf _ ht).differentiableAt)
  refine ⟨f ∘ z,(holAt_iff.mpr hf').comp hz.holAt,?_⟩
  filter_upwards [hz.eventually,hz.holAt.continuousAt.eventually mem,eq] with y hy t e i
  rw [ax,chartDeriv_eq hy (f ∘ z) .rfl,(hf _ t).fderiv]
  rw [Function.comp_apply] at e
  change ∑ j, (Pi.single i 1 : I → ℂ) j • g (z y) j = _
  simp [← e,Pi.single_apply,B]

end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
