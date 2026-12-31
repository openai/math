module

public import OAI.NumberTheory.Langlands.UFrame.NSABasic
public import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Finite mixtures approximating a law
-/

@[expose] public noncomputable section
namespace OAI.CategoryTheory.Langlands.Slicing

open MeasureTheory Set Filter Topology


structure Cloud (X : Type) where
  Drop : Type
  [finite : Fintype Drop]
  weight : Drop → ℝ
  nn i : 0 ≤ weight i
  mass : ∑ i, weight i = 1
  loc : Drop → X

attribute [instance] Cloud.finite

variable {X T : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

namespace Cloud

open NumberTheory.Langlands

lemma can (f : T → X → ℝ) [Finite T] (h : ∀ t, Integrable (f t) μ)
    {ε : ℝ} (e : 0 < ε) :
    ∃ c : Cloud X, ∀ t, dist (∫ x, f t x ∂μ) (∑ i, c.weight i * f t (c.loc i)) < ε := by
  classical
  cases nonempty_fintype T
  let g x t := f t x
  have u : (∫ x, g x ∂μ) ∈ closure (convexHull ℝ (range g)) :=
    (convex_convexHull _ _).closure.integral_mem isClosed_closure
      (.of_forall fun _ => subset_closure (subset_convexHull _ _ (mem_range_self _)))
      (integrable_pi_iff.mpr h)
  obtain ⟨z,hull,d⟩ := Metric.mem_closure_iff.mp u ε e
  obtain ⟨ι,_,w,y,nn,one,hy,rfl⟩ := mem_convexHull_iff_exists_fintype.mp hull
  choose a ha using hy
  refine ⟨⟨ι,w,nn,one,a⟩,fun t => ?_⟩
  have lt := (dist_le_pi_dist _ _ t).trans_lt d
  rw [eval_integral (show ∀ t, Integrable (g · t) μ from h), Finset.sum_apply] at lt
  change dist _ (∑ i, w i * g (a i) t) < _
  simp only [ha]
  exact lt

theorem simulate (f : T → X → ℝ) (h : ∀ t, Integrable (f t) μ) :
    ∃ (I : Type) (U : UFrame I), U.CI ∧ ∃ c : I → Cloud X, ∀ t,
      Tendsto (fun i => ∑ j, (c i).weight j * f t ((c i).loc j))
        U.f (𝓝 (∫ x, f t x ∂μ)) := by
  classical
  let V : UFrame (Finset T) := ⟨Ultrafilter.of atTop⟩
  refine ⟨_,V.prod .omega,inferInstance,?_⟩
  choose c hc using fun i : Finset T × ℕ =>
    can (fun t : i.1 => f t) (fun t => h t)
      (show 0 < 1 / ((i.2 : ℝ) + 1) by positivity)
  refine ⟨c,fun t => Metric.tendsto_nhds.mpr fun ε p => V.eventually_prod.mpr ?_⟩
  refine Ultrafilter.of_le _ ((eventually_ge_atTop ({t} : Finset T)).mono ?_)
  intro s hs
  have a := tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds p)
  filter_upwards [UFrame.omega_le_atTop a] with n hn
  rw [dist_comm]
  exact (hc (s,n) ⟨t, hs (by simp)⟩).trans hn

end Cloud

end OAI.CategoryTheory.Langlands.Slicing
