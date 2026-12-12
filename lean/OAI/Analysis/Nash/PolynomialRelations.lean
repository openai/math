module

public import OAI.Analysis.Nash.AlgebraicBranch
import OAI.Analysis.RealSlice
import OAI.NumberTheory.Transcendence.Geo.SA.Points
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Polynomial equations for complex Nash germs

Restrict a local semialgebraic representative to a translated real
slice to find a nonzero polynomial equation. Analytic continuation
extends that equation to a neighborhood of the complex base point.
-/

public section

namespace OAI.Analysis.Nash

open OAI.NumberTheory.Transcendence
open Filter Set Topology Geo MvPolynomial

private lemma complexifyTuple_semialgebraic {ι : Type*} {k : Set ℝ} :
    SA k (complexifyTuple (ι := ι)) := by
  unfold complexifyTuple
  sadef

variable [SA.QE] {ι : Type*} [Fintype ι] {x : ι → ℂ} {f : (ι → ℂ) → ℂ}

omit [SA.QE] in
private lemma eqOn_zero_of_vanishes_on_realSlice {U : Set (ι → ℂ)} (pc : IsPreconnected U)
    (hx : x ∈ U) (an : AnalyticOnNhd ℂ f U)
    (h : ∀ y : ι → ℝ, f (complexifyTuple y + x) = 0) : EqOn f 0 U := by
  have eqz : complexifyTuple (0 : ι → ℝ) = 0 := by ext; simp [complexifyTuple]
  have hf : AnalyticAt ℂ (fun y => f (y + x)) (complexifyTuple 0) :=
    (an _ (by rw [eqz, zero_add]; exact hx)).comp (analyticAt_id.add analyticAt_const)
  have gz := eventuallyEq_of_eventuallyEq_realSlice hf analyticAt_const (.of_forall h)
  have tend : Tendsto (fun y => y - x) (𝓝 x) (𝓝 (complexifyTuple 0)) := by
    rw [eqz, ← sub_self x]
    exact continuousAt_id.sub continuousAt_const
  exact an.eqOn_zero_of_preconnected_of_eventuallyEq_zero pc hx
    ((tend.eventually gz).mono fun y hy => by simpa using hy)

lemma NashAt.isAlgGerm (hf : NashAt x f) : IsAlgGerm x f := by
  obtain ⟨g, sg, eq⟩ := hf.sa
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp
    (hf.analyticAt.congr eq).eventually_analyticAt
  obtain ⟨a, sa, ha⟩ := (SA.dense_const ∅ _).exists_mem_open Metric.isOpen_ball
    (show (Metric.ball x r).Nonempty from ⟨x, Metric.mem_ball_self hr⟩)
  change SA.Const ∅ a at sa
  let v y (i : Option ι) := i.elim (g y) y
  have sv : SA ∅ v := by
    refine SA.pi ?_
    rintro (_ | i)
    · exact sg
    · exact SA.self.app i
  have : SA ∅ (fun t : (univ : Set (ι → ℝ)) => v (complexifyTuple t + a)) :=
    sv.comp ((complexifyTuple_semialgebraic.comp SA.self.val).add (.const sa))
  obtain ⟨p, hp, he⟩ := this.relation (by simp)
  let F y := aeval (v y) p
  have an : AnalyticOnNhd ℂ F (Metric.ball x r) := by
    intro y hy
    refine AnalyticAt.aeval_mvPolynomial ?_ p
    rintro (_ | i)
    · exact h hy
    · exact (NashAt.eval i).analyticAt
  have eqOn := eqOn_zero_of_vanishes_on_realSlice (convex_ball x r).isPreconnected ha an
    (fun y => he ⟨y, mem_univ _⟩)
  refine ⟨hf.analyticAt, MvPolynomial.map (algebraMap ℤ ℚ) p, ?_, ?_⟩
  · simpa using (MvPolynomial.map_injective _ (FaithfulSMul.algebraMap_injective ℤ ℚ)).ne hp
  · filter_upwards [eq, Metric.ball_mem_nhds x hr] with y ey hy
    rw [aeval_map_algebraMap, ey]
    exact eqOn hy

lemma nashAt_iff_isAlgGerm : NashAt x f ↔ IsAlgGerm x f :=
  ⟨NashAt.isAlgGerm, IsAlgGerm.nashAt⟩

end OAI.Analysis.Nash
