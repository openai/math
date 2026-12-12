module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Generic tuples in analytic families

On an open preconnected domain, a residual set of points satisfies only the
polynomial relations that hold throughout the analytic family. In particular,
algebraically independent tuples over a countable field are dense.
-/

public section

namespace OAI.Analysis

open Set Filter Topology MvPolynomial

variable {k K ι : Type*} [Field k] [NontriviallyNormedField K] [Algebra k K]
  [Countable k] [Countable ι]

/-- Generically, polynomial relations hold as germs. -/
lemma eventually_aeval_zero_residual {A : Type*} [TopologicalSpace A]
    {U : Set A} (hU : IsOpen U) {f : A → ι → K} (hf : ContinuousOn f U) :
    ∀ᶠ x in residual A, x ∈ U → ∀ p : MvPolynomial ι k,
      aeval (f x) p = 0 → ∀ᶠ y in 𝓝 x, aeval (f y) p = 0 := by
  have : Countable (MvPolynomial ι k) := AddMonoidAlgebra.coeffEquiv.injective.countable
  let S (p : MvPolynomial ι k) := {x ∈ U | aeval (f x) p ≠ 0}
  have ho p : IsOpen (S p) := by
    have h : Continuous (fun t : ι → K => aeval t p) := by
      simpa only [eval_map, aeval_def] using continuous_eval (map (algebraMap k K) p)
    exact (h.comp_continuousOn hf).isOpen_inter_preimage hU isOpen_compl_singleton
  have hr : ∀ᶠ x in residual A, ∀ p, x ∈ S p ∪ (closure (S p))ᶜ :=
    eventually_countable_forall.mpr fun p =>
      show S p ∪ (closure (S p))ᶜ ∈ residual A from
      residual_of_dense_open ((ho p).union isClosed_closure.isOpen_compl) fun _ => by
        rw [closure_union]
        exact (em _).imp_right (fun h => subset_closure h)
  filter_upwards [hr] with x hx hxU p hp
  have hc := (hx p).resolve_left (fun h => h.2 hp)
  filter_upwards [hU.mem_nhds hxU, isClosed_closure.isOpen_compl.mem_nhds hc] with y hy hyc
  exact of_not_not (fun h => hyc (subset_closure ⟨hy, h⟩))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace K E]
  {U : Set E} {f : E → ι → K}

variable (k) in
lemma eventually_generic_residual (hU : IsOpen U) (hpc : IsPreconnected U)
    (hf : ∀ i, AnalyticOnNhd K (fun x => f x i) U) :
    ∀ᶠ x in residual E, x ∈ U → ∀ p : MvPolynomial ι k,
      aeval (f x) p = 0 → ∀ y ∈ U, aeval (f y) p = 0 := by
  have hc : ContinuousOn f U := continuousOn_pi.mpr fun i => (hf i).continuousOn
  filter_upwards [eventually_aeval_zero_residual (k := k) hU hc]
    with x h hx p hp y hy
  exact (AnalyticOnNhd.aeval_mvPolynomial hf p)
    |>.eqOn_zero_of_preconnected_of_eventuallyEq_zero hpc hx (h hx p hp) hy

lemma eventually_algebraicIndependent_residual_of_analyticOnNhd
    (hU : IsOpen U) (hpc : IsPreconnected U)
    (hf : ∀ i, AnalyticOnNhd K (fun x => f x i) U)
    {x : E} (hx : x ∈ U) (ha : AlgebraicIndependent k (f x)) :
    ∀ᶠ y in residual E, y ∈ U → AlgebraicIndependent k (f y) := by
  filter_upwards [eventually_generic_residual k hU hpc hf] with y h hy
  exact algebraicIndependent_iff.mpr fun p hp =>
    algebraicIndependent_iff.mp ha p (h hy p hp x hx)

omit [Countable k] [Countable ι] in
lemma poly_zero_of_eventually_aeval_zero {p : MvPolynomial ι k} {x : ι → K}
    (h : ∀ᶠ y in 𝓝 x, aeval y p = 0) : p = 0 := by
  rw [nhds_pi] at h
  obtain ⟨s, t, ht, he⟩ := mem_pi'.mp h
  apply map_injective _ (algebraMap k K).injective
  rw [map_zero]
  refine MvPolynomial.funext_set t (fun i => infinite_of_mem_nhds _ (ht i)) ?_
  intro y hy
  rw [eval_map, map_zero]
  exact he (show y ∈ (s : Set ι).pi t from fun _ _ => hy _ trivial)

variable (k K ι)

lemma eventually_algebraicIndependent_residual :
    ∀ᶠ x in residual (ι → K), AlgebraicIndependent k x := by
  filter_upwards [eventually_aeval_zero_residual (k := k) (f := id (α := ι → K))
    isOpen_univ continuousOn_id] with x h
  exact algebraicIndependent_iff.mpr fun p hp =>
    poly_zero_of_eventually_aeval_zero (h trivial p hp)

lemma dense_algebraicIndependent [CompleteSpace K] :
    Dense {x : ι → K | AlgebraicIndependent k x} :=
  dense_of_mem_residual (eventually_algebraicIndependent_residual k K ι)

end OAI.Analysis
