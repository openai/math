module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ReturnGerm.GermBasic
public import OAI.NumberTheory.Langlands.IsSparse.SparseDefs
import OAI.NumberTheory.Langlands.Horizon
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.SampleMeasure

/-! Germs avoid sparse deletions. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal

variable {α : Type*} [HasPrimeEvals α] {P : α}

lemma measurableSet_over_prime (P : α) (S : Set Nat.Primes) :
    MeasurableSet {q : PPoint P | q.1 ∈ S} := by
  refine measurableSet_sigma.mpr fun p => ?_
  change MeasurableSet { _e : PEval P p | p ∈ S }
  by_cases hp : p ∈ S <;> simp [hp]

lemma pBeta_apply (P : α) (E : Set (PPoint P)) :
    pBeta P E = ∑' p, ENNReal.ofReal (deltaPrime p) * pLaw P p (Sigma.mk p ⁻¹' E) := by
  rw [pBeta, Measure.sum_apply_of_countable]
  refine tsum_congr fun p => ?_
  rw [Measure.smul_apply, (embedding_sigmaMk p).map_apply, smul_eq_mul]

lemma pBeta_sparse [ProbEvals P] {S : Set Nat.Primes} (h : IsSparse S) :
    pBeta P {q | q.1 ∈ S} < ∞ := by
  rw [pBeta_apply, ← tsum_subtype_eq_of_support_subset (s := S)]
  · have ht := ENNReal.ofReal_tsum_of_nonneg (f := fun p : S => deltaPrime p)
      (fun p => (deltaPrime_pos p).le)
      h.summable_deltaPrime
    refine lt_of_eq_of_lt ?_ (ht.symm.trans_lt ENNReal.ofReal_lt_top)
    apply tsum_congr
    intro p
    simp [p.property]
  · intro p hp
    by_contra hn
    apply hp
    simp [hn]

lemma ReturnGerm.avoid (γ : ReturnGerm P) {E : Set (PPoint P)} (hm : MeasurableSet E)
    (h : pBeta P E < ∞) :
    ∀ᶠ i in γ.filter, i.2 ∉ E := by
  let t := γ.time - 1
  let F n := E ∩ {q | t ≤ pTime (n, q)}
  have ht : Tendsto (pBeta P ∘ F) atTop (𝓝 ((pBeta P) (⋂ n, F n))) := by
    refine tendsto_measure_iInter_atTop (fun n => ?_) ?_
      ⟨0, ((measure_mono Set.inter_subset_left).trans_lt h).ne⟩
    · exact (hm.inter (measurableSet_over_prime P {p | t ≤ logPrime p - n})).nullMeasurableSet
    · rintro n m hnm q ⟨hq, (htq : t ≤ logPrime q.1 - m)⟩
      exact ⟨hq, htq.trans (sub_le_sub le_rfl hnm)⟩
  have he : ⋂ n, F n = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro q hq
    obtain ⟨n, hn⟩ := exists_gt (logPrime q.1 - t)
    exact (sub_lt_comm.mp hn).not_ge (Set.mem_iInter.mp hq n).2
  rw [he, measure_empty] at ht
  have ht' : ∀ᶠ i in γ.filter, i.2 ∉ F i.1 := by
    apply γ.eventually_of_measure
    simpa only [Function.comp_def, not_not, Set.ofPred_mem_eq] using ht
  have ht0 : t < γ.time := sub_lt_self _ zero_lt_one
  filter_upwards [ht', γ.tendsto_time.eventually (le_mem_nhds ht0)] with i hi hi' hE
  exact hi ⟨hE, hi'⟩

lemma ReturnGerm.avoid_sparse [ProbEvals P] (γ : ReturnGerm P)
    {S : Set Nat.Primes} (h : IsSparse S) :
    ∀ᶠ i in γ.filter, i.2.1 ∉ S :=
  γ.avoid (measurableSet_over_prime P S) (pBeta_sparse h)

end OAI.NumberTheory.Langlands.ArithmeticIntersections
