module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.HorizonLaw
import Mathlib.Topology.UrysohnsLemma

/-! Uniform minorants for the horizon. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool

open Filter _root_.MeasureTheory TimeGroup ArithmeticIntersections

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G]

/-- Compact inner approximation in a region of finite kappa. -/
lemma inner_kappa {U : Set (TimeGroup G)} (hu : IsOpen U) {r : ℝ} (hr : 0 ≤ r)
    (h : r < (kappa G).real U) :
    ∃ K ⊆ U, IsCompact K ∧ r < (kappa G).real K := by
  obtain ⟨K, hK, hc, hk⟩ := hu.exists_lt_isCompact
    (μ := kappa G) (r := ENNReal.ofReal r) 
    (lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr).mpr h) ENNReal.ofReal_toReal_le)
  exact ⟨K,hK,hc,(ENNReal.ofReal_lt_iff_lt_toReal hr hc.measure_lt_top.ne).mp hk⟩

private theorem local_test {U : Set (TimeGroup G)} (hu : IsOpen U)
    {r : ℝ} (hr : 0 ≤ r) (h : r < (kappa G).real U)
    (b : TimeGroup G) (k : G) :
    ∃ W ∈ nhds k, ∃ g : TimeGroup G → ℝ,
      Continuous g ∧ HasCompactSupport g ∧ (∀ x, g x ≤ 1) ∧
      (∀ x, g x ≠ 0 → ∀ y ∈ W, (1,y) / x / b ∈ U) ∧ r < ∫ x, g x ∂kappa G := by
  let F := fun (y : G) (x : TimeGroup G) => (1,y) / x / b
  have hf : MeasurePreserving (F k) (kappa G) (kappa G) := by
    simp only [F, div_eq_mul_inv]
    exact (measurePreserving_mul_right _ _).comp ((measurePreserving_mul_left _ _).comp
      (Measure.measurePreserving_inv _))
  have e : (kappa G).real (F k ⁻¹' U) = (kappa G).real U :=
    congrArg ENNReal.toReal (hf.measure_preimage hu.measurableSet.nullMeasurableSet)
  obtain ⟨K,hK,hc,hk⟩ := inner_kappa (hu.preimage (by unfold F; fun_prop))
    hr (show r < (kappa G).real (F k ⁻¹' U) by rwa [e])
  obtain ⟨W,V,hW,hV,h1,h2,h3⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := k)) hc
      (hu.preimage (f := fun z => F z.1 z.2) (by unfold F; fun_prop))
      (by rintro ⟨y,x⟩ ⟨rfl,hx⟩; exact hK hx)
  obtain ⟨g,hf,hz,hs,hg⟩ := exists_continuous_one_zero_of_isCompact hc hV.isClosed_compl
    (Set.disjoint_left.mpr fun _ hm hc => hc (h2 hm))
  refine ⟨W,hW.mem_nhds (h1 rfl),g,g.continuous,hs,fun x => (hg x).2,?_,?_⟩
  · intro x hx y hy
    exact h3 (a := (y,x)) ⟨hy, by_contra fun h => hx (hz h)⟩
  · have hle : (kappa G).real K = ∫ x in K, g x ∂kappa G := by
      rw [setIntegral_congr_fun hc.measurableSet (g := fun _ => 1) hf,
        setIntegral_const, smul_eq_mul, mul_one]
    rw [hle] at hk
    exact hk.trans_le (setIntegral_le_integral (g.continuous.integrable_of_hasCompactSupport hs)
      (ae_of_all _ fun x => (hg x).1))

theorem hot_test {U : Set (TimeGroup G)} (hu : IsOpen U)
    {r : ℝ} (hr : 0 ≤ r) (h : r < (kappa G).real U)
    {ν : Nat.Primes → Measure G} (horizon : HorizonLaw ν) (b : TimeGroup G)
    {I : Type*} {l : Filter I} {z : I → TimeGroup G}
    (late : Tendsto (fun i => (z i).1.toAdd) l atTop) :
    ∀ᶠ i in l, ∃ (F : Finset Nat.Primes) (test : Nat.Primes → G → ℝ),
      (∀ p, Continuous (test p)) ∧ (∀ p x, test p x ≤ 1) ∧
      (∀ p x, test p x ≠ 0 →
        z i / (Multiplicative.ofAdd (logPrime p),x) / b ∈ U) ∧
      r < ∑ p ∈ F, deltaPrime p * ∫ x, test p x ∂ν p := by
  choose W hW g cont compact low hot int using local_test hu hr h b
  obtain ⟨s,_,hs⟩ := isCompact_univ.elim_nhds_subcover W (fun k _ => hW k)
  have ev : ∀ᶠ i in l, ∀ k ∈ s, r < horizonSum ν (g k) (z i).1.toAdd :=
    (eventually_all_finset s).mpr fun k _ => late.eventually
      ((horizon _ (cont k) (compact k)).eventually (lt_mem_nhds (int k)))
  filter_upwards [ev] with i hi
  obtain ⟨k,hk,hw⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ (z i).2))
  have hi := hi k hk
  unfold horizonSum at hi
  have drop : ∀ {w : Nat.Primes → ℝ}, r < ∑' p, w p → ∃ F : Finset Nat.Primes, r < ∑ p ∈ F, w p := by
    intro w hw
    by_cases h : Summable w
    · exact (h.hasSum.eventually (lt_mem_nhds hw)).exists
    · rw [tsum_eq_zero_of_not_summable h] at hw
      exact (hr.not_gt hw).elim
  obtain ⟨F,hF⟩ := drop hi
  let x p := Multiplicative.ofAdd (logPrime p - (z i).1.toAdd)
  refine ⟨F, fun p a => g k (x p,a), fun p => (cont k).comp (by fun_prop),
    fun p a => low k _, ?_, hF⟩
  intro p a h
  have e : z i / (Multiplicative.ofAdd (logPrime p),a) = (1,(z i).2) / (x p,a) :=
    Prod.ext (by simp [x]) rfl
  rw [e]
  exact hot k _ h _ hw

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool
