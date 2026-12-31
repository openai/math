module

public import OAI.NumberTheory.Langlands.Horizon
import Mathlib.Topology.UrysohnsLemma
import Mathlib.MeasureTheory.Measure.Regular

/-! Testing the horizon law on Jordan sets. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Multiplicative
open scoped Topology ENNReal

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open TimeGroup

private lemma exists_test {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (h : K ⊆ U) :
    ∃ f : X → ℝ, Continuous f ∧ HasCompactSupport f ∧
      K.indicator 1 ≤ f ∧ f ≤ U.indicator 1 := by
  obtain ⟨f,h1,h0,hc,hf⟩ := exists_continuous_one_zero_of_isCompact hK hU.isClosed_compl
    (disjoint_compl_right_iff.mpr h)
  refine ⟨f,f.continuous,hc,fun x ↦ ?_,fun x ↦ ?_⟩
  · by_cases hx : x ∈ K
    · rw [indicator_of_mem hx, h1 hx]
    · rw [indicator_of_notMem hx]
      exact (hf x).1
  · by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]; exact (hf x).2
    · rw [indicator_of_notMem hx, h0 hx]
      exact le_rfl

private lemma int_ind {X : Type*} [MeasurableSpace X] {μ : Measure X} {s : Set X}
    (hs : MeasurableSet s) (h : μ s ≠ ∞) :
    Integrable (s.indicator (1 : X → ℝ)) μ :=
  (integrable_indicator_iff hs).mpr (integrableOn_const (hs := h))

private lemma real_lt_add {x y : ℝ≥0∞} {ε : ℝ} (hε : 0 < ε) (hy : y ≠ ∞)
    (h : x < y + .ofReal ε) : x.toReal < y.toReal + ε := by
  have he := ENNReal.ofReal_ne_top (r := ε)
  simpa only [ENNReal.toReal_add hy he, ENNReal.toReal_ofReal hε.le] using
    (ENNReal.toReal_lt_toReal h.ne_top (ENNReal.add_ne_top.mpr ⟨hy,he⟩)).mpr h

variable {G : Type*} [MeasurableSpace G] {ν : Nat.Primes → Measure G}

lemma horizonSum_mono [TopologicalSpace G] {f g : TimeGroup G → ℝ}
    (hf : HasCompactSupport f) (hg : HasCompactSupport g)
    (if' : ∀ p x, Integrable (fun a ↦ f (x,a)) (ν p))
    (ig : ∀ p x, Integrable (fun a ↦ g (x,a)) (ν p))
    (h : f ≤ g) (y : ℝ) :
    horizonSum ν f y ≤ horizonSum ν g y :=
  hasSum_le (fun p ↦ mul_le_mul_of_nonneg_left
    (integral_mono (if' p _) (ig p _) (fun _ ↦ h _)) (deltaPrime_pos p).le)
    (hasSum_horizonTerm hf y) (hasSum_horizonTerm hg y)

variable [∀ p, IsFiniteMeasure (ν p)] [Group G] [TopologicalSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]

lemma HorizonLaw.indicator (h : HorizonLaw ν) {s : Set (TimeGroup G)}
    (hs : MeasurableSet s) (hc : IsCompact (closure s)) (hn : kappa G (frontier s) = 0) :
    Tendsto (horizonSum ν (s.indicator 1)) atTop (𝓝 ((kappa G).real s)) := by
  have c₁ : HasCompactSupport (s.indicator (1 : TimeGroup G → ℝ)) :=
    .of_support_subset_isCompact hc
      (subset_trans (support_indicator_subset ..) subset_closure)
  have i₁ (p : Nat.Primes) (x) : Integrable (fun a ↦ s.indicator (1 : TimeGroup G → ℝ) (x,a)) (ν p) := by
    simp only [← indicator_comp_right (fun a ↦ (x,a))]
    exact int_ind (hs.preimage (by fun_prop)) (measure_ne_top _ _)
  have i₂ {f : TimeGroup G → ℝ} (hf : Continuous f) (p : Nat.Primes) (x) :
      Integrable (fun a ↦ f (x,a)) (ν p) :=
    (hf.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have ct : kappa G (closure s) < ∞ := hc.measure_lt_top
  refine tendsto_order.2 ⟨fun b hb ↦ ?_,fun b hb ↦ ?_⟩
  · have hε := sub_pos.mpr hb
    obtain ⟨K,hK,hKc,hKm⟩ := isOpen_interior.measurableSet.exists_isCompact_lt_add
      ((measure_mono (interior_subset.trans subset_closure)).trans_lt ct).ne
      (ENNReal.ofReal_pos.mpr hε).ne'
    rw [measure_interior_of_null_frontier hn] at hKm
    obtain ⟨f,hf,hfc,kf,fi⟩ := exists_test hKc isOpen_interior hK
    have low : b < ∫ z, f z ∂kappa G := by
      have e : (kappa G).real K ≤ ∫ z, f z ∂kappa G := by
        rw [← integral_indicator_one hKc.measurableSet]
        exact integral_mono (int_ind hKc.measurableSet hKc.measure_lt_top.ne)
          (hf.integrable_of_hasCompactSupport hfc) kf
      apply lt_of_lt_of_le _ e
      have := real_lt_add hε hKc.measure_lt_top.ne hKm
      simp only [measureReal_def] at *
      linarith
    filter_upwards [(h f hf hfc).eventually (lt_mem_nhds low)] with y hy
    exact hy.trans_le (horizonSum_mono hfc c₁ (i₂ hf) i₁
      (fi.trans (indicator_le_indicator_of_subset interior_subset zero_le_one)) y)
  · have hε := sub_pos.mpr hb
    obtain ⟨U,hU,hUo,hUm⟩ := hc.exists_isOpen_lt_add (μ := kappa G) (ENNReal.ofReal_pos.mpr hε).ne'
    obtain ⟨f,hf,hfc,kf,fu⟩ := exists_test hc hUo hU
    have high : (∫ z, f z ∂kappa G) < b := by
      have e : (∫ z, f z ∂kappa G) ≤ (kappa G).real U := by
        rw [← integral_indicator_one hUo.measurableSet]
        exact integral_mono (hf.integrable_of_hasCompactSupport hfc)
          (int_ind hUo.measurableSet hUm.ne_top) fu
      refine e.trans_lt ?_
      have := real_lt_add hε ct.ne hUm
      rw [measure_closure_of_null_frontier hn] at this
      simp only [measureReal_def] at *
      linarith
    filter_upwards [(h f hf hfc).eventually (gt_mem_nhds high)] with y hy
    exact (horizonSum_mono c₁ hfc i₁ (i₂ hf)
      ((indicator_le_indicator_of_subset subset_closure zero_le_one).trans kf) y).trans_lt hy

lemma HorizonLaw.bin (h : HorizonLaw ν) {s : Set (TimeGroup G)}
    (hs : MeasurableSet s) (hc : IsCompact (closure s)) (hn : kappa G (frontier s) = 0) :
    Tendsto (fun y ↦ ∑' p, deltaPrime p * (ν p).real {a | (ofAdd (logPrime p-y), a) ∈ s})
      atTop (𝓝 ((kappa G).real s)) := by
  refine (h.indicator hs hc hn).congr fun y ↦ tsum_congr fun p ↦ ?_
  simp only [← indicator_comp_right (fun a ↦ (ofAdd (logPrime p-y),a))]
  congr 1
  exact integral_indicator_one (hs.preimage (by fun_prop))

end OAI.NumberTheory.Langlands.ArithmeticIntersections
