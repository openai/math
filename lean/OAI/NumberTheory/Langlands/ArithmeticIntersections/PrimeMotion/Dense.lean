module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.IsLevel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.Transition
import OAI.NumberTheory.Langlands.Horizon
import Mathlib.Topology.UrysohnsLemma

/-! Skew transitions are determined by the pair of levels (`fc:lev:dense`). -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion

open Filter Function Topology _root_.MeasureTheory Multiplicative TimeGroup

variable {R : Arith} {P : PrimePlaces R}
  {G H J : Type} [Group G] [Group H] [Group J]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace J]
  {m : PrimeMotion P G} {n : PrimeMotion P H} {q : PrimeMotion P J}

namespace IsLevel

variable [IsCompactLie G] [MeasurableSpace G] [BorelSpace G]

lemma hit (hm : m.IsLevel) {s : Set Nat.Primes} (hs : s ∈ cosparse)
    {z : TimeGroup G} {U : Set (TimeGroup G)} (hU : U ∈ 𝓝 z) :
    ∀ᶠ t : ℝ in atTop, ∃ p ∈ s, p ∈ m.retained ∧ ∃ e,
      m.alpha p e / (ofAdd t, 1) ∈ U := by
  obtain ⟨V,hVU,hVo,hz⟩ := mem_nhds_iff.mp hU
  obtain ⟨f,hf,hf',hc,hb⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := z)) hVo.isClosed_compl (by simpa using hz)
  have hp : 0 < ∫ z, f z ∂kappa G := by
    have hz' : f z = 1 := hf (Set.mem_singleton z)
    exact f.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hc
      (fun _ => (hb _).1) (hz'.symm ▸ one_ne_zero)
  have hB (p) : (m.measure p).real Set.univ ≤ 1 := by
    rw [measure]
    split
    · rw [m.law_eq_map p (hm.measurable_h p).aemeasurable, Measure.real, Measure.map_apply (hm.measurable_h _) MeasurableSet.univ]
      simp
    · simp
  have hsparse : IsSparse sᶜ := hs
  filter_upwards [Tendsto.eventually_lt
    (horizonTerm_sparse hsparse hB f.continuous hc) (hm.horizon f f.continuous hc) hp] with t ht
  by_contra! h
  have hzero (p) (hs : p ∈ s) : horizonTerm m.measure f t p = 0 := by
    rw [horizonTerm, measure]
    split
    · rename_i hp
      rw [m.law_eq_map p (hm.measurable_h p).aemeasurable, integral_map (hm.measurable_h _).aemeasurable]
      · have hz (e) : f (ofAdd (logPrime p - t), m.h p e) = 0 := by
          apply hf'
          intro hx
          exact h p hs hp e (hVU (by simpa [alpha] using hx))
        simp only [hz, integral_zero, mul_zero]
      · exact (f.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · simp
  apply ht.ne
  exact tsum_subtype_eq_of_support_subset (fun p hp hps => hp (hzero p hps))

lemma dense (hm : m.IsLevel) {s : Set Nat.Primes} (hs : s ∈ cosparse) :
    Dense {z | ∃ p ∈ s, ∃ e, ∃ p' ∈ s, ∃ e',
      z = m.alpha p e / m.alpha p' e'} := by
  intro z
  apply mem_closure_iff_nhds.mpr
  intro U hU
  obtain ⟨V,hV,W,hW,h⟩ := mem_prod_iff.mp (show
      {z : TimeGroup G × TimeGroup G | z.1 / z.2 ∈ U} ∈ 𝓝 z ×ˢ 𝓝 (1 : TimeGroup G) by
    rw [← nhds_prod_eq]
    exact (continuous_fst.div' continuous_snd).continuousAt.preimage_mem_nhds (by simpa))
  obtain ⟨t,⟨p,hp,_,e,he⟩,p',hp',_,e',he'⟩ :=
    ((hm.hit hs hV).and (hm.hit hs hW)).exists
  refine ⟨_, ?_, p,hp,e,p',hp',e',rfl⟩
  have : _ / _ ∈ U := @h (_, _) ⟨he,he'⟩
  simpa using this

lemma transition_unique [T2Space H] (hm : m.IsLevel)
    {f g : TimeGroup G →ₜ* TimeGroup H}
    (hf : m.Transition n f) (hg : m.Transition n g) : f = g := by
  have hd := hm.dense (hf.event.and hg.event)
  refine DFunLike.coe_injective ((map_continuous f).ext_on hd (map_continuous g) ?_)
  rintro _ ⟨p,⟨hpf,hpg⟩,e,p',⟨hpf',hpg'⟩,e',rfl⟩
  rw [map_div, map_div, hpf, hpg, hpf', hpg']

lemma transition_surjective [CompactSpace H] (hm : m.IsLevel)
    {f : TimeGroup H →ₜ* TimeGroup G} (hf : n.Transition m f) : Surjective f := by
  have hd := hm.dense hf.event
  intro z
  refine closure_minimal ?_ hf.toTimePreserving.isClosed_range (hd z)
  rintro _ ⟨p,hp,e,p',hp',e',rfl⟩
  exact ⟨n.alpha p e / n.alpha p' e', (map_div _ _ _).trans (congrArg₂ _ (hp e) (hp' e'))⟩

end IsLevel

lemma Transition.cancel {f : TimeGroup G →ₜ* TimeGroup H}
    (hf : m.Transition n f) (hs : Surjective f) {g : TimeGroup H →ₜ* TimeGroup J}
    (h : m.Transition q (g.comp f)) : n.Transition q g := by
  refine ⟨⟨?_⟩, ?_⟩
  · intro z
    obtain ⟨z,rfl⟩ := hs z
    exact (h.fst z).trans (hf.fst z).symm
  · filter_upwards [hf.event, h.event] with p hp hp' e
    rw [← hp e]
    exact hp' e

end OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion
