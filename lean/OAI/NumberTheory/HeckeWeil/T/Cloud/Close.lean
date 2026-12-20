module
public import OAI.NumberTheory.HeckeWeil.T.Cloud.Support
public import OAI.NumberTheory.HeckeWeil.T.Cloud.Arithmetic

/-!
# Closing with correct marginal rates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Arith
open MeasureTheory Topology
open scoped Classical

namespace Cloud

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K] [NumberField K]

variable {H : ExactPrice E K} {k : ∀ v : Place K, Coeff v}
variable {t : ℝ} {ht : 0 < t}
variable [MeasurableSpace (Cloud H k ht)] [BorelSpace (Cloud H k ht)]
variable {μ : Measure (Cloud H k ht)}

/-- Exact GHZ rates on support. -/
def Correct (μ : Measure (Cloud H k ht)) : Prop :=
  ∀ q ∈ μ.support, ∀ v (s : Finset E), s.Nonempty →
    (q v).val.rate s = width s + ((k v).tariff ht).c

namespace Correct

variable (h : Correct μ)

include h

section
omit [BorelSpace (Cloud H k ht)]

lemma direct (q) (hq : q ∈ μ.support) (v) :
    Direct ((k v).tariff ht) (q v).val :=
  ⟨fun hs hL hT => by
    have p := (q v).property
    rw [← h q hq v _ hs]
    exact (p.rules.split hs (p.fold hs).crude).direct hL hT⟩

/-- Upgrade candidate to price there. -/
def price (v : Place K) (q : μ.support) :=
  (q.val v).property.rules.price (h.direct q.val q.2 v)

lemma continuous (v : Place K) : Continuous (h.price v) :=
  Price.continuous_of_book _ (continuous_subtype_val.comp
    ((continuous_apply v).comp continuous_subtype_val))

lemma compatible (v : Place K) (q : μ.support) :
    Compatible H (k v) ht (h.price v q) where
  continuous L := OAI.NumberTheory.ExtendedRiemannHypothesis.continuous_expBot.comp
    ((h.price v q).continuous_tensor ((k v).continuous_scalar ht) L)
  upper L T := by
    rw [← Tariff.mass]
    exact (q.val v).property.fair.upper L T
  inherit_cost ha _ _ N T := by
    rw [← mv_kron_one, ← Tariff.feeOp]
    exact (q.val v).property.fair.stable ha N T

end

lemma station (m : Climate μ) (e : E) (v : Place K) :
    ((onSupport μ).map (h.price v)).map (fun p => p.shift e) = (onSupport μ).map (h.price v) := by
  have := m.reg
  let τ := (action H k ht).τ e
  have hs : μ.support ⊆ τ ⁻¹' μ.support := by
    refine Measure.support_subset_of_isClosed
      (Measure.isClosed_support.preimage τ.continuous) ?_
    have g : μ.support ∈ ae (μ.map τ) := by
      rw [show μ.map τ = μ from m.stationary e]
      exact support_ae _
    exact mem_ae_of_mem_ae_map τ.continuous.measurable.aemeasurable g
  let g (q : μ.support) : μ.support := ⟨τ q, hs q.2⟩
  have cg : Continuous g := (τ.continuous.comp continuous_subtype_val).subtype_mk _
  have mapg : (onSupport μ).map g = onSupport μ := by
    have closed := Measure.isClosed_support (μ := μ)
    apply closed.isClosedEmbedding_subtypeVal.measurableEmbedding.map_injective
    rw [Measure.map_map continuous_subtype_val.measurable cg.measurable,
      show Subtype.val ∘ g = τ ∘ Subtype.val from rfl,
      ← Measure.map_map τ.continuous.measurable continuous_subtype_val.measurable, map_onSupport]
    exact m.stationary e
  rw [Measure.map_map (Price.continuous_shift _ e).measurable (h.continuous v).measurable]
  change (onSupport μ).map (h.price v ∘ g) = _
  rw [← Measure.map_map (h.continuous v).measurable cg.measurable, mapg]

theorem thermal (m : Climate μ) : Nonempty (Thermal H k ht) := by
  have := m.prob
  have := m.reg
  have := isCompact_iff_compactSpace.mp (Measure.isClosed_support (μ := μ)).isCompact
  let ν v := (onSupport μ).map (h.price v)
  have hp (v) : IsProbabilityMeasure (ν v) :=
    (Measure.isProbabilityMeasure_map_iff (h.continuous v).measurable.aemeasurable).2 inferInstance
  refine ⟨{
    μ := ν
    prob := hp
    radon := ?_
    compatible := ?_
    stationary := fun v e => ⟨fun p => p.shift e, Price.continuous_shift ..,
      h.station m e v, fun _ _ _ _ _ => rfl⟩
    integrable := fun v _ _ L T => (Price.continuous_real _ L T).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    arithmetic := ?_ }⟩
  · intro v
    have ir : (ν v).InnerRegular := .map_of_continuous (h.continuous v)
    infer_instance
  · intro v P hP
    have hc := (isCompact_range (h.continuous v)).isClosed
    have full : Set.range (h.price v) ∈ ae (ν v) := by
      apply (mem_ae_map_iff (h.continuous v).measurable.aemeasurable hc.measurableSet).mpr
      simp
    obtain ⟨q, rfl⟩ := Measure.support_subset_of_isClosed hc full hP
    exact h.compatible v q
  · intro X _ L T hn
    have eq (v : Place K) (U) :
        ∫ p, p.real L U ∂(ν v) = ∫ q, (q v).val.real L U ∂μ := by
      calc
        _ = ∫ q, (h.price v q).real L U ∂(onSupport μ) :=
          integral_map (h.continuous v).measurable.aemeasurable
            (Price.continuous_real _ L U).aestronglyMeasurable
        _ = ∫ q, (q v).val.real L U ∂((onSupport μ).map Subtype.val) :=
          (integral_map continuous_subtype_val.measurable.aemeasurable
            (real_continuous v L U).aestronglyMeasurable).symm
        _ = _ := by rw [map_onSupport]
    simp_rw [eq]
    exact m.arithmetic L hn

end Correct

end Cloud

end OAI.NumberTheory.HeckeWeil.T
