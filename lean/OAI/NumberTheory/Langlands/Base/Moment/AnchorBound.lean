module

public import OAI.NumberTheory.Langlands.Base.ArtinDepthInput.PrimeDepth
public import OAI.NumberTheory.Langlands.Base.Moment.ConjProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IdealBasic
import OAI.NumberTheory.Langlands.TimeGroup.ArchLemmas

/-!
# Domination at infinity (`fc:O10:infinity`)
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Base.Moment

open _root_.MeasureTheory TimeGroup GField Set Filter ArithmeticIntersections Arith
open scoped ENNReal
attribute [local instance] galLie

structure Ante (B : Base) : Prop where
  input (F : GField) : B.ArtinDepthInput F
  level (F : GField) : (B.artin F).IsLevel
  transition {F E : GField} (h : F ≤ E) :
    (B.artin E).Transition (B.artin F) (TimeGroup.map (resC h))

variable {F E : GField}

private lemma dominate (q : qi ≤ E) {a : Profile E.G} (ha : a.ContactTest)
    {b : TimeGroup qi.G → ℝ} (c : Continuous b) (n : 0 ≤ b)
    (p : ∀ z, z ≠ 1 → 0 < b z) :
    ∃ s : ℝ, 0 ≤ s ∧
      a.toFun ≤ᵐ[archMean E] ((s • b) ∘ TimeGroup.map (resC q)) := by
  let K := tsupport a ∩ Prod.snd ⁻¹' (insert 1 (conjugations E))
  let r := TimeGroup.map (resC q)
  have hk : IsCompact K :=
    a.hasCompactSupport.inter_right ((isClosed_discrete _).preimage continuous_snd)
  have pos (z) (hz : z ∈ K) : 0 < b (r z) := by
    apply p; intro h
    rcases hz.2 with i | m
    · have e : z = 1 := Prod.ext (show (r z).1 = _ from congrArg Prod.fst h) i
      exact ha.off (e ▸ hz.1)
    · have j : (res q) z.2 = 1 := congrArg Prod.snd h
      exact one_notMem_conjugations le_rfl (j ▸ res_mem_conjugations q m)
  obtain ⟨s,hs⟩ := hk.exists_bound_of_continuousOn (ha.continuous.continuousOn.div
    (c.comp r.continuous).continuousOn (fun z hz => (pos z hz).ne'))
  refine ⟨max s 0, le_max_right .., ?_⟩
  filter_upwards [archMean_ae E] with z hz
  by_cases h : z ∈ tsupport a
  · exact (div_le_iff₀ (pos z ⟨h,hz⟩)).mp
      ((le_abs_self _).trans ((hs z ⟨h,hz⟩).trans (le_max_left ..)))
  · rw [image_eq_zero_of_notMem_tsupport h]
    exact mul_nonneg (le_max_right ..) (n _)
lemma archCone_pull (k : F ≤ E) {f} (hf : InCone (archMean F) f) :
    InCone (archMean E) (f ∘ TimeGroup.map (resC k)) := by
  refine ⟨fun z => hf.nonneg _, ?_⟩
  have : Nonempty (conjugations E) := (conjugations_nonempty E).to_subtype
  have : Nonempty (conjugations F) := (conjugations_nonempty F).to_subtype
  rw [archMean, integrable_measureAvg]
  intro c
  apply Integrable.comp_measurable _ (TimeGroup.map (resC k)).continuous.measurable
  change Integrable f (Measure.map (TimeGroup.map (resC k)) _)
  rw [map_archLambda]
  have i := hf.integrable
  rw [archMean, integrable_measureAvg] at i
  exact i ⟨_,res_mem_conjugations k c.prop⟩

namespace Ante

variable {B : Base} (h : Ante B) {f g : TimeGroup F.G → ℝ}
include h

lemma restrict :
    (B.artin F).intensity.restrict (archSet _) = archMean F := by
  rw [(h.input F).intensity, restrict_artinLambda_archSet]

lemma mask (hf : InCone (archMean F) f) :
    InCone (B.artin F).intensity ((archSet _).indicator f) := by
  refine ⟨indicator_nonneg (fun _ _ => hf.nonneg _), ?_⟩
  rw [integrable_indicator_iff (measurable_archSet _), IntegrableOn, h.restrict]
  exact hf.integrable

lemma archCone (hf : InCone (B.artin F).intensity f) : InCone (archMean F) f := by
  rw [← h.restrict]
  exact hf.mono_measure Measure.restrict_le_self

lemma project (k : F ≤ E) (hf : InCone (archMean F) f) :
    (B.artin E).contactIdeal
        ((archSet _).indicator (f ∘ TimeGroup.map (resC k))) =
    (B.artin F).contactIdeal ((archSet _).indicator f) := by
  let r := TimeGroup.map (resC k)
  have one : (1 : TimeGroup F.G) ∉ archSet _ := fun x => x zero_mem_primeTimes
  have e : (archSet _).indicator (f ∘ r) = ((archSet _).indicator f) ∘ r := by
    rfl
  rw [e]
  exact (h.input E).law.project (f := resC k) (h.level F) (surjective_res k)
    (h.transition k) (h.mask hf) (indicator_of_notMem one _)

lemma mask_le (l : f ≤ᵐ[archMean F] g) :
    (archSet _).indicator f ≤ᵐ[(B.artin F).intensity] (archSet _).indicator g := by
  rw [← h.restrict] at l
  filter_upwards [(ae_restrict_iff' (measurable_archSet _)).mp l] with z hz
  by_cases b : z ∈ archSet _
  · simpa [b] using hz b
  simp [b]

lemma bound (an : B.Anchored B.infinity) {a : Profile F.G} (ha : a.ContactTest) :
    ∃ s : ℝ, 0 ≤ s ∧ ∃ I : B.R.Ideal, B.infinity.path (-s) = I.form ∧
      I ≤ (B.artin F).contactIdeal ((archSet _).indicator a.toFun) := by
  obtain ⟨_,b,c,n,p,i,_,e⟩ := an
  rw [integrable_indicator_iff (measurable_archSet _), IntegrableOn, h.restrict] at i
  obtain ⟨E,k,q⟩ : ∃ E, F ≤ E ∧ qi ≤ E := ⟨F ⊔ qi, le_sup_left, le_sup_right⟩
  obtain ⟨s,hs,d⟩ := dominate q (ha.pull (resC k)) c n p
  refine ⟨s,hs,_,e s hs,?_⟩
  have bn : InCone (archMean qi) b := ⟨n,i⟩
  have an := h.archCone ((h.input F).law.cone ha)
  have j : (archSet _).indicator (s • b) = s • ((archSet _).indicator b) :=
    indicator_const_smul _ s b
  rw [← j, ← h.project q (bn.smul hs), ← h.project k an]
  exact (h.input E).law.ideal.toIdealLaw.ae_antitone
    (h.mask (archCone_pull k an)) (h.mask (archCone_pull q (bn.smul hs))) (h.mask_le d)

end Ante
end OAI.NumberTheory.Langlands.Base.Moment
