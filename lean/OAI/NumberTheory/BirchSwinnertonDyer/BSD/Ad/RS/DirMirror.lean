module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.DirBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.RSMirror

/-! # Energy on mirrored surfaces
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Set Filter Topology Metric
open MeasureTheory
open scoped NNReal ENNReal Real

open scoped ComplexConjugate

variable {M : Type*} [MetricSpace M]

lemma lipAt_conj {f : ℂ → M} {z : ℂ} :
    LipAt (f ∘ conj) z ↔ LipAt f (conj z) := by
  have h (z : ℂ) : LipAt (conj : ℂ → ℂ) z := Complex.conjLIE.isometry.lipschitzWith.lipAt
  refine ⟨fun hf ↦ ?_,fun hf ↦ hf.comp (h z)⟩
  simpa [Function.comp_def] using hf.comp_of_eq (h (conj z)) (by simp)

lemma dir_conj (f : ℂ → M) {s : Set ℂ} (hs : MeasurableSet s) :
    (dir M).mass (f ∘ conj) (conj ⁻¹' s) = (dir M).mass f s := by
  have hc : MeasurePreserving (conj : ℂ → ℂ) := Complex.conjLIE.measurePreserving
  have hemb : MeasurableEmbedding (conj : ℂ → ℂ) :=
    Complex.conjLIE.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have ht : MeasurableSet (s ∩ {x | LipAt f x}) := hs.inter isOpen_lipAt.measurableSet
  have he : {x | LipAt (f ∘ conj) x} = conj ⁻¹' {x | LipAt f x} := ext fun _ ↦ lipAt_conj
  rw [dir_mass_eq, dir_mass_eq,withDensity_apply _ (hc.measurable hs),withDensity_apply _ hs,
    Measure.restrict_restrict (hc.measurable hs),Measure.restrict_restrict hs,he,← preimage_inter,
    ← (hc.restrict_preimage ht).lintegral_comp_emb hemb (fun z ↦ ENNReal.ofReal (dirDensity f z))]
  exact lintegral_congr_ae (((hc.restrict_preimage ht).quasiMeasurePreserving.ae
    (ae_hasSpeed_of_lip (s:=s ∩ {x | LipAt f x}) (fun _ hz ↦ hz.2))).mono
    fun _ hz ↦ congrArg ENNReal.ofReal hz.conj.2)

variable {X : Type} [TopologicalSpace X] [Surface X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

lemma dir_mirror (f : X → M) :
    (show Measure X from (dir M).mass (X:=Mirror X) (f ∘ ofMirror)) = (dir M).mass f := by
  ext s hs
  refine measure_eq_chart hs (fun c u hu hc _ ↦ ?_)
  change (dir M).mass (X:=Mirror X) (f ∘ ofMirror) (ofMirror ⁻¹' (c '' u)) = _
  have he : ofMirror ⁻¹' (c '' u) = c.mirror '' (conj ⁻¹' u) := by
    ext x
    constructor
    · rintro ⟨z,hz,hx⟩
      exact ⟨conj z, by simpa,by simp [hx]⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨conj z,hz,rfl⟩
  rw [he,(dir M).patch c.mirror _ (hu.preimage Complex.continuous_conj.measurable)
    (by rw [Patch.mirror_source]; exact preimage_mono hc),(dir M).patch c _ hu hc]
  exact dir_conj (f ∘ c) hu

lemma dir_mass_mirror (f : X → M) (s : Set X) :
    (dir M).mass (f ∘ ofMirror) (ofMirror ⁻¹' s) = (dir M).mass f s :=
  congrArg (fun μ : Measure X ↦ μ s) (dir_mirror f)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
