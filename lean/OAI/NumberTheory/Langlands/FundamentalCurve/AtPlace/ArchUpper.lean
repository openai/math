module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.ArchBeta
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaws
import OAI.NumberTheory.Langlands.AbsDegree
import OAI.NumberTheory.Langlands.ProlongExists

/-!
# Contact upper bound on positive times
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.AtPlace

open Langlands

open _root_.NumberField _root_.MeasureTheory Set Function _root_.Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

open Langlands.TimeGroup
open scoped ENNReal

def ceiling (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (((1 - Real.exp (-x/2)) ^ 2)⁻¹)

private lemma wave_le {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
    {v : InfinitePlace F} (P : Prolong K ι v)
    (s : Set P.D) (hs : MeasurableSet s) (hp : ∀ x ∈ s, 0 < tau P.D x) :
    symmWave P s ≤ P.massD s := by
  have me : MeasurableEmbedding (Subtype.val : P.D → _) :=
    MeasurableEmbedding.subtype_coe P.D.isClosed'.measurableSet
  have hm := me.measurableSet_image' hs
  rw [symmWave,me.comap_apply,unlambda,withDensity_apply _ hm]
  calc
    _ ≤ ∫⁻ _ in Subtype.val '' s, (1 : ℝ≥0∞) ∂P.fieldContact := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hm]
      rintro _ ⟨x,hx,rfl⟩
      change ENNReal.ofReal (Real.exp (-tau P.D x / 2)) ≤ _
      rw [ENNReal.ofReal_le_one,Real.exp_le_one_iff]
      linarith [hp x hx]
    _ = _ := by
      rw [setLIntegral_one,← P.preserving_massD.map_eq,me.map_apply,
        preimage_image_eq _ me.injective]

variable [LocalLaws K]

private lemma ceiling_abs (x : PlacePt K) (h : x.rational.period = 0)
    (s : Set x.D) (hs : MeasurableSet s) (c : ℝ≥0∞)
    (hc : ∀ d ∈ s, 0 < tau x.D d ∧ ceiling (tau x.D d) ≤ c) :
    x.setup.lam s ≤ c * beta x.D s := by
  let pos := {d : x.D | 0 < tau x.D d}
  have sub : s ⊆ pos := fun d hd => (hc d hd).1
  have hle : x.setup.lam.restrict pos s ≤
      ((beta x.D).restrict pos).withDensity (fun d => ceiling (tau x.D d)) s :=
    LocalLaws.real x h s
  rw [Measure.restrict_apply hs,withDensity_apply _ hs,Measure.restrict_restrict hs,
    inter_eq_self_of_subset_left sub] at hle
  refine hle.trans ?_
  rw [← setLIntegral_const]
  exact lintegral_mono_ae ((ae_restrict_mem hs).mono fun d hd => (hc d hd).2)

private lemma ceiling_rat {v : InfinitePlace ℚ} (P : Prolong K (.id ℚ) v)
    (s : Set P.D) (hs : MeasurableSet s) (c : ℝ≥0∞)
    (hc : ∀ d ∈ s, 0 < tau P.D d ∧ ceiling (tau P.D d) ≤ c) :
    symmWave P s ≤ c * beta P.D s := by
  refine (wave_le P s hs (fun d hd => (hc d hd).1)).trans ?_
  have hp : IsProperMap P.inclAbs := isProperMap_of_comp_of_t2
    (map_continuous _) (continuous_tau _) (proper_tau P.D)
  have me := (IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr
    ⟨hp.continuous,P.inclAbs_injective,hp.isClosedMap⟩).measurableEmbedding
  have h : P.pt.rational.period = 0 := by rw [PlacePt.rational,P.place]; rfl
  have hl := ceiling_abs P.pt h _ (me.measurableSet_image' hs) c
    (by rintro _ ⟨d,hd,rfl⟩; exact hc d hd)
  rwa [← P.map_massD_rat,← P.preserving_beta_rat.map_eq,
    me.map_apply,me.map_apply,preimage_image_eq _ me.injective] at hl

lemma ceiling_complex [StabProjection K] {E : Type} [Field E] [NumberField E] {ι' : ClosureHom ℚ E}
    {w : InfinitePlace E} (Q : Prolong K ι' w) (cw : absDegree w.Comp = 2)
    (s : Set Q.D) (hs : MeasurableSet s) (c : ℝ≥0∞)
    (hc : ∀ d ∈ s, 0 < tau Q.D d ∧ ceiling (tau Q.D d) ≤ c) :
    symmWave Q s ≤ c * beta Q.D s := by
  let v := w.comap (algebraMap ℚ E)
  let P := Prolong.std K (.id ℚ) v
  obtain ⟨b,-⟩ := LocalArc.exists_mapBar P Q (algebraMap ℚ E) rfl
  have rv : absDegree v.Comp = 1 := by
    apply absDegree_eq_one_of_dense
    rw [show (Rat.cast : ℚ → v.Comp) = algebraMap ℚ v.Comp by ext; simp]
    exact v.toPlace.denseRange
  rw [wave_via b rv cw,beta_via b rv cw,mul_left_comm c]
  refine mul_le_mul_right (ceiling_rat P _
    (b.map_isOpenEmbedding.measurableEmbedding.measurableSet_image' hs) _ ?_) _
  rintro _ ⟨x,hx,rfl⟩
  have : P.time (b.map x) = Q.time x := by simp [Prolong.time_apply]
  rw [show tau P.D (b.map x) = tau Q.D x from congrArg Multiplicative.toAdd this]
  exact hc x hx

end OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace
