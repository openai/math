module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.WaveSum
public import OAI.NumberTheory.Langlands.Picard
public import OAI.NumberTheory.Langlands.FundamentalCurve.FieldWaveContact.FieldWave

/-!
# Picard wave assembly
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.AtPlace

open _root_.MeasureTheory Set GlobalLanglandsGroup TimeGroup
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  [HasPicard K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}

abbrev BorelClasses : Prop := ∀ (F : Type) [Field F] [NumberField F], BorelSpace (IdeleClass F)

private lemma summand [BorelSpace (IdeleClass F)] {v : Place F} (P : Prolong K ι v)
    {s : Set (IdeleClass F)} (hs : MeasurableSet s) :
    symmWave P (pic P ⁻¹' s) =
      unlambda (conjAvg P.fieldContact) (picard K ι ⁻¹' s) := by
  have hm := (map_continuous (picard K ι)).measurable hs
  rw [show pic P ⁻¹' s = Subtype.val ⁻¹' (picard K ι ⁻¹' s) by
        ext; rw [mem_preimage,pic_apply]; rfl,
    ← Measure.map_apply measurable_subtype_coe hm,map_symmWave]
  simp only [unlambda,withDensity_apply _ hm,← lintegral_indicator hm]
  refine (lintegral_conjAvg_class _ ((?_ : Measurable _).indicator hm) ?_).symm
  · fun_prop
  · intro z x
    have hz : z*x*z⁻¹ ∈ picard K ι ⁻¹' s ↔ x ∈ picard K ι ⁻¹' s := by
      change picard K ι (z*x*z⁻¹) ∈ s ↔ picard K ι x ∈ s
      rw [map_mul,map_mul,map_inv,mul_comm (picard K ι z),mul_inv_cancel_right]
    simp [indicator]
    classical
    exact if_congr hz rfl rfl

theorem waveSum (B : BorelClasses) [Wave K] [PicardWave K] [FieldWaveContact K] :
    WaveSum K where
  formula {F _ _ ι} P s hs ho := by
    have := B F
    have h : Wave.omegaSub (KF K ι) =
        Measure.sum (fun v => unlambda (conjAvg (P v).fieldContact)) := by
      rw [← unlambda_lambda (Wave.omegaSub _),FieldWaveContact.lambda_eq_sum P, unlambda,
        withDensity_sum]
      rfl
    have hp : classicalKernel F s = Wave.omegaSub (KF K ι) (picard K ι ⁻¹' s) := by
      rw [← PicardWave.kernel (K := K) ι,mapOffOne_apply (map_continuous _).measurable hs ho]
    rw [classicalKernel,Measure.sum_apply _ hs,h,
      Measure.sum_apply _ ((map_continuous _).measurable hs)] at hp
    simp_rw [summand _ hs]
    rw [← hp]
    exact tsum_congr fun v => Measure.map_apply (map_continuous _).measurable hs

end OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace
