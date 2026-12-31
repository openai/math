module

public import OAI.NumberTheory.Langlands.FundamentalCurve.FieldWaveContact.FieldWave
import OAI.NumberTheory.Langlands.LambdaLemmas

import OAI.NumberTheory.Langlands.FundamentalCurve.WaveContact.PlaceIntegral
import OAI.NumberTheory.Langlands.Proportion

/-!
# Field wave-contact formula: assembly
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve

open MeasureTheory.Langlands
open _root_.MeasureTheory _root_.Topology Set
open scoped Pointwise ENNReal

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

private theorem aux
    {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F} {v : Place F} (P : Prolong K ι v)
    {s : Set (ZF K ι)} (hs : MeasurableSet s) :
    ((KF K ι).index : ℝ≥0∞) * (∫⁻ x in placeFiber K ι v, x.contact (ZF.subtype K ι '' s) ∂placeMeasure K) =
      TimeGroup.conjAvg P.fieldContact s := by
  let μ := placeMeasure K
  let A := placeFiber K ι v
  have hA : MeasurableSet A := (isOpen_placeFiber _ _ _).measurableSet
  let i := ZF.subtype K ι
  have hi : MeasurableEmbedding i := (ZF.subtype_isOpenEmbedding _ _).measurableEmbedding
  have hc := PlacePt.measurable_contact_apply (hi.measurableSet_image' hs)
  let d : ℝ≥0∞ := absDegree v.Comp
  let f := fun x : PlacePt K => d * x.contact (i '' s)
  have h (z : ZF K ι) : (∫⁻ x in A, f (i z • x) ∂μ) = ∫⁻ x in A, f x ∂μ := by
    have e := (measurePreserving_smul (i z) μ).restrict_preimage hA
    have he : (fun x ↦ i z • x) ⁻¹' A = A := by ext; simp [A, i, PlacePt.place_smul]
    rw [he] at e
    exact e.lintegral_comp (measurable_const.mul hc)
  have E : (∫⁻ x in A, f x ∂μ) = μ A * TimeGroup.conjAvg P.fieldContact s := by
    calc _ = ∫⁻ g, ∫⁻ x in A, f (i (1,g) • x) ∂μ ∂haarProb (KF K ι) := by
           simp [h]
         _ = _ := ?_
    rw [lintegral_lintegral_swap, mul_comm, ← setLIntegral_const]
    · refine setLIntegral_congr_fun hA fun x hx => ?_
      have hx' : x.place ι = v := hx
      have ax : TimeGroup.conjAvg P.fieldContact = TimeGroup.conjAvg (x.fieldContact ι) := by
        obtain ⟨z,hz⟩ := (PlacePt.place_eq_place ..).mp (P.place.trans hx'.symm)
        rw [← hz, PlacePt.fieldContact_smul, TimeGroup.conjAvg_map_conj]
      rw [ax, TimeGroup.conjAvg_apply _ hs]
      refine lintegral_congr fun g => ?_
      rw [← Measure.map_apply (by fun_prop) hs, ← PlacePt.fieldContact_smul,
          PlacePt.fieldContact, PlacePt.place_smul, hx', Measure.smul_apply,
          hi.comap_apply, nsmul_eq_mul]
    · exact ((measurable_const.mul hc).comp (by fun_prop)).aemeasurable
  have hd : d ≠ 0 := Nat.cast_ne_zero.mpr (absDegree_pos _).ne'
  have hd' : d ≠ ∞ := ENNReal.natCast_ne_top _
  have hn : (KF K ι).index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  dsimp only [f, A, i, μ] at E
  rw [lintegral_const_mul' _ _ hd', placeMeasure_placeFiber] at E
  apply (ENNReal.mul_right_inj hd hd').mp
  rw [mul_left_comm, E, ← mul_assoc,
    ENNReal.mul_div_cancel (Nat.cast_ne_zero.mpr hn) (by simp)]

theorem fieldWaveContact [Wave K] [WaveContact K] : FieldWaveContact K := by
  constructor
  intro F _ _ ι P
  ext s hs
  have hi := TimeGroup.measurableEmbedding_incl (KF K ι)
  have hu : ⋃ v, placeFiber K ι v = univ := by ext; simp
  rw [Wave.omegaSub, TimeGroup.lambda_subMeasure, TimeGroup.subMeasure,
    Measure.smul_apply, hi.comap_apply, WaveContact.lambda_apply (hi.measurableSet_image' hs),
    Measure.sum_apply _ hs, ← setLIntegral_univ, ← hu, lintegral_iUnion,
    nsmul_eq_mul, ← ENNReal.tsum_mul_left]
  · exact tsum_congr fun v => aux K (P v) hs
  · exact fun _ => (isOpen_placeFiber _ _ _).measurableSet
  · exact fun _ _ h => disjoint_left.mpr fun _ hx hy => h (hx.symm.trans hy)
