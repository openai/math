module

public import OAI.Geometry.Langlands.DilationRecognition
public import OAI.NumberTheory.Langlands.LampProof
import OAI.NumberTheory.Langlands.Lamp.RecognitionScan
import OAI.Geometry.Langlands.RelativeDisplacement
import OAI.Probability.Langlands.Call
import Mathlib.MeasureTheory.Function.L2Space

/-! # Closure of the Lamp and Recognition interfaces -/

namespace OAI.Geometry.Langlands

open NumberTheory.Langlands Probability.Langlands

universe u

open _root_.MeasureTheory _root_.Filter Set Topology

private theorem data (X : Type*) [Lattice X] [Ranked X] [BT X] [Zero X] :
    Lamp.Data X where
  fin _ := inferInstance
  square x := (memLp_displacement 0 x).integrable_sq
  mass x := displacement_univ 0 x
  mean x := integral_displacement 0 x
  slope x t := by
    have h := (callSecants_callPayoff (integrable_displacement 0 x)).left t
    rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at h
    have hm : Tendsto (fun r => t - r⁻¹) atTop (𝓝[<] t) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · simpa using (tendsto_inv_atTop_zero.const_sub t)
      · filter_upwards [eventually_gt_atTop 0] with r hr
        exact sub_lt_self t (inv_pos.mpr hr)
    have hh := (h.comp hm).neg
    rw [neg_neg] at hh
    refine hh.congr (fun r => ?_)
    simp only [Function.comp_apply, slope_def_field, callPayoff_displacement]
    rw [show t - r⁻¹ - t = -r⁻¹ by ring]
    simp [div_eq_mul_inv, mul_comm]

public theorem recognitionAPI : RecognitionAPI.{u} := by
  let := lampAPI.{u}
  refine ⟨?_, ?_⟩
  · intros Y
    exact Lamp.scannable (data Y)
  · intro Y _ _ _ _ _ _ _ _ _
    let : RankCC Y := BTMetric.rankCC Y
    let := Lamp.scannable (data Y)
    exact Lamp.recognized

end OAI.Geometry.Langlands
