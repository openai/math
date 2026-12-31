module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Run
import OAI.NumberTheory.Langlands.Lovasz
import OAI.NumberTheory.Langlands.ERealIntegral

/-! # From threshold bounds to integrated height, and the zero-height case -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory Filter ProbabilityTheory
open scoped _root_.Topology

namespace Degree

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] {D : Degree L}

/-- In a neutral bundle, zero cost implies every closed cut has zero degree. -/
lemma Neutral.ge_of_clear (hd : D.Neutral) {x : Score2 L} (h : D.cost x = 0) (t : ℝ) :
    D (x.ge t) = 0 := by
  let f := D.layer x
  have hf : Measurable f := D.measurable_layer x
  rw [cost, lovasz, eIntegral_nonpos_eq (Eventually.of_forall <| hd.layer_nonpos x)] at h
  have hz : ∫⁻ s, (-f s).toENNReal = 0 := by simpa [f] using h
  refine le_antisymm (hd.1 _) ?_
  by_contra! ht
  let := Ranked.metricSpace L
  obtain ⟨a,ha,hlt⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp <|
    (x.toScore.tendsto_ge_left t).eventually (D.usc _ 0 ht)
  have hn := (lintegral_eq_zero_iff hf.neg.ereal_toENNReal).mp hz
  have hnull : volume (Set.Ioo a t) = 0 := by
    apply measure_mono_null _ hn
    intro s hs he
    have kn : -f s ≤ 0 := EReal.toENNReal_eq_zero_iff.mp he
    have kn' : 0 ≤ D (x.ge s) := by simpa [f,hd.layer_eq] using kn
    exact not_le_of_gt (hlt hs) kn'
  simp [Real.volume_Ioo, not_le_of_gt (show a < t from ha)] at hnull

end Degree

namespace ArithmeticIntersections.Selection
open Arith

variable {R : Arith} [Coherent R] {A : Row R.B} {x : R.generic A}

lemma level_zero (hd : A.dim = 1) (hn : A.bdl.Neutral)
    (hx : R.rowCost x = 0) : LevelBudget x 0 := by
  rw [rowCost_of_dim_one R hd] at hx
  intro t
  have h : A.bdl.d ((A.toScore x).ge t) = 0 :=
    (neutral_degree R hn).ge_of_clear hx t
  simp [h]
lemma LevelBudget.cost (hd : A.dim = 1) (hn : A.bdl.Neutral)
    {H : ℝ} (hx : LevelBudget x H) (h : 0 ≤ H) :
    R.rowCost x ≤ H := by
  rw [rowCost_of_dim_one R hd, Degree.cost, Degree.lovasz, EReal.neg_le]
  let v := (dist x 0 ^ 2).toNNReal
  calc
    _ ≤ eIntegral volume (fun t => ↑(-(gaussianPDFReal 0 v t * H))) := by
      have hi : Integrable (fun t => -(gaussianPDFReal 0 v t * H)) volume :=
        ((integrable_gaussianPDFReal 0 v).mul_const H).neg
      rw [eIntegral_coe hi, integral_neg, integral_mul_const]
      by_cases hv : v = 0
      · simpa [hv,gaussianPDFReal_zero_var] using h
      · simp [integral_gaussianPDFReal_eq_one _ hv]
    _ ≤ _ := eIntegral_mono fun t => by
      rw [(neutral_degree R hn).layer_eq, EReal.coe_neg]
      exact EReal.neg_le.mp (hx t)

end ArithmeticIntersections.Selection
end OAI.NumberTheory.Langlands
