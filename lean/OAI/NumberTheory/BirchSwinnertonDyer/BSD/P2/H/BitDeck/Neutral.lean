module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Deck
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Neutral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.LawCore

/-!
# All masses realized
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.BitDeck

open _root_.CategoryTheory CategoryTheory Limits MeasureTheory ProbabilityTheory Set Filter
open scoped ZeroObject

variable {A : Arith}


private lemma quantile (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (x : ℝ) (hx : 0 < x) (hx' : x < 1) : ∃ a, μ.real (Ici a) = x := by
  let f (a : ℝ) := ∫ _y in Ici a, (1 : ℝ) ∂μ
  have h : Tendsto f atBot (nhds 1) := by
    simpa [f, Measure.real, Function.comp_def] using
      (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_Ici_atBot μ)
  have h' : Tendsto f atTop (nhds 0) := tendsto_integral_Ici_zero tendsto_id
  obtain ⟨a,ha⟩ := (h.eventually (lt_mem_nhds hx')).exists
  obtain ⟨b,hab,hb⟩ := ((eventually_ge_atTop a).and (h'.eventually (gt_mem_nhds hx))).exists
  have hc : ContinuousOn f (Ici a) :=
    (integrable_const _).integrableOn.continuousOn_Ici_primitive_Ici
  obtain ⟨c,_,h⟩ := intermediate_value_Icc' hab (hc.mono Icc_subset_Ici_self)
    (show x ∈ _ from ⟨le_of_lt hb,le_of_lt ha⟩)
  exact ⟨c, by simpa [f] using h⟩

/-- Neutral objects realize every nonnegative mass. We take cuts of
a nondegenerate clear Gaussian score. -/
theorem exists_neutral (D : BitDeck A) {m : ℝ} (hm : 0 ≤ m) :
    ∃ X : A.C, Neutral X ∧ mass X = m := by
  rcases hm.eq_or_lt with e | h
  · exact ⟨0,inferInstance,mass_zero.trans e⟩
  obtain ⟨n,hn⟩ := exists_nat_gt m
  have hn' : (0:ℝ) < n := h.trans hn
  let v := (Real.log (Nat.card Bool)).toNNReal
  have hv : v ≠ 0 := (Real.toNNReal_pos.mpr (Real.log_pos (by simp))).ne'
  have := nullSingletonClass_gaussianReal (μ := 0) hv
  obtain ⟨a,ha⟩ := quantile (gaussianReal 0 v) (m / n) (div_pos h hn') ((div_lt_one hn').mpr hn)
  let U := (D.minus Bool).level a
  have hu : Clear U := D.minus_hyaline Bool a
  have := hu.neutral
  have hm' : mass (sat U : A.C) = m / n := by
    rw [hu.rational.mass_sat, ← Score.law_Ici, D.minus_law]
    exact ha
  refine ⟨⨁ fun _ : Fin n => (sat U : A.C),inferInstance,?_⟩
  simp [mass_biproduct, hm', mul_div_cancel₀ _ hn'.ne']

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.BitDeck
