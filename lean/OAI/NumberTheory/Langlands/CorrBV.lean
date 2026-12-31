module

public import OAI.NumberTheory.Langlands.CorrVariation
public import Mathlib.Topology.EMetricSpace.BoundedVariation

@[expose] public section

namespace OAI.NumberTheory.Langlands

open MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}

/-- The cumulative variation certifies variation. -/
lemma certificate_of_bv (h : BoundedVariationOn f univ) :
    ∃ v : ℝ → ℝ, (∀ x, v x ∈ Icc 0 (eVariationOn f univ).toReal) ∧
      ∀ x y, x ≤ y → ‖f y - f x‖ ≤ v y - v x := by
  refine ⟨fun x => (eVariationOn f (Iic x)).toReal, fun x => ?_, fun x y hxy => ?_⟩
  · exact ⟨ENNReal.toReal_nonneg, ENNReal.toReal_mono h
      (eVariationOn.mono _ (subset_univ _))⟩
  · have hb := eVariationOn.add_le_union f (s := Iic x) (t := Icc x y)
      (fun _ ha _ hb => le_trans ha hb.1)
    have hu : Iic x ∪ Icc x y ⊆ Iic y :=
      union_subset (Iic_subset_Iic.mpr hxy) (fun _ h => h.2)
    have he := ENNReal.toReal_mono (h.mono (subset_univ _))
      (hb.trans (eVariationOn.mono _ hu))
    rw [ENNReal.toReal_add (h.mono (subset_univ _)) (h.mono (subset_univ _))] at he
    rw [← dist_eq_norm]
    refine le_trans ((h.mono (subset_univ (Icc x y))).dist_le ⟨hxy, le_rfl⟩ ⟨le_rfl, hxy⟩) ?_
    exact le_sub_iff_add_le'.mpr he

theorem shift_le_bv (h : BoundedVariationOn f univ) (t : ℝ) :
    ∫ x, ‖f (x+t) - f x‖ ≤ (eVariationOn f univ).toReal * |t| := by
  obtain ⟨_, hb, hv⟩ := certificate_of_bv h
  exact shift_le_certificate hb hv t

theorem IsCorrInput.of_bv (hc : HasCompactSupport f)
    (h : BoundedVariationOn f univ) : IsCorrInput f := by
  obtain ⟨_, hb, hv⟩ := certificate_of_bv h
  exact of_certificate hc hb hv

end OAI.NumberTheory.Langlands
