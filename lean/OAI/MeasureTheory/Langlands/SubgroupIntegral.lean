module

public import OAI.MeasureTheory.Langlands.HaarProb
public import OAI.NumberTheory.Langlands.OpenSubgroup
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import OAI.NumberTheory.Langlands.TimeGroupIndex

public section

namespace OAI.MeasureTheory.Langlands
open _root_.MeasureTheory MeasureTheory.Measure

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (S : OpenSubgroup G)

theorem haarProb_openSubgroup_eq :
    haarProb S =
      (S.toSubgroup.index : ENNReal) • (haarProb G).comap Subtype.val := by
  have h := S.isOpen.measurableSet
  have he := MeasurableEmbedding.subtype_coe h
  have : IsMulLeftInvariant ((haarProb G).comap (Subtype.val : S → G)) :=
    IsMulLeftInvariant.comap (f := S.toSubgroup.subtype) _ he
  have : IsProbabilityMeasure
      ((S.toSubgroup.index : ENNReal) • (haarProb G).comap (Subtype.val : S → G)) := by
    constructor
    erw [Measure.smul_apply, smul_eq_mul, he.comap_apply, Set.image_univ, Subtype.range_coe]
    exact (Subgroup.index_mul_measure S.toSubgroup h (haarProb G)).trans measure_univ
  exact (eq_haarProb _).symm

theorem integral_haarProb_openSubgroup {f : G → ℝ} (h : ∀ x ∉ S, f x = 0) :
    (∫ x, f x ∂haarProb G) = (∫ x : S, f x ∂haarProb S) / S.toSubgroup.index := by
  rw [eq_div_iff (Nat.cast_ne_zero.mpr (Subgroup.FiniteIndex.index_ne_zero (H := S.toSubgroup))),
    haarProb_openSubgroup_eq, integral_smul_measure, ENNReal.toReal_natCast,
    smul_eq_mul, mul_comm]
  congr 1
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S) h]
  let : MeasureSpace G := ⟨haarProb G⟩
  exact (integral_subtype S.isOpen.measurableSet f).symm

end OAI.MeasureTheory.Langlands
