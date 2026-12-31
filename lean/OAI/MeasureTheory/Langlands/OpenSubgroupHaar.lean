module

public import OAI.MeasureTheory.Langlands.CompactSubgroupHaar
public import Mathlib.GroupTheory.Index
import OAI.NumberTheory.Langlands.SubMeasure

/-!
# Restricting Haar probability to an open subgroup
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.MeasureTheory.Langlands

open NumberTheory.Langlands

open _root_.MeasureTheory Topology Set
open scoped Pointwise ENNReal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

private lemma subHaar_of_open [CompactSpace G] (U : OpenSubgroup G) :
    subHaar U.toSubgroup = U.index • (haarProb G).restrict (U : Set G) := by
  have he : MeasurableEmbedding U.subtypeₜ :=
    U.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding
  have hr : range U.subtypeₜ = (U : Set G) := Subtype.range_val
  have : CompactSpace U.toSubgroup := inferInstanceAs (CompactSpace U)
  rw [subHaar_eq]
  change (haarProb U).map U.subtypeₜ = _
  rw [← index_smul_comap_haarProb U, Measure.map_smul _ (by fun_prop), he.map_comap, hr]

omit [MeasurableSpace G] [BorelSpace G] in
private theorem index_ne [CompactSpace G] (U : OpenSubgroup G) : U.index ≠ 0 :=
  letI : U.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  Subgroup.FiniteIndex.index_ne_zero

omit [MeasurableSpace G] [BorelSpace G] in
lemma relIndex_ne_zero_of_isOpen {S K : Subgroup G}
    (hS : IsCompact (S : Set G)) (hK : IsOpen (K : Set G)) :
    K.relIndex S ≠ 0 :=
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let U : OpenSubgroup S := ⟨K.subgroupOf S, hK.preimage continuous_subtype_val⟩
  index_ne U

lemma subHaar_inf {S K : Subgroup G}
    (hS : IsCompact (S : Set G)) (hK : IsOpen (K : Set G)) :
    subHaar (S ⊓ K) = (K.relIndex S) • (subHaar S).restrict (K : Set G) := by
  let := isCompact_iff_compactSpace.mp hS
  let U : OpenSubgroup S := ⟨K.subgroupOf S, hK.preimage continuous_subtype_val⟩
  let f : S →ₜ* G := ⟨S.subtype, continuous_subtype_val⟩

  have e : S ⊓ K = U.toSubgroup.map f.toMonoidHom := by
    ext x
    exact ⟨fun ⟨hs,hk⟩ => ⟨⟨_,hs⟩,hk,rfl⟩, by rintro ⟨y,hy,rfl⟩; exact ⟨y.2,hy⟩⟩
  rw [e, ← map_subHaar f U.isClosed.isCompact, subHaar_of_open, Measure.map_smul _ (by fun_prop),
    subHaar_eq, Measure.restrict_map measurable_subtype_coe hK.measurableSet]
  rfl

lemma restrict_subHaar {S K : Subgroup G}
    (hS : IsCompact (S : Set G)) (hK : IsOpen (K : Set G)) :
    (subHaar S).restrict (K : Set G) =
      (K.relIndex S : ℝ≥0∞)⁻¹ • subHaar (S ⊓ K) := by
  rw [subHaar_inf hS hK, ← Nat.cast_smul_eq_nsmul ENNReal, smul_smul,
    ENNReal.inv_mul_cancel (by exact_mod_cast relIndex_ne_zero_of_isOpen hS hK) (by simp),
    one_smul]

lemma subHaar_of_isOpen {S K : Subgroup G}
    (hS : IsCompact (S : Set G)) (hK : IsOpen (K : Set G)) :
    subHaar S (K : Set G) = (K.relIndex S : ℝ≥0∞)⁻¹ := by
  have := prob_subHaar (S := S ⊓ K) (hS.inter_right (K.isClosed_of_isOpen hK))
  rw [← Measure.restrict_apply_univ, restrict_subHaar hS hK,
    Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
