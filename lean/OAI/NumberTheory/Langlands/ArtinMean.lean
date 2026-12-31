module

public import OAI.NumberTheory.Langlands.TimeGroupArtin
public import OAI.NumberTheory.Langlands.FiniteOffOne
import OAI.NumberTheory.Langlands.TimeGroup.ArchLemmas
import OAI.NumberTheory.Langlands.LFieldConjugations

/-! Uniform averaging over a finite type. -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory Filter
open scoped ENNReal

section
variable {ι X : Type*} [MeasurableSpace X] (μ : ι → Measure X)

lemma lintegral_measureAvg (f : X → ℝ≥0∞) :
    (∫⁻ x, f x ∂measureAvg μ) =
      (Nat.card ι : ℝ≥0∞)⁻¹ * ∑' i, ∫⁻ x, f x ∂μ i := by
  rw [measureAvg, lintegral_smul_measure, lintegral_sum_measure, smul_eq_mul]

variable [Finite ι]

lemma measureAvg_apply (s) :
    measureAvg μ s = (Nat.card ι : ℝ≥0∞)⁻¹ * ∑' i, μ i s := by
  rw [measureAvg, Measure.smul_apply, Measure.sum_apply_of_countable, smul_eq_mul]

lemma measureAvg_zero_iff (s) : measureAvg μ s = 0 ↔ ∀ i, μ i s = 0 := by
  rw [measureAvg_apply, mul_eq_zero_iff_left
    (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)), ENNReal.tsum_eq_zero]

lemma ae_measureAvg {p : X → Prop} :
    (∀ᵐ x ∂measureAvg μ, p x) ↔ ∀ i, ∀ᵐ x ∂μ i, p x := by
  simp only [ae_iff, measureAvg_zero_iff]

lemma le_card_smul_measureAvg (i) :
    μ i ≤ (Nat.card ι : ℝ≥0∞) • measureAvg μ := by
  let : Nonempty ι := ⟨i⟩
  rw [measureAvg, smul_smul, ENNReal.mul_inv_cancel
    (Nat.cast_pos.mpr Nat.card_pos).ne' (ENNReal.natCast_ne_top _), one_smul]
  exact Measure.le_sum μ i

variable [Nonempty ι]

lemma measureAvg_const (ν : Measure X) :
    measureAvg (fun _ : ι => ν) = ν := by
  let := Fintype.ofFinite ι
  ext s
  rw [measureAvg_apply, tsum_fintype, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, ← Nat.card_eq_fintype_card, ← mul_assoc,
    ENNReal.inv_mul_cancel (Nat.cast_pos.mpr Nat.card_pos).ne' (ENNReal.natCast_ne_top _),
    one_mul]

lemma FiniteOffOne.measureAvg [One X] [TopologicalSpace X]
    (h : ∀ i, FiniteOffOne (μ i)) : FiniteOffOne (measureAvg μ) where
  zero := (measureAvg_zero_iff _ _).mpr (fun i => (h i).zero)
  lt_top hs hn := by
    let := Fintype.ofFinite ι
    rw [measureAvg_apply, tsum_fintype]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (Nat.cast_pos.mpr Nat.card_pos))
      (ENNReal.sum_lt_top.mpr (fun i _ => (h i).lt_top hs hn))

variable {E : Type*} [NormedAddCommGroup E]

lemma integrable_measureAvg {f : X → E} :
    Integrable f (measureAvg μ) ↔ ∀ i, Integrable f (μ i) := by
  refine ⟨fun hf i => hf.of_measure_le_smul (ENNReal.natCast_ne_top _) (le_card_smul_measureAvg μ i),
    fun hf => (integrable_sum_measure hf (summable_of_hasFiniteSupport
      (Set.toFinite _))).smul_measure
      ((ENNReal.inv_lt_top.mpr (Nat.cast_pos.mpr Nat.card_pos)).ne)⟩

lemma integral_measureAvg [NormedSpace ℝ E] {f : X → E}
    (hf : Integrable f (measureAvg μ)) :
    (∫ x, f x ∂measureAvg μ) = (Nat.card ι : ℝ)⁻¹ • ∑' i, ∫ x, f x ∂μ i := by
  let := Fintype.ofFinite ι
  rw [measureAvg, integral_smul_measure, Measure.sum_fintype,
    integral_finsetSum_measure (fun i _ => (integrable_measureAvg μ).mp hf i),
    ENNReal.toReal_inv, ENNReal.toReal_natCast, tsum_fintype]

end

namespace TimeGroup
variable (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]

lemma finiteOffOne_archMean : FiniteOffOne (archMean K) :=
  FiniteOffOne.measureAvg _ (fun _ => finiteOffOne_archLambda _)

lemma archMean_le_artinLambda : archMean K ≤ artinLambda K :=
  fun s => by rw [artinLambda, Measure.add_apply]; exact le_self_add

omit [IsGalois ℚ K] in
lemma archMean_ae :
    ∀ᵐ z ∂archMean K, z.2 = 1 ∨ z.2 ∈ conjugations K :=
  (ae_measureAvg _).mpr fun c => (archLambda_ae c.val).mono
    (fun _ h => h.elim Or.inl (fun hz => Or.inr (hz.symm ▸ c.property)))

lemma archMean_singleton {c} (hc : conjugations K = {c}) :
    archMean K = archLambda c := by
  refine (congrArg measureAvg ?_).trans (measureAvg_const (ι := conjugations K) _)
  exact funext fun d => congrArg _ (Set.mem_singleton_iff.mp (hc ▸ d.property))

omit [IsGalois ℚ K] in
lemma archMean_pos (s) :
    0 < archMean K s ↔ ∃ c ∈ conjugations K, 0 < archLambda c s := by
  rw [archMean, pos_iff_ne_zero, Ne, measureAvg_zero_iff, not_forall, Subtype.exists]
  simp only [exists_prop, pos_iff_ne_zero, Ne]

end TimeGroup
end OAI.NumberTheory.Langlands
