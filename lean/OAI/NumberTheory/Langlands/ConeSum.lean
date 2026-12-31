module

public import OAI.NumberTheory.Langlands.CAT0Mean
public import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.LinearCombination

/-!
# Weighted cone sum

Characterization as a scaled barycenter. Variance identities and
contraction. Compare Paper 7, Lemma two:m:bary.
-/

public section

namespace OAI.NumberTheory.Langlands

variable {ι X : Type*} [MetricSpace X] [Zero X] {s : Finset ι} {w : ι → ℝ} {x y : ι → X}
  {b c : X}

namespace IsConeWeightedSum

/-- Pairing characterization for a cone sum: maximizes
`2 ∑ wᵢ ⟨xᵢ,p⟩ - |p|²`, with value its squared radius. -/
lemma gap (hb : IsConeWeightedSum s w x b) (p : X) :
    2 * (∑ i ∈ s, w i * pairing (x i) p) - pairing p p + dist b p ^ 2 ≤ pairing b b := by
  rw [dist_sq_eq, ← pairing_self, ← pairing_self]
  linear_combination 2 * hb.pairing_le p

lemma unique (hb : IsConeWeightedSum s w x b) (hc : IsConeWeightedSum s w x c) :
    b = c := by
  have h₁ := hb.pairing_le c
  have h₂ := hc.pairing_le b
  rw [hc.eq] at h₁
  rw [hb.eq, pairing_comm c b] at h₂
  rw [← dist_eq_zero, ← sq_eq_zero_iff]
  apply le_antisymm _ (sq_nonneg _)
  rw [dist_sq_eq, ← pairing_self, ← pairing_self]
  linear_combination h₁ + h₂

lemma sum_spec (hb : IsConeWeightedSum s w x b) :
    IsConeWeightedSum s w x (coneWeightedSum s w x) :=
  Classical.epsilon_spec ⟨_, hb⟩

lemma eq_sum (hb : IsConeWeightedSum s w x b) : b = coneWeightedSum s w x :=
  hb.unique hb.sum_spec

lemma dist_le [CAT0 X] (hb : IsConeWeightedSum s w x b) (hc : IsConeWeightedSum s w y c) :
    dist b c ≤ ∑ i ∈ s, w i * dist (x i) (y i) := by
  rcases (dist_nonneg (x := b) (y := c)).eq_or_lt with h | h
  · rw [← h]
    exact Finset.sum_nonneg fun i hi => mul_nonneg (hb.nonneg i hi) dist_nonneg
  have hk : (∑ i ∈ s, w i * pairing (x i) b) - (∑ i ∈ s, w i * pairing (x i) c)
      - (∑ i ∈ s, w i * pairing (y i) b) + (∑ i ∈ s, w i * pairing (y i) c)
      ≤ dist b c * ∑ i ∈ s, w i * dist (x i) (y i) := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have := hb.nonneg i hi
    linear_combination w i * (abs_le.mp (pairing_quadrilateral (x i) (y i) b c)).2
  rw [hb.eq, hc.eq] at hk
  apply (mul_le_mul_iff_right₀ h).mp
  rw [← sq, dist_sq_eq, ← pairing_self, ← pairing_self]
  linear_combination hk + hb.pairing_le c + hc.pairing_le b + pairing_comm c b

end IsConeWeightedSum

lemma geoEnergy_eq (s : Finset ι) (w : ι → ℝ) (x : ι → X) (p : X) :
    geoEnergy s w x p = (∑ i ∈ s, w i * pairing (x i) (x i)) +
      (∑ i ∈ s, w i) * pairing p p - 2 * ∑ i ∈ s, w i * pairing (x i) p := by
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dist_comm, dist_sq_eq, pairing_self, pairing_self]
  ring

namespace IsGeoMean

private lemma pairing_gap (hb : IsGeoMean s w x b) (p : X) :
    (∑ i ∈ s, w i * pairing (x i) p) - (∑ i ∈ s, w i) * pairing b p ≤
      (∑ i ∈ s, w i * pairing (x i) b) - (∑ i ∈ s, w i) * pairing b b := by
  have h := hb.variance p
  rw [geoEnergy_eq, geoEnergy_eq, dist_sq_eq, ← pairing_self, ← pairing_self] at h
  linear_combination h / 2

variable [CAT0Cone X]

lemma pairing_eq (hb : IsGeoMean s w x b) :
    ∑ i ∈ s, w i * pairing (x i) b = (∑ i ∈ s, w i) * pairing b b := by
  apply le_antisymm
  · have h := hb.pairing_gap (dilate 2 b)
    simp only [pairing_dilate_right _ _ zero_le_two, mul_left_comm _ (2 : ℝ),
      ← Finset.mul_sum] at h
    linear_combination h
  · simpa only [pairing_zero, mul_zero, Finset.sum_const_zero, sub_self, sub_nonneg]
      using hb.pairing_gap 0

lemma pairing_le (hb : IsGeoMean s w x b) (p : X) :
    ∑ i ∈ s, w i * pairing (x i) p ≤ (∑ i ∈ s, w i) * pairing b p := by
  linear_combination hb.pairing_gap p + hb.pairing_eq

lemma energy_eq (hb : IsGeoMean s w x b) :
    geoEnergy s w x b = (∑ i ∈ s, w i * pairing (x i) (x i)) -
      (∑ i ∈ s, w i) * pairing b b := by
  rw [geoEnergy_eq, hb.pairing_eq]
  ring

lemma isConeWeightedSum (hb : IsGeoMean s w x b) :
    IsConeWeightedSum s w x (dilate (∑ i ∈ s, w i) b) := by
  have h := hb.weights.pos.le
  refine ⟨hb.weights.nonneg, fun p => by rw [pairing_dilate _ _ h]; exact hb.pairing_le p, ?_⟩
  rw [pairing_dilate _ _ h]
  simp only [pairing_dilate_right _ _ h, mul_left_comm _ (∑ i ∈ s, w i), ← Finset.mul_sum,
    hb.pairing_eq]

end IsGeoMean

variable [CAT0Cone X]

lemma isGeoMean_iff_isConeWeightedSum (hw : GeoWeights s w) :
    IsGeoMean s w x b ↔ IsConeWeightedSum s w x (dilate (∑ i ∈ s, w i) b) := by
  refine ⟨IsGeoMean.isConeWeightedSum, fun h => ⟨hw, fun p => ?_⟩⟩
  have he := h.eq
  rw [pairing_dilate _ _ hw.pos.le] at he
  simp only [pairing_dilate_right _ _ hw.pos.le, mul_left_comm _ (∑ i ∈ s, w i),
    ← Finset.mul_sum] at he
  have he' := mul_left_cancel₀ hw.pos.ne' he
  rw [geoEnergy_eq, geoEnergy_eq, dist_sq_eq, ← pairing_self, ← pairing_self, he']
  have hp := h.pairing_le p
  rw [pairing_dilate _ _ hw.pos.le] at hp
  linear_combination 2 * hp

omit [CAT0Cone X] in
lemma isConeWeightedSum_of_zero_total (hw : ∀ i ∈ s, 0 ≤ w i)
    (hz : ∑ i ∈ s, w i = 0) (x : ι → X) :
    IsConeWeightedSum s w x 0 := by
  have hz' := (Finset.sum_eq_zero_iff_of_nonneg hw).mp hz
  refine ⟨hw, fun p => ?_, by simp⟩
  rw [zero_pairing, Finset.sum_eq_zero (fun i hi => by rw [hz' i hi, zero_mul])]

lemma isConeWeightedSum_coneWeightedSum [CompleteSpace X]
    (hw : ∀ i ∈ s, 0 ≤ w i) (x : ι → X) :
    IsConeWeightedSum s w x (coneWeightedSum s w x) := by
  rcases (Finset.sum_nonneg hw).eq_or_lt with hz | hp
  · exact (isConeWeightedSum_of_zero_total hw hz.symm x).sum_spec
  · obtain ⟨b, hb⟩ := exists_isGeoMean ⟨hw, hp⟩ x
    exact hb.isConeWeightedSum.sum_spec

lemma coneWeightedSum_eq [CompleteSpace X] [Nonempty X]
    (hw : ∀ i ∈ s, 0 ≤ w i) (x : ι → X) :
    coneWeightedSum s w x = dilate (∑ i ∈ s, w i) (geoMean s w x) := by
  rcases (Finset.sum_nonneg hw).eq_or_lt with hz | hp
  · rw [← hz, zero_dilate]
    exact (isConeWeightedSum_of_zero_total hw hz.symm x).eq_sum.symm
  · exact (isGeoMean_geoMean ⟨hw, hp⟩ x).isConeWeightedSum.eq_sum.symm

end OAI.NumberTheory.Langlands
