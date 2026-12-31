module

public import OAI.NumberTheory.Langlands.ConeSum
public import OAI.NumberTheory.Langlands.ConeContraction
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.LinearCombination

/-!
# Cone sums under homogeneous contractions

The radius of the recomputed sum can only increase if each input's
radius is preserved; we give the gap inequality directly via pairings.
Compare Paper 7 Lemma two:m:bary.
-/

public section

namespace OAI.NumberTheory.Langlands

variable {X Y ι : Type*} [MetricSpace X] [Zero X] [CAT0Cone X]
  [MetricSpace Y] [Zero Y] [CAT0Cone Y] {f : X → Y} {s : Finset ι}
  {w : ι → ℝ} {x : ι → X} {b : X} {c : Y}

namespace ConeContraction

lemma coneSum_gap (hf : ConeContraction f) (hr : ∀ i ∈ s, dist (f (x i)) 0 = dist (x i) 0)
    (hb : IsConeWeightedSum s w x b) (hc : IsConeWeightedSum s w (fun i => f (x i)) c) :
    dist b 0 ^ 2 + dist c (f b) ^ 2 ≤ dist c 0 ^ 2 := by
  have h : pairing b b ≤ pairing c (f b) := by
    rw [← hb.eq]
    refine le_trans ?_ (hc.pairing_le _)
    refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hb.nonneg i hi)
    rw [pairing_comm, pairing_comm _ (f b)]
    exact hf.pairing_le (hr i hi) _
  rw [dist_sq_eq c]
  rw [pairing_self] at h
  linear_combination 2 * h + pow_le_pow_left₀ dist_nonneg (hf.radius_le b) 2

lemma coneSum_le (hf : ConeContraction f) (hr : ∀ i ∈ s, dist (f (x i)) 0 = dist (x i) 0)
    (hb : IsConeWeightedSum s w x b) (hc : IsConeWeightedSum s w (fun i => f (x i)) c) :
    dist b 0 ≤ dist c 0 :=
  le_of_sq_le_sq
    ((le_add_of_nonneg_right (sq_nonneg _)).trans (hf.coneSum_gap hr hb hc)) dist_nonneg

lemma coneSum_eq (hf : ConeContraction f) (hr : ∀ i ∈ s, dist (f (x i)) 0 = dist (x i) 0)
    (hb : IsConeWeightedSum s w x b) (hc : IsConeWeightedSum s w (fun i => f (x i)) c)
    (he : dist b 0 = dist c 0) : f b = c := by
  rw [← dist_eq_zero, dist_comm, ← sq_eq_zero_iff]
  have h := hf.coneSum_gap hr hb hc
  rw [he] at h
  apply le_antisymm _ (sq_nonneg _)
  linear_combination h

end ConeContraction

lemma IsGeoCone.projection {S : Set X} (h : IsGeoCone S) (hc : IsComplete S) :
    ConeContraction (geoProj S) := by
  have hp := h.geoConvex.isGeoProj hc ⟨_, h.zero_mem⟩
  refine ⟨fun a b => (hp a).dist_le (hp b), ?_⟩
  suffices hs : ∀ (r : ℝ), 0 ≤ r → ∀ a : X,
      geoProj S (dilate r a) = dilate r (geoProj S a) by
    intro r a
    rw [← dilate_clamp, hs _ (le_max_right ..), dilate_clamp]
  intro r hr a
  rcases hr.eq_or_lt with rfl | hr'
  · simp only [zero_dilate, geoProj_of_mem h.zero_mem]
  symm
  apply IsGeoProj.eq
  apply isGeoProj_of_min h.geoConvex (h.dilate_mem _ (hp a).mem)
  intro y hy
  have he : y = dilate r (dilate r⁻¹ y) := by
    rw [dilate_dilate _ hr (inv_nonneg.mpr hr), mul_inv_cancel₀ hr'.ne', one_dilate]
  rw [he, dist_dilate _ _ hr, dist_dilate _ _ hr]
  exact mul_le_mul_of_nonneg_left ((hp a).min (h.dilate_mem _ hy)) hr

end OAI.NumberTheory.Langlands
