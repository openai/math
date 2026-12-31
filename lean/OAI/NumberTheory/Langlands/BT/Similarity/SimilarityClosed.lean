module

public import OAI.NumberTheory.Langlands.BT.Similarity
public import OAI.NumberTheory.Langlands.BTIntervalCompleteness
import Mathlib.Topology.MetricSpace.Antilipschitz

/-!
# Similarities are closed on bounded parts
-/

public section

namespace OAI.NumberTheory.Langlands.BT.Similarity

open Set

variable {X Y : Type*}
  [Lattice X] [Ranked X] [BT X] [MetricSpace X] [BTMetric X]
  [Lattice Y] [Ranked Y] [BT Y] [MetricSpace Y] [BTMetric Y]
  {f : X → Y} {c : ℝ} (h : Similarity f c)
include h

theorem isUniformEmbedding (hc : 0 < c) : IsUniformEmbedding f := by
  refine (AntilipschitzWith.of_le_mul_dist
    (K := ⟨(√c)⁻¹, inv_nonneg.mpr (Real.sqrt_nonneg _)⟩) ?_).isUniformEmbedding
    h.lipschitz.uniformContinuous
  intro x y
  rw [h.dist]
  exact (inv_mul_cancel_left₀ (Real.sqrt_pos_of_pos hc).ne' _).ge

theorem isClosed_image {S : Set X} (hS : IsComplete S) :
    IsClosed (f '' S) := by
  rcases h.nonneg.eq_or_lt with rfl | hc
  · exact Set.Subsingleton.isClosed (by
      rintro _ ⟨x,_,rfl⟩ _ ⟨y,_,rfl⟩
      rw [← dist_eq_zero, h.dist, Real.sqrt_zero, zero_mul])
  exact ((h.isUniformEmbedding hc).isComplete_iff.mpr hS).isClosed

theorem isClosed_range [RankCC X] (o : X) (hbound : ∀ y : Y, IsScalarBound (f o) y) :
    IsClosed (range f) := by
  apply isClosed_of_closure_subset
  intro y hy
  obtain ⟨s, hlo, hhi⟩ := hbound y
  let t := max s 0
  have hmaps : MapsTo (fun z => Langlands.chop (f o) z t) (range f)
      (f '' Icc (BT.shift o (-t)) (BT.shift o t)) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨_, ⟨le_chop .., chop_le _ _ (le_max_right s _)⟩, h.chop ..⟩
  have he : Langlands.chop (f o) y t = y :=
    chop_eq_self ((BT.shift_mono le_rfl (neg_le_neg (le_max_left s 0))).trans hlo)
      (hhi.trans (BT.shift_mono le_rfl (le_max_left s _)))
  have hcont : Continuous (fun z => Langlands.chop (f o) z t) :=
    BTMetric.continuous_chop.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  have hz := hmaps.closure hcont hy
  dsimp only at hz
  rw [he, (h.isClosed_image (BTMetric.isComplete_Icc _ _)).closure_eq] at hz
  exact image_subset_range _ _ hz

end OAI.NumberTheory.Langlands.BT.Similarity
