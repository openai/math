module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Accuracy
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Brush

/-!
# Pixel: time probes for Y

P9 TP.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel

open Langlands


open Scale Filter Real

lemma Letter.time {K : Type} [Group K] [TopologicalSpace K] (l : LieQuotient K) :
    Letter l (fun z => z.1.toAdd) := by
  refine ⟨1, le_rfl, continuous_fst.toAdd, ?_, ?_⟩
  · intro x
    rw [one_mul,one_mul]
    linarith [add_one_le_exp |x.1.toAdd|]
  · intro x y X _
    rw [one_mul,one_mul]
    exact (le_add_of_nonneg_right (norm_nonneg X)).trans (le_mul_of_one_le_left
      (by positivity) (one_le_exp_iff.mpr (by positivity)))

lemma blur_tiny : ∀ᶠ n in uf.f, blur n < 1/50 := by
  have t : QP' (fun _ => 100) := qp_std _
  filter_upwards [blur_space' t 0] with n h
  norm_num at h
  linarith

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] {I : ℕ → Type}

lemma Brush.Reads.thin {b : Brush I K} (h : b.Reads (fun _ _ z => z.1.toAdd)) :
    ∀ᶠ n in uf.f, ∀ i t, ∃ L : ℝ, L < 1/50 ∧ ∃ c : ℝ, ∀ z,
      0 < (b.c n i).F t z → z.1.toAdd ∈ Set.Icc c (c+L) := by
  filter_upwards [blur_tiny,h] with n hn u i t
  refine ⟨_,hn,((b.c n i).tag t).1.toAdd - blur n/2,?_⟩
  intro z hz
  obtain ⟨x,y⟩ := abs_le.mp ((u i).2 t z hz)
  constructor <;> linarith

end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel

