module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Needle

/-!
# Pin shape arithmetic

Horizontal comparison core, TP.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal

open Studio DC Function


open Scale

variable {I : ℕ → Type}
  {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

variable {x : ℕ} {S : Finset (Place ℚ)} {aux : Place ℚ → Place ℚ}
    {v : Place ℚ} {a b : HB I}

lemma badge_mono (h : a ≤ b) : badge S x a ≤ (badge S x b : HD I K) := by
  rw [badge, badge, mark_le_mark]
  exact HP.stamp_mono S h

lemma pun_mono (h : a ≤ b) : pun x v a ≤ (pun x v b : HD I K) := by
  rw [pun, pun, mark_le_mark]
  exact HP.tag_mono _ h

lemma badge_nonneg (h : 0 ≤ a) : 0 ≤ (badge S x a : HD I K) := by
  rw [badge,mark_nonneg]
  exact HP.stamp_nonneg S h

lemma pun_nonneg (h : 0 ≤ a) : 0 ≤ (pun x v a : HD I K) := by
  rw [pun,mark_nonneg]
  exact HP.tag_nonneg _ h

lemma perch_nonneg (h : 1 ≤ a) : 0 ≤ (perch x aux v a : HD I K) :=
  pun_nonneg (sub_nonneg.mpr h)

lemma pun_le (h : 0 ≤ a) (hv : v ∈ S) : pun x v a ≤ (badge S x a : HD I K) := by
  rw [pun,badge,mark_le_mark]
  apply HP.tag_le_stamp
  · exact Filter.Eventually.of_forall fun _ _ => hv
  · exact h

variable (x S a b)

lemma badge_add : badge S x (a+b) = badge S x a + (badge S x b : HD I K) := by
  rw [badge,HP.stamp_add,map_add]

lemma sum_pun : ∑ v ∈ S, pun x v a = (badge S x a : HD I K) := by
  rw [badge,HP.stamp,map_sum]

end OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal
