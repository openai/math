module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Palace.Tiller
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Assay
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Sheets
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Read

/-!
# Reading a seat
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk

open Studio Scale CX REC Palace

variable {ep : Unit} [Epoch ep]
  {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {d : Desk K} {I : Batch} {x : ℕ}

section Stamp
variable (d I x)

lemma tub_address (t : ℝ) :
    d.leaf x (HP.const I (d.tub x t)) =
      offset I d.v (Arc.float d.S x t t) := by
  rw [leaf_tub, offset_apply, base, sub_eq_add_neg]
  refine congrArg _ (((Arc.draw_stock d.S x (HB.draw_const t)).neg.eq
    (Arc.draw_float ..)).mpr (.of_forall fun _ _ ↦ ?_))
  rw [Arc.slipway, Arc.ink_self]

lemma flush_address (t : ℝ) :
    d.leaf x (HP.const I (d.flush x t)) =
      offset I d.v (Arc.float d.S x t 0) := by
  rw [leaf_flush, offset_apply, base, sub_eq_add_neg]
  simp only [Arc.float, Arc.stock, map_zero, HP.stamp_zero, sub_zero]

end Stamp

variable {R : Type} [Ring R] {J : Type} {F : Fabric R (HD I K)}

lemma peek_stamp (t s) (w : d.Rollup F J x) :
    peekStamp x t s w = d.atPrice x _ w :=
  (atPrice_eq w (n := 6)
    ((offset I d.v).mono (Arc.port_le_float ..))).symm

lemma good_leaf (h : d.Valid) (spin : F.Spin) (w : d.Rollup F J x)
    (peeks : ∀ k, swift k → ∀ j, d.peek x k w j ∈ spin.dot ∅ _ 1) :
    GoodLeaf spin w := by
  intro n j
  obtain ⟨k, sw, lo⟩ := h.bill_cofinal I x n
  rw [← atPrice_nest, ← atPrice_up w (h.roof_bill I x sw) lo]
  exact (spin.dots_up ∅ lo 1).maps (peeks k sw j)

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk
