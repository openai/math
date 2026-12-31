module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotView
public import OAI.NumberTheory.Langlands.CutObs
import OAI.NumberTheory.Langlands.CutWindow
import OAI.NumberTheory.Langlands.RawPP.Height.CutHeight
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutAlg
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutAxis

/-!
# Cost and specialization of copies
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Cut

private theorem axes {S : PP Mat} {K : Finset Key} {k : Key} (e : k ∉ K) :
    Disjoint (axis {k} : Cut S) (axis K) := by
  classical
  rw [disjoint_iff, ← axis_inter,
    Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_singleton_left.mpr e),
    axis_empty]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections.Packet Cut

namespace RawPP.Height

variable {S : PP Mat} (h : S.Height) {B C X Y : Cut S}

theorem cut_sup_split (b : h.Flat B) (c : h.Flat C) (d : Disjoint B C)
    (x : X ≤ B) (y : Y ≤ C) :
    h.cut (X ⊔ Y) = h.cut X + h.cut Y := by
  refine le_antisymm (h.cut_sup_le _ _) ?_
  have e : (X ⊔ Y) ⊓ B = X := by
    rw [sup_inf_assoc_of_le Y x, (d.symm.mono_left y).eq_bot, sup_bot_eq]
  have f : ((X ⊔ Y) ⊔ B) ⊓ C = Y := by
    rw [sup_comm X Y, sup_assoc, sup_eq_right.mpr x,
      sup_inf_assoc_of_le B y, d.eq_bot, sup_bot_eq]
  have g := h.cut_inf_le ((X ⊔ Y) ⊔ B) C
  rw [f, c.eq, add_zero] at g
  have k := h.cut_submod (X ⊔ Y) B
  rw [e, b.eq, add_zero] at k
  rw [add_comm]
  exact (add_le_add g le_rfl).trans k

theorem cut_copies (K : Finset Key) (p : S.pred Mat.one) :
    h.cut (copies K p) = K.card * h p := by
  classical
  induction K using Finset.induction_on with
  | empty => simp [copies]
  | insert k K e ih =>
      have f : copies (insert k K) p = place (.single k) p ⊔ copies K p := by simp [copies]
      rw [f, h.cut_sup_split (h.flat_axis _) (h.flat_axis _) (axes e)
        (place_single_le_axis (by simp) p) (copies_le ..),
        h.cut_place, ih, Finset.card_insert_of_notMem e, Nat.cast_add, Nat.cast_one, add_mul,
        one_mul, add_comm]

theorem flat_copies {p : S.pred Mat.one} (e : h p = 0) (K : Finset Key) :
    h.Flat (copies K p) := by rw [Flat, h.cut_copies, e, mul_zero]

end RawPP.Height

namespace Obs

variable {R : Type} [Ring R] [PartialOrder R]
  {S T : RankPP Mat R} (o : Obs S T)

theorem cut_sup_disjoint {X Y : Cut S} (d : Disjoint (o.cut X) (o.cut Y)) :
    o.cut (X ⊔ Y) = o.cut X ⊔ o.cut Y := by
  rw [← cutBonus_zero_iff_sup, cutBonus_zero_iff_inf]
  refine le_antisymm (le_inf (o.cut_mono inf_le_left) (o.cut_mono inf_le_right)) ?_
  rw [d.eq_bot]; exact bot_le

theorem cut_copies (K : Finset Key) (p : S.pred Mat.one) :
    o.cut (copies K p) = copies K (o.sp p) := by
  classical
  induction K using Finset.induction_on with
  | empty => simp [copies]
  | insert k K e ih =>
      simp only [copies, Finset.sup_insert]
      change o.cut (place _ p ⊔ copies K p) = _
      rw [o.cut_sup_disjoint, ih, o.cut_place]
      · rfl
      · rw [ih, o.cut_place]
        exact (axes e).mono (place_single_le_axis (by simp) _) (copies_le ..)

end Obs
end OAI.NumberTheory.Langlands
