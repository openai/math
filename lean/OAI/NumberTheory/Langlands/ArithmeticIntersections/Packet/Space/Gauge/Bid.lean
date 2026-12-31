module

public import OAI.NumberTheory.Langlands.Regularize
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotView
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Bid
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutAxisRank
import OAI.NumberTheory.Langlands.RawPP.Height.CutHeight

/-!
# Amplification of bids
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Cut
open scoped ENNReal

namespace Space.Gauge

variable {S : Space} (h : S.Gauge) {d : ℝ}

theorem bid_split (hd : 0 ≤ d) {X Y B C : Cut S}
    (b : h.Flat B) (c : h.Flat C) (e : Disjoint B C) (x : X ≤ B) (y : Y ≤ C) :
    h.bid d (X ⊔ Y) = h.bid d X + h.bid d Y := by
  refine le_antisymm (le_trans ?_ (h.bid_submod hd X Y)) ?_
  · exact le_add_of_nonneg_right h.bid_nonneg
  have u := h.bid_submod hd (X ⊔ Y) B
  have v := h.bid_submod hd ((X ⊔ Y) ⊔ B) C
  have k : X ⊔ Y ⊔ B ⊔ C = B ⊔ C := by
    rw [sup_assoc, sup_eq_right.mpr (sup_le_sup x y)]
  rw [h.bid_flat hd b] at u
  rw [k, h.bid_flat hd (b.sup c), rk_sup_of_disjoint e, h.bid_flat hd c] at v
  linarith [h.bid_mono d (show X ≤ (X ⊔ Y) ⊓ B from le_inf le_sup_left x),
    h.bid_mono d (show Y ≤ ((X ⊔ Y) ⊔ B) ⊓ C from
      le_inf (le_sup_right.trans le_sup_left) y)]

theorem bid_place_le (k : Key) {p q : S.pred Mat.one} (le : p ≤ q) :
    ENNReal.ofReal (h.bid d (place (.single k) p)) ≤ h q + ENNReal.ofReal (d * S.len q) := by
  simpa only [bill, h.cut_place, rk_place] using h.bid_le_bill d
    (place_le_place (e := .single k) |>.mpr le)

theorem bid_place_eq (hd : 0 ≤ d) (k : Key) (p : S.pred Mat.one) :
    ∃ q ≥ p, h q + ENNReal.ofReal (d * S.len q) =
      ENNReal.ofReal (h.bid d (place (.single k) p)) := by
  obtain ⟨W, hw⟩ := h.best_exists hd (place (.single k) p)
  have wk : W.In (Frame.single k).range := by
    simpa using le_axis.mp
      (hw.bound (h.flat_axis {k}) (place_single_le_axis (k := k) (by simp) _))
  obtain ⟨q, rfl⟩ := wk.exists_place
  exact ⟨q, place_le_place.mp hw.le,
    by simpa only [bill, h.cut_place, rk_place] using hw.bill⟩

theorem bid_place_congr (hd : 0 ≤ d) (i j : Key) (p : S.pred Mat.one) :
    h.bid d (place (.single i) p) = h.bid d (place (.single j) p) := by
  suffices ∀ i j, h.bid d (place (.single i) p) ≤ h.bid d (place (.single j) p) from
    le_antisymm (this i j) (this j i)
  intro i j
  apply (ENNReal.ofReal_le_ofReal_iff h.bid_nonneg).mp
  obtain ⟨q, le, e⟩ := h.bid_place_eq hd j p
  exact (h.bid_place_le i le).trans_eq e

theorem bid_copies (hd : 0 ≤ d) (K : Finset Key) (p : S.pred Mat.one) :
    h.bid d (copies K p) = K.card * h.bid d (place (.single 0) p) := by
  classical
  induction K using Finset.induction_on with
  | empty => simp [copies, h.bid_flat hd h.flat_bot]
  | insert k K hk ih =>
      have dis : Disjoint (axis {k} : Cut S) (axis K) := by
        rw [disjoint_iff, ← axis_inter,
          Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_singleton_left.mpr hk),
          axis_empty]
      have e : copies (insert k K) p = place (.single k) p ⊔ copies K p := by simp [copies]
      rw [e, h.bid_split hd (h.flat_axis _) (h.flat_axis _) dis
        (place_single_le_axis (k := k) (by simp) p) (copies_le ..),
        ih, h.bid_place_congr hd k 0, Finset.card_insert_of_notMem hk]
      push_cast
      ring

end Space.Gauge
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
