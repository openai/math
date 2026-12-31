module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Pricing
public import OAI.NumberTheory.Langlands.Regularize
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.Gauge.Bid
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Bid
import OAI.NumberTheory.Langlands.RawPP.Height.CutHeight
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotPack
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMass

/-!
# Uniformizing over epochs by the bid formula
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} [LinearOrder ι] {S : Space}

namespace Stage.Priced

variable {T : Stage G ι S} (h : T.Priced)
include h

theorem cost_chart (p : Pack) (i : ι) (d : ℝ) (W : Cut S) :
    T.cost i p.chart d W = (T.gauge i).bill d W := by
  rw [cost, Space.Gauge.bill, Ivl.size, Slots.obj_lo, Pack.base_chart,
    h.seams.mds.atPack_zero, Cut.rk_bot, sub_zero]

theorem bid_chart (p : Pack) (i : ι) {f : Profile G} (hf : f.Jordan)
    {d : ℝ} (hd : 0 ≤ d) :
    ENNReal.ofReal (p.size *
      (T.gauge i).bid d (Cut.place (.single 0) (T.slot p (.single i f)))) =
      ENNReal.ofReal (T.slots.number f d p.size) := by
  let X := T.slots.slot p.chart (.single i f)
  have bid : (T.gauge i).bid d X = p.size *
      (T.gauge i).bid d (Cut.place (.single 0) (T.slot p (.single i f))) := by
    unfold X
    rw [Slots.slot_chart, Slots.atPack, (T.gauge i).bid_copies hd, Pack.card_keys]
    rfl
  rw [← bid, ← Chart.width_chart (G := G) (ι := ι)]
  apply le_antisymm
  · obtain ⟨W, le, _, eq, _⟩ := h.exists_best (p.fresh_chart i) hf hd
    rw [← eq, h.cost_chart]
    exact (T.gauge i).bid_le_bill _ le
  · obtain ⟨W, hw⟩ := (T.gauge i).best_exists hd X
    rw [← hw.bill, ← h.cost_chart p]
    exact h.le_cost (p.fresh_chart i) hf hd hw.le
      (hw.bound ((T.gauge i).flat_axis _) (T.slots.slot_le ..))

omit h in
private theorem run_gap (p : Pack) (i : ι) (f : Profile G)
    {Y} (hy : T.slot p (.single i f) ≤ Y) {d : ℝ} (hd : 0 ≤ d) :
    T.gauge i Y + ENNReal.ofReal (d * gap Y (T.slot p (.single i f))) +
      ENNReal.ofReal (d * (min p.size f.mass / p.size)) =
        T.gauge i Y + ENNReal.ofReal (d * S.len Y) := by
  have e := T.mds.len p (.single i f)
  rw [MP.mass_single] at e
  rw [← e, mul_div_cancel_left₀ _ p.size_pos.ne', add_assoc,
    ← S.rk_eq, ← S.rk_eq,
    ← ENNReal.ofReal_add (mul_nonneg hd (gap_nonneg ..)) (mul_nonneg hd (S.rk_nonneg _)),
    ← mul_add, gap_eq, sup_eq_left.mpr hy, sub_add_cancel]

theorem pull_fee (i j : ι) (p : Pack) {f : Profile G} (hf : f.Jordan)
    {Y} (hy : T.slot p (.single i f) ≤ Y) {d : ℝ} (hd : 0 ≤ d) :
    ∃ W, T.slot p (.single j f) ≤ W ∧
      T.gauge j W + ENNReal.ofReal (d * gap W (T.slot p (.single j f))) ≤
      T.gauge i Y + ENNReal.ofReal (d * gap Y (T.slot p (.single i f))) := by
  obtain ⟨W, hw, e⟩ := (T.gauge j).bid_place_eq hd 0 (T.slot p (.single j f))
  refine ⟨W, hw, ?_⟩
  rw [← ENNReal.add_le_add_iff_right
      (ENNReal.ofReal_ne_top (r := d * (min p.size f.mass / p.size))),
    run_gap p j f hw hd, run_gap p i f hy hd, e]
  refine le_trans ?_ ((T.gauge i).bid_place_le 0 hy)
  rw [← ENNReal.mul_le_mul_iff_right
    (ENNReal.ofReal_pos.mpr p.size_pos).ne' ENNReal.ofReal_ne_top,
    ← ENNReal.ofReal_mul p.size_pos.le, ← ENNReal.ofReal_mul p.size_pos.le,
    h.bid_chart p j hf hd, h.bid_chart p i hf hd]

end Stage.Priced
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
