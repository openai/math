module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Forum.WallSpec
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Draw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.KneeLaw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleJoin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CellOps

/-!
# Corectangular walls
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} [LinearOrder ι] {S : Space}

namespace Forum

open Langlands

variable (T : Forum G ι S) {p q : Pack} {X Y : MP G ι}

private theorem back_disjoint (w : p.wire ≠ q.wire) {j} (x : X.Fresh j) (y : Y.Fresh j)
    {s t : Strip G} (u : s.mass ≤ p.size - X.mass) (v : t.mass ≤ q.size - Y.mass) :
    Disjoint (T.pulse p q j s t) (T.back p q X Y) := by
  have pair : T.slots.Pair (p.chart.cut X) (q.chart.cut Y) := ⟨T.slotMDS, T.mobile, w⟩
  have k := pair.size_rect (Finsupp.single j s.profile) (Finsupp.single j t.profile)
  rw [T.slotMDS.rect_cut (P := p.chart) (Q := q.chart) T.mobile w (x.add_single _) (y.add_single _),
    T.rect_parent, Chart.width_cut, Chart.width_cut, Chart.width_chart,
    Chart.width_chart, MP.mass_single, MP.mass_single, Strip.mass_profile, Strip.mass_profile,
    min_eq_right (u.trans (le_max_left ..)), min_eq_right (v.trans (le_max_left ..))] at k
  let H := T.pulse p q j s t
  let F := T.back p q X Y
  change (H ⊔ F).rk - F.rk = s.mass * t.mass at k
  have r : H.rk = s.mass * t.mass := by
    unfold H pulse PreForum.seat
    rw [(T.mobile.upright ..).rk (T.mobile.apart_atPack q (apart_wire_wire.mpr w) _),
      T.slotMDS.rk_atPack, T.slotMDS.rk_atPack, MP.mass_single, MP.mass_single,
      Strip.mass_profile, Strip.mass_profile,
      min_eq_right (u.trans (sub_le_self _ (MP.mass_nonneg X))),
      min_eq_right (v.trans (sub_le_self _ (MP.mass_nonneg Y)))]
  change Disjoint H F
  refine disjoint_iff.mpr (Cut.eq_of_le_of_rk_ge bot_le ?_).symm
  rw [Cut.rk_inf, Cut.rk_bot, r]
  linarith only [k]

variable [NoMaxOrder ι]

omit [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] in
private theorem later (X : MP G ι) : ∀ᶠ j in atTop, X.Fresh j := by
  have h : ∀ᶠ j in atTop, ∀ k : X.support, k.val < j :=
    eventually_all.mpr fun k => eventually_gt_atTop _
  exact h.mono fun _ a i hi => a ⟨i, hi⟩

variable [T2Space G]

theorem wall_back (w : p.wire ≠ q.wire) (z : TimeGroup G)
    (x : X.Jordan) (y : Y.Jordan) (u : X.mass < p.size) (v : Y.mass < q.size) :
    T.Wall p q z (T.back p q X Y) (Seam.combine z X Y) where
  flat := by
    filter_upwards [later X, later Y] with j i k
    exact ((T.period j).flat_box ((p.fresh_chart j).cut i) ((q.fresh_chart j).cut k)).1
  apart := by
    filter_upwards [Strip.tendsto_mass_thin z (ge_mem_nhds (sub_pos.mpr v))] with t ht
    filter_upwards [later X, later Y] with j i k
    filter_upwards [Strip.tendsto_mass_thin (1 : TimeGroup G) (ge_mem_nhds (sub_pos.mpr u))]
      with s hs using T.back_disjoint w i k hs ht
  bins i := by
    have k := T.bins_pair p q (x i) (y i) 1 z
    rw [inv_one, Profile.zoom_one] at k
    exact k.mono fun _ _ _ e => e.mono fun _ l => (eventually_gt_atTop i).mono fun _ ij =>
      l.mono fun _ h => specialize_both w ij h

end Forum
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
