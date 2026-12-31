module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MatchPrice
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Floor.ExchangeFloor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Pricing
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMetric
import OAI.NumberTheory.Langlands.Profile.ZoomBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.Gauge.SoftLimit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMass
import OAI.NumberTheory.Langlands.SlotPeriod
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleJoin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Ivl.CutCylSize
import OAI.NumberTheory.Langlands.RawPP.Height.CutHeight
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotPack
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotMDS
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSupports
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Bid

/-!
# Reading off the bid from the triangle number
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet


open Set _root_.Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
  [SecondCountableTopology G] [T2Space G]
variable {ι : Type} [LinearOrder ι] [Nonempty ι] [NoMinOrder ι] {S : Space}

namespace Stage

/-- Triangle geometry plus a price formula. -/
structure Auction (T : Stage G ι S) : Prop extends T.slots.Floor where
  bid {j : ι} {Q : Chart G ι} (fp : Q.Fresh j)
      {f : Profile G} (hf : f.Jordan) {d : ℝ} (hd : 0 ≤ d) :
    (T.gauge j).bid d (T.slots.slot Q (.single j f)) =
      T.slots.number f d Q.width + d * (T.slots.obj Q).lo.rk

variable {T : Stage G ι S}

private theorem pack_one (w : Wire) : ∃ p : Pack, p.size = 1 ∧ p.wire ≠ w := by
  refine ⟨⟨0, w.copyᶜ⟩, ?_, ?_⟩
  · exact Nat.cast_one
  · exact fun h => compl_ne_self (congrArg Wire.copy h)

omit [SecondCountableTopology G] [T2Space G] [Nonempty ι] [NoMinOrder ι] in
private theorem lo_one (h : T.slots.Floor)
    {p : Pack} {Q : Chart G ι} (e : p.wire ≠ Q.wire) (n : p.size = 1) :
    (T.slots.box p.chart Q).lo.rk = (T.slots.obj Q).lo.rk := by
  have pq : T.slots.Pair p.chart Q := ⟨h.mds, h.mobile, e⟩
  have a : (T.slots.obj p.chart).lo = ⊥ := by
    rw [Slots.obj_lo]
    exact h.mds.atPack_zero p
  have b : (T.slots.obj p.chart).hi.rk = 1 := by
    rw [Slots.obj_hi, Cut.rk_axis, Pack.card_keys]
    exact n
  rw [Slots.box, Ivl.tensor_lo, a, Cut.bot_tensor, bot_sup_eq,
    Cut.rk_tensor (T.slots.bare_obj Q).lo pq.apart_obj.loK.symm.hiK, b, one_mul]

theorem auction [MatchPricing] (h : T.slots.Floor) : T.Auction := by
  refine ⟨h, ?_⟩
  intro j Q fp f hf d hd
  rcases hd.eq_or_lt with eq|pos
  · subst d
    rw [Space.Gauge.bid_zero, h.left_nil f le_rfl, zero_mul, add_zero]
  obtain ⟨p, n, e⟩ := pack_one Q.wire
  let z : TimeGroup G := (Multiplicative.ofAdd (Real.log d), 1)
  have hz : TimeGroup.scale z = d := Real.exp_log pos
  have a := MatchPricing.bid_eq h.toGenerated
    (Matches.tri (p := p) (z := z) fp e hf (T.gauge j).flat_unit
      (supported_wire _).unitK (supported_wire _).unitK)
  have k := h.size (P := p.chart) (Q := Q) e (f.right z⁻¹)
  rw [Ivl.size_def, lo_one h e n, Chart.width_chart, n] at k
  have w := h.right f z d Q.width
  rw [hz, div_self pos.ne'] at w
  rw [w, sub_eq_iff_eq_add] at k
  rw [Cut.tensor_unit, Cut.tensor_unit, hz, n, one_mul, k, mul_add,
    mul_div_cancel₀ _ pos.ne'] at a
  exact a

namespace Auction

open Langlands

variable (h : T.Auction) {j : ι} {Q : Chart G ι}

omit [SecondCountableTopology G] [T2Space G]

section
omit [NoMinOrder ι]

omit [Nonempty ι] in
private theorem cost_add {d : ℝ} (hd : 0 ≤ d) {W} (w : (T.slots.obj Q).Has W) :
    T.cost j Q d W + ENNReal.ofReal (d * (T.slots.obj Q).lo.rk) =
      (T.gauge j).bill d W := by
  rw [cost, Space.Gauge.bill, add_assoc,
    ← ENNReal.ofReal_add (mul_nonneg hd w.size_nonneg) (mul_nonneg hd (Cut.rk_nonneg _)),
    ← mul_add, Ivl.size_def, sub_add_cancel]

include h

theorem prices : T.Prices := by
  constructor
  · intro j Q fp f hf d hd W e b
    have w : (T.slots.obj Q).Has W :=
      ⟨(h.mds.has_slot ..).1.trans e, b⟩
    have a := (T.gauge j).bid_le_bill d e
    rw [← cost_add hd w, h.bid fp hf hd, ENNReal.ofReal_add (h.toFloor.nonneg ..)
      (mul_nonneg hd (Cut.rk_nonneg _))] at a
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp a
  · intro j Q fp f hf d hd
    let X := T.slots.slot Q (.single j f)
    obtain ⟨W, k⟩ := (T.gauge j).best_exists hd X
    have x : (T.slots.obj Q).Has X := h.mds.has_slot ..
    have w : (T.slots.obj Q).Has W :=
      ⟨x.1.trans k.le, k.bound ((T.period j).flat_obj fp).2 x.2⟩
    refine ⟨W, k.le, w.2, ?_, k.supports (h.mobile.supports_slot Q _)⟩
    have a := k.bill
    unfold X at a
    rw [← cost_add hd w, h.bid fp hf hd, ENNReal.ofReal_add (h.toFloor.nonneg ..)
      (mul_nonneg hd (Cut.rk_nonneg _))] at a
    exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).mp a

theorem tendsto_height (fp : Q.Fresh j) {f : Profile G} (hf : f.Jordan) :
    Tendsto (fun d => ENNReal.ofReal (T.slots.number f d Q.width - d * f.mass)) atTop
      (𝓝 ((T.gauge j).cut (T.slots.slot Q (.single j f)))) := by
  rcases le_total f.mass (max Q.width 0) with a|a
  · apply ((T.gauge j).tendsto_bid_sub _).congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with d hd
    have e := h.mds.size_slot Q (.single j f)
    rw [Ivl.size_def, sub_eq_iff_eq_add, MP.mass_single, min_eq_right a] at e
    rw [h.bid fp hf hd, e, mul_add, add_sub_add_right_eq_sub]
  · have e : Q.width ≤ (Finsupp.single j f).mass := by
      rw [MP.mass_single]; exact (le_max_left _ _).trans a
    rw [(h.mds.slot_full Q).mpr e, ((T.period j).flat_obj fp).2]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with d hd
    have v := h.toFloor.upper f d Q.width
    rw [max_eq_left hd] at v
    exact (ENNReal.ofReal_of_nonpos (sub_nonpos.mpr
      (v.trans (mul_le_mul_of_nonneg_left a hd)))).symm

end

include h

theorem congr {f g : Profile G} (hf : f.Jordan) (hg : g.Jordan) (e : dist f g = 0)
    (d w : ℝ) : T.slots.number f d w = T.slots.number g d w := by
  rcases le_total d 0 with hd|hd
  · rw [h.toFloor.left_nil f hd, h.toFloor.left_nil g hd]
  obtain ⟨j⟩ := ‹Nonempty ι›
  obtain ⟨Q, rfl, fp⟩ := Chart.exists_width_fresh G j w
  have a := (h.mds.slot_interp Q).dist_le (.single j f) (.single j g)
  rw [one_mul, MP.dist_single, e, dist_le_zero] at a
  have b := h.bid fp hf hd
  rw [a, h.bid fp hg hd] at b
  exact add_right_cancel b.symm

theorem concave_left {f : Profile G} (hf : f.Jordan) (w : ℝ) :
    ConcaveOn ℝ (Ici 0) (fun d => T.slots.number f d w) := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  obtain ⟨Q, rfl, fp⟩ := Chart.exists_width_fresh G j w
  refine ⟨convex_Ici _, ?_⟩
  intro d hd e he x y hx hy e1
  have c := (T.gauge j).concaveOn_bid (T.slots.slot Q (.single j f))
  have p := c.2 hd he hx hy e1
  dsimp only at p
  rw [h.bid fp hf hd, h.bid fp hf he, h.bid fp hf (c.1 hd he hx hy e1)] at p
  simp only [smul_eq_mul, mul_add, add_mul] at p ⊢
  linarith only [p]

theorem concave_right {f : Profile G} (hf : f.Jordan) (d : ℝ) :
    ConcaveOn ℝ (Ici 0) (T.slots.number f d) := by
  simpa only [h.toFloor.dual] using h.concave_left hf.dual d

end Auction
end Stage
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
