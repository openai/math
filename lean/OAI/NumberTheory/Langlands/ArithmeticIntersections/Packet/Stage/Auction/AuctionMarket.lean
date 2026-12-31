module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Stage.Auction
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Stage.BidSmall
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotPack
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartBasic
import OAI.NumberTheory.Langlands.SlotPeriod
import OAI.NumberTheory.Langlands.Profile.ZoomBasic

/-!
# Auction gives Market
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

namespace Stage.Auction

variable {T : Stage G ι S} (h : T.Auction)

include h

section
omit [NoMinOrder ι]

private theorem small {f : Profile G} (hf : f.Jordan) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ d ∈ Icc (0 : ℝ) 1,
      T.slots.number (t.toNNReal • f) d 1 ≤ t * (f.moment + d * f.mass + ε) := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  let p : Pack := ⟨0, ∅⟩
  have ps : p.size = 1 := Nat.cast_one
  filter_upwards [T.bid_small p j ps hf he] with t a d hd
  have e := h.bid (p.fresh_chart j) (hf.smul t.toNNReal) hd.1
  rw [Chart.width_chart, ps, Slots.obj_lo, Slots.slot_chart] at e
  exact (le_add_of_nonneg_right (mul_nonneg hd.1 (Cut.rk_nonneg _))).trans
    (e.ge.trans (a d hd))

private theorem far {f : Profile G} (hf : f.Jordan) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, ∀ d e : ℝ, 0 ≤ d → d ≤ e → C ≤ d + e →
      T.slots.number f d e ≤ d * f.mass + e * f.moment + ε * e := by
  obtain ⟨C, c⟩ := eventually_atTop.mp
    (((tendsto_inv_atTop_nhdsGT_zero).eventually (small h hf he)).and
      (eventually_gt_atTop (0 : ℝ)))
  refine ⟨2 * C, fun d e hd de far => ?_⟩
  obtain ⟨k, pos⟩ := c e (by linarith)
  have dt : e⁻¹ * d ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, by rwa [inv_mul_le_iff₀ pos, mul_one]⟩
  have s := h.toFloor.smul f (e⁻¹).toNNReal d e
  rw [Real.coe_toNNReal _ (by positivity), inv_mul_cancel₀ pos.ne'] at s
  have b := k _ dt
  rw [s] at b
  field_simp at b
  linarith

end

theorem growth {f : Profile G} (hf : f.Jordan) (ε : ℝ) (he : 0 < ε) :
    ∃ C, ∀ d e : ℝ, 0 ≤ d → 0 ≤ e → C ≤ d + e →
      |T.slots.number f d e - min (d * e) (d * f.mass + e * f.moment)| ≤ ε * (d + e) := by
  obtain ⟨c, a⟩ := far h hf he
  obtain ⟨b, p⟩ := far h hf.dual he
  refine ⟨max (max c b) (f.mass * f.moment / ε), fun d e hd he' k => ?_⟩
  rw [max_le_iff, max_le_iff, div_le_iff₀' he] at k
  have pos := mul_nonneg he.le (add_nonneg hd he')
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add', ← min_add_add_right, le_min_iff]
    constructor
    · have u := h.toFloor.upper f d e
      rw [max_eq_left hd, max_eq_left he'] at u
      exact u.trans (le_add_of_nonneg_right pos)
    rcases le_total d e with de|de
    · exact (a d e hd de k.1.1).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hd) he.le))
    · have q := p e d he' de (by rw [add_comm]; exact k.1.2)
      rw [h.toFloor.dual, Profile.mass_dual, Profile.moment_dual,
        add_comm (e * _) (d * _)] at q
      exact q.trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right he') he.le))
  · rw [sub_le_iff_le_add', min_le_iff]
    have l := h.toFloor.lower hf d e
    rw [max_eq_left hd, max_eq_left he', max_def, max_def] at l
    split_ifs at l
    · left; linarith only [l, pos]
    · left; linarith only [l, pos]
    · left; linarith only [l, pos]
    · right; linarith only [l, k.2]

theorem market : Market T.slots.number where
  nonneg := h.toFloor.nonneg
  upper := h.toFloor.upper
  zero := h.toFloor.zero
  mono := h.toFloor.mono
  mono_left f _ _ a e := (h.toFloor.bounds_left f a e).1
  mono_right f _ _ a d := (h.toFloor.bounds_right f a d).1
  lip_left f _ _ a e := (h.toFloor.bounds_left f a e).2
  lip_right f _ _ a d := (h.toFloor.bounds_right f a d).2
  dual := h.toFloor.dual
  zoom := h.toFloor.zoom
  right := h.toFloor.right
  smul := h.toFloor.smul
  lower := h.toFloor.lower
  congr := h.congr
  concave_left := h.concave_left
  concave_right := h.concave_right
  growth := h.growth

end Stage.Auction
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
