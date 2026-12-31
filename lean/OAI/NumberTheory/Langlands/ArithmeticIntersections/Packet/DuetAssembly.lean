module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Lens

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Plus
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Pricing
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.WeakDLO
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.MDS.Extend
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Duet.Sharp
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Duet.Focus
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Duet.Floor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Auction
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.LensApply
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotMDS
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSize
import OAI.NumberTheory.Langlands.RawPP.Height.CutHeight

/-!
# Any stabilized receipt satisfies Plus
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} [LinearOrder ι] {S : Space}

private theorem stage_bid {T : Stage G ι S} (pr : T.Priced) {j : ι} {Q : Chart G ι}
    (hq : Q.Fresh j) {f : Profile G} (hf : f.Jordan) {d : ℝ} (hd : 0 ≤ d) :
    (T.gauge j).bid d (T.slots.slot Q (.single j f)) =
      T.slots.number f d Q.width + d * (T.slots.obj Q).lo.rk := by
  let I := T.slots.obj Q
  let X := T.slots.slot Q (.single j f)
  have x : I.Has X := pr.seams.mds.has_slot ..
  have nn := pr.seams.market.nonneg f d Q.width
  have bot := mul_nonneg hd I.lo.rk_nonneg
  have bill (W) (w : I.Has W) : (T.gauge j).bill d W =
      T.cost j Q d W + ENNReal.ofReal (d * I.lo.rk) := by
    rw [Stage.cost, Space.Gauge.bill, add_assoc,
      ← ENNReal.ofReal_add (mul_nonneg hd w.size_nonneg) bot,
      ← mul_add, Ivl.size_def, sub_add_cancel]
  apply (ENNReal.ofReal_eq_ofReal_iff (T.gauge j).bid_nonneg (add_nonneg nn bot)).mp
  rw [ENNReal.ofReal_add nn bot]
  apply le_antisymm
  · obtain ⟨W, le, b, cost, _⟩ := pr.exists_best hq hf hd
    rw [← cost, ← bill W ⟨x.1.trans le, b⟩]
    exact (T.gauge j).bid_le_bill d le
  · obtain ⟨W, w⟩ := (T.gauge j).best_exists hd X
    have b : W ≤ I.hi := w.bound ((T.gauge j).flat_axis _) x.2
    change _ ≤ ENNReal.ofReal ((T.gauge j).bid d X)
    rw [← w.bill, bill W ⟨x.1.trans w.le, b⟩]
    exact add_le_add (pr.le_cost hq hf hd w.le b) le_rfl

namespace Station

open Duet

variable {K : WordKit} {A : Station G ι K} {T : K.Stabilization} {m : A.MDS}
variable {N : Profile G → ℝ → ℝ → ℝ} {h : ℝ → Profile G → ℝ≥0∞}
  {E : (TimeGroup G → ℝ) → ℝ≥0∞} (r : A.Receipt T N h E)

local notation "F" => A.forum T m

include r

private theorem number_agree (sem : (F).slots.Seams)
    (j : ι) (q : Slice G ι) (f : Profile G) {d : ℝ} (hd : 0 ≤ d) :
    (F).slots.number f d q.width = N f d q.width := by
  rcases hd.eq_or_lt with e | lt
  · subst d
    have zero {n : Profile G → ℝ → ℝ → ℝ} (mk : Market n) : n f 0 q.width = 0 :=
      le_antisymm ((mk.upper f 0 _).trans_eq (by simp)) (mk.nonneg ..)
    exact (zero sem.market).trans (zero r.market).symm
  · obtain ⟨p, b, hp, _, eq⟩ := r.exists_width j d lt
    let u : Slice G ι := ⟨p.level, hp, b⟩
    have w : (u.chart ∅).wire ≠ (q.chart univ).wire :=
      fun e => empty_ne_univ (congrArg Wire.copy e)
    have k := small_isLUB u q A T m f
    rw [sem.size w, Slice.width_chart, Slice.width_chart] at k
    change u.width = d at eq
    rw [← eq]
    exact k.unique (r.small ..)

variable {s : (A.forum T m).Strong} (pr : ((A.forum T m).stage s).Priced)
variable (q : Slice G ι) (j : ι) (hq : ∀ i ∈ q.base.support, i < j)

local notation "Q" => q.chart univ
local notation "iQ" => Wire.place (Chart.wire Q)

include hq

private theorem value_agree (f : Profile G) :
    value T (A.gauge j) iQ (stationSize q.level) (A.ask q j f) = h q.width f := by
  erw [value, dot, RawPP.Height.cut_place]
  exact r.cost j (Q).pack q.high q.base hq f

include pr

private theorem price_agree {f : Profile G} (hf : f.Jordan) {d : ℝ} (hd : 0 ≤ d) :
    price T (A.gauge j) iQ (stationSize q.level) (A.rootSlot q) (A.ask q j f) d =
      N f d q.width := by
  have k := stage_bid pr («Q» := Q) (j := j) hq hf hd
  change (T.gauge (A.gauge j)).bid d ((F).slots.slot Q (.single j f)) =
    (F).slots.number f d (Q).width + d * ((F).slots.obj Q).lo.rk at k
  erw [focus_bid m q.high f hd, Slots.obj_lo, Slots.atPack,
    Cut.rk_copies, PreForum.core_slots, A.slot_forum_high T m (Q).pack q.high,
    placed, T.len_put, Pack.card_keys, ← Pack.size, size_high _ q.high,
    Slice.width_chart, number_agree r pr.seams j q f hd] at k
  erw [price, mul_sub, mul_left_comm _ d, sub_eq_iff_eq_add]
  exact k

variable [T2Space G] [SecondCountableTopology G] [NoMinOrder ι]

private theorem pair_prices (p : ℕ) (hp : 2 ≤ p) (C : Cap (A.gauge j) (stationWord p))
    (f : Profile G) (hf : f.Jordan) :
    C.Recovery (stationSize q.level) (A.rootSlot q) (A.ask q j f) (h q.width f) ∧
    ∀ d, 0 ≤ d →
      C.Attains (stationSize q.level) (A.rootSlot q) (A.ask q j f) d (N f d q.width) := by
  let u : Pack := ⟨p, ∅⟩
  have P : Pair u (Q).pack :=
    ⟨fun e => empty_ne_univ (congrArg Wire.copy e), hp, q.high⟩
  have t : Ticket T (A.gauge j) P.loc (dot T iQ (A.ask q j f)) :=
    P.ticket m pr.seams.toGenerated hq hf
  have flat := m.flat q.level j q.base hq
  have le : A.rootSlot q ≤ A.ask q j f := m.mono q.level le_self_add
  constructor
  · rw [← value_agree r q j hq]
    exact C.recovers P.dis flat le (stationSize_pos q.level) t.press
  · intro d hd
    rw [← price_agree r pr q j hq hf hd]
    obtain ⟨_, k⟩ := first_exists (T.gauge (A.gauge j)) hd (dot T iQ (A.ask q j f))
    exact C.attains P.dis flat le (stationSize_pos q.level) hd k.toBest (t.first hd k)

omit hq pr

theorem Receipt.plusVia [WeakDLO] [Stabilization] [Nonempty ι] [NoMaxOrder ι]
    (mds : A.MDS) (hi : A.Indisc T) : A.Plus N h := by
  have hi' : (A.forum T mds).Indisc := A.indisc_forum T mds hi
  have strong := WeakDLO.strong _ (A.weak_forum T mds) hi'
  have priced := Stabilization.priced ((A.forum T mds).stage strong) hi'
  constructor
  · intro q j hq f
    rw [← value_agree r q j hq]
    exact floor_height _ _ _ (stationSize_pos _) _
  · intro q j hq p hp C
    exact mds.extend_recovery q j C _ (r.law.recover _) (fun f hf =>
      (pair_prices r priced q j hq p hp C f hf).1)
  · intro q j hq f hf d hd
    rw [← price_agree r priced q j hq hf hd]
    exact floor_bid _ _ _ (stationSize_pos _) _ _ hd
  · intro q j hq p hp C f hf
    exact (pair_prices r priced q j hq p hp C f hf).2

end Station
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
