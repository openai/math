module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Duet.Ledger
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Seams
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Duet.Meter
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Forum.CoinResidual
import OAI.NumberTheory.Langlands.RawPP.Height.CutHeight
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSupports
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutRect

/-!
# Buying penalized tickets locally
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} [LinearOrder ι] {S : Space}
namespace Duet
variable {T : Forum G ι S} {j : ι} {p q : Pack}

namespace Ledger

open Langlands

section
variable (L : Ledger T j p q)

private theorem free_sup {X Y} (x : L.pay X 0) (y : L.pay Y 0) :
    L.pay (X ⊔ Y) 0 :=
  L.mono (L.sup x y) (by simp)

private theorem free_many {κ : Type} {X : κ → Cut S} (x : ∀ k, L.pay (X k) 0) (s : Finset κ) :
    L.pay (s.sup X) 0 := by
  classical
  induction s using Finset.induction with
  | empty => simpa using L.bot
  | insert _ _ _ ih =>
    rw [Finset.sup_insert]
    exact L.free_sup (x _) ih

private theorem tile {f g : MP G ι} (hf : f.Fresh j) (hg : g.Fresh j) :
    L.pay (T.slots.atPack p f ⊗ᵤ T.slots.atPack q g) 0 := by
  have k := L.inf (L.left hf) (L.right hg)
  rwa [← (T.mobile.upright ..).inf_tensor_inf (Upright.axis _)
      L.apart (T.mobile.apart_atPack _ (apart_wire_wire.mpr L.ne) _),
    inf_eq_left.mpr (T.slots.atPack_le ..), inf_eq_right.mpr (T.slots.atPack_le ..)] at k

end

variable [NoMinOrder ι] {Q : Chart G ι} (L : Ledger T j p Q.pack)

private theorem free_tri (gen : T.slots.Generated) (hq : Q.Fresh j) (f : Profile G) :
    T.slots.tri p.chart Q f ∈ closure {Z | L.pay Z 0} := by
  have hp : (p.chart : Chart G ι).base.Fresh j := by
    change (0 : MP G ι).Fresh j
    simp [Finsupp.Fresh]
  change Q.base.Fresh j at hq
  have box : L.pay (T.slots.box p.chart Q).lo 0 :=
    L.free_sup (L.left hp) (L.right hq)
  have w : (p.chart : Chart G ι).wire ≠ Q.wire := L.ne
  rw [← gen.generate w f (Iio_infinite j)]
  refine T.slots.triOn_induction _ _ _ _ isClosed_closure ?_
  intro κ _ i s t hi _
  exact subset_closure (L.free_sup box (L.free_many
    (fun k => L.free_sup
      (L.tile (hp.add (Finsupp.fresh_single (hi k) (s k).profile))
              (hq.add (Finsupp.fresh_single (hi k) (t k).profile)))
      box) Finset.univ))

variable [SecondCountableTopology G] [T2Space G] {a d b : ℝ} {f : Profile G}

theorem fare_le_bid (gen : T.slots.Generated) (wk : T.Weak) (hq : Q.Fresh j) (hf : f.Jordan)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (h : L.Fare a d (T.slots.slot Q (.single j f)) b) :
    b ≤ (T.gauge j).bid d (T.slots.slot Q (.single j f)) := by
  have : Nonempty ι := ⟨j⟩
  let Y := T.slots.slot Q (.single j f)
  let B : Cut S := Cut.axis Q.pack.keys
  have le : Y ≤ B := T.slots.atPack_le ..
  have price (z : TimeGroup G) (lt : d < p.size * scale z) :
      b ≤ (T.gauge j).bid (p.size * scale z) Y := by
    obtain ⟨P⟩ := Forum.Probe.nonempty wk j p z
    have bal := P.balance_chart gen hq L.ne hf (T.gauge j).flat_unit
      (supported_wire _).unitK (supported_wire _).unitK
    rw [Cut.tensor_unit, Cut.tensor_unit] at bal
    unfold Y
    rw [bal.bid]
    refine h.cover ha hd lt bal.apart le (L.free_tri gen hq _) (fun ε hε => ?_)
    simpa only [zero_add] using bal.covers ε hε
  have id : Tendsto (fun r => r) (𝓝[>] d) (𝓝 d) :=
    tendsto_id.mono_right nhdsWithin_le_nhds
  have lim := ((id.sub_const d).mul_const B.rk).const_add ((T.gauge j).bid d Y)
  rw [sub_self, zero_mul, add_zero] at lim
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with r lt
  change d < r at lt
  let z : TimeGroup G := (.ofAdd (Real.log (r / p.size)), 1)
  have s : scale z = r / p.size := Real.exp_log (div_pos (hd.trans_lt lt) p.size_pos)
  specialize price z
  rw [s, mul_div_cancel₀ _ p.size_pos.ne'] at price
  exact (price lt).trans (sub_le_iff_le_add'.mp
    ((T.gauge j).bid_gain_le hd lt.le ((T.gauge j).flat_axis _) le))

end Ledger
end Duet
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
