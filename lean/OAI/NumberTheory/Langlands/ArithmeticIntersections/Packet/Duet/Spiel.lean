module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Duet.Invoice
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Placement
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Chart
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.WordKit.StabilizeBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CopiesTensor

/-!
# A ledger paid on the two-packet word
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} [LinearOrder ι] {K : WordKit}
namespace Duet
variable {A : Station G ι K} {j : ι} {T : K.Stabilization}

abbrev port (p : Pack) := stationWord p.level

structure Pair (p q : Pack) : Prop where
  ne : p.wire ≠ q.wire
  vert : 2 ≤ p.level
  hor : 2 ≤ q.level

namespace Pair

open scoped Pointwise
open scoped Classical

variable {p q : Pack} (P : Pair p q)

theorem dis (P : Pair p q) : Disjoint q.wire.place.range p.wire.place.range := by
  rw [Wire.range_place, Wire.range_place]
  exact disjoint_singleton.mpr P.ne.symm

abbrev loc : ((port q).pair (port p)).Placement :=
  q.wire.place.pair p.wire.place P.dis

abbrev keys (_ : Pair p q) := p.keys + q.keys

theorem card : (P.keys.card : ℝ) = p.size * q.size := by
  rw [keys, Pack.card_add_keys P.ne, Nat.cast_mul]
  rfl

abbrev pay (A : Station G ι K) (T : K.Stabilization) (j : ι) :=
  Invoice T (A.gauge j) P.loc P.keys

variable (A T) (m : A.MDS)

theorem blow_vert (f : MP G ι) :
    (A.forum T m).slots.atPack p f ⊗ᵤ Cut.axis q.keys =
      blow T P.loc P.keys (K.cyl ((port q).inr _) (A.slot p.level f)) := by
  rw [Slots.atPack, PreForum.core_slots, A.slot_forum_high T m p P.vert,
    Cut.axis_copies, Cut.tensor_copies, inf_top_eq, blow, T.put_cyl]
  rfl

theorem blow_hor (f : MP G ι) :
    Cut.axis p.keys ⊗ᵤ (A.forum T m).slots.atPack q f =
      blow T P.loc P.keys (K.cyl ((port q).inl _) (A.slot q.level f)) := by
  rw [Slots.atPack, PreForum.core_slots, A.slot_forum_high T m q P.hor,
    Cut.axis_copies, Cut.tensor_copies, top_inf_eq, blow, T.put_cyl]
  rfl

theorem thin_fee (j : ι) {c : Cell G} (good : (A.forum T m).good p 1 c)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ s in c.tiny, ∃ X,
      P.pay A T j X (p.size * q.size * s.profile.moment + ε * s.mass) ∧
      dist ((A.forum T m).seat p j s ⊗ᵤ Cut.axis q.keys) X ≤ ε * s.mass := by
  have g := good.2
  rw [Station.lens_high p P.vert, Cell.left_one] at g
  let δ := ε * c.area / (p.size * q.size)
  have n := mul_pos p.size_pos q.size_pos
  have d : 0 < δ := div_pos (mul_pos he c.area_pos) n
  filter_upwards [c.tendsto_age_tiny.eventually (A.weak p.level c g δ d),
    c.eventually_tiny_cell] with s h cs
  subst c
  obtain ⟨x, near, cost⟩ := h j
  have eq : p.size * q.size * (s.age * δ) = ε * s.mass := by
    rw [mul_left_comm, show p.size * q.size * δ = _ from mul_div_cancel₀ _ n.ne',
      s.mass_eq]
    ring
  have u : Pays (A.gauge j (port p) x) (s.profile.moment + s.age * δ) :=
    ⟨add_nonneg s.profile.moment_nonneg (mul_nonneg s.pos.le d.le), cost⟩
  refine ⟨_, ⟨_, _, rfl, u.sub ((A.gauge j).cyl_le ((port q).inr _) x), ?_⟩, ?_⟩
  · rw [P.card, mul_add, eq]
  · rw [PreForum.seat, P.blow_vert, blow, blow, Cut.dist_copies, T.dist_put, K.dist_cyl,
      P.card, ← eq]
    have w : 1 ≤ stationSize p.level :=
      Nat.one_le_cast.mpr ((by decide : 1 ≤ 2).trans (le_max_left ..))
    exact mul_le_mul_of_nonneg_left ((le_mul_of_one_le_left dist_nonneg w).trans near) n.le

@[implicit_reducible]
def ledger (j : ι) : Ledger (A.forum T m) j p q where
  pay := P.pay A T j
  ne := P.ne
  mono := Invoice.mono
  paid := Invoice.paid
  receipt := Invoice.receipt
  rebate x y s := Invoice.rebate m x y s
  bot := Invoice.bot
  left {f} h := ⟨_, _, P.blow_vert A T m f,
    (Pays.zero (m.flat _ _ _ h)).sub ((A.gauge j).cyl_le _ _), by rw [mul_zero]⟩
  right {f} h := ⟨_, _, P.blow_hor A T m f,
    (Pays.zero (m.flat _ _ _ h)).sub ((A.gauge j).cyl_le _ _), by rw [mul_zero]⟩
  thin := P.thin_fee A T m j

end Pair
end Duet
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
