module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Stage.StageSlots
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotView
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Thin
public import OAI.NumberTheory.Langlands.CopiesCost
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutMobile
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.RentLocal
import OAI.NumberTheory.Langlands.CutLimit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotMDS
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ThinLimits
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CellOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMass

/-!
# Stage outer proxies on thin strips
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} [LinearOrder ι] {S : Space}
theorem Stage.fee_thin (T : Stage G ι S) (p : Pack) (z : TimeGroup G)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in thin z, ∀ j, ∃ X,
      T.slots.atPack p (.single j t.profile) ≤ X ∧
      X.rk ≤ t.mass * (1 + ε) ∧
      (T.gauge j).cut X ≤ ENNReal.ofReal (t.mass * (p.size * TimeGroup.scale z + ε)) ∧
      Supports {p.wire} X ∧ X ≤ (T.slots.obj p.chart).hi := by
  obtain ⟨b⟩ := T.rent.book p
  have lim : Tendsto (fun t : Strip G => p.size * (t.profile.moment / t.mass) + b.err t)
      (thin z) (𝓝 (p.size * TimeGroup.scale z)) := by
    simpa using ((Strip.tendsto_moment_div_mass z).const_mul p.size).add (b.tendsto_err z)
  filter_upwards [(b.tendsto_err z).eventually_le_const hε,
    lim.eventually_le_const (lt_add_of_pos_right _ hε)] with t e k j
  have q := b.quote j t
  refine ⟨_, q.inclusion trivial, ?_, ?_, q.supports, q.le⟩
  · have d := q.dist_le.trans (mul_le_mul_of_nonneg_right e t.mass_pos.le)
    have a : (T.forum.seat p j t).rk ≤ t.mass := by
      rw [PreForum.seat, T.forum.slotMDS.rk_atPack, MP.mass_single, t.mass_profile]
      exact min_le_right ..
    rw [Cut.dist_of_le (q.inclusion trivial)] at d
    linarith
  · refine q.paid.ofReal.ge.trans (ENNReal.ofReal_le_ofReal (q.cash_le.trans ?_))
    have l := mul_le_mul_of_nonneg_right k t.mass_pos.le
    rwa [add_mul, mul_assoc, div_mul_cancel₀ _ t.mass_pos.ne', mul_comm (_ + ε) t.mass] at l

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
