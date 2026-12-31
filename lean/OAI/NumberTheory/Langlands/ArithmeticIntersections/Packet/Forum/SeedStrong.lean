module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Forum.Crowd
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Seeded
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.TriangleKernel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartBasic

/-!
# Full seed under covering proxy axiom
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

variable {T : Forum G ι S} [SecondCountableTopology G] [T2Space G]

variable {α : Type} {l : Filter α} {z : TimeGroup G} {f : α → Profile G} {m : α → ℝ}

omit [SecondCountableTopology G] [T2Space G] in
theorem crowd_strong (h : T.Strong) (p q : Pack) (b : Band l z f m) :
    Nonempty (T.Crowd p q z l m (fun i => T.slots.tri p.chart q.chart (f i))) := by
  obtain ⟨book⟩ := h.rent.book q
  obtain ⟨t, thin, e⟩ := b.outer
  refine ⟨⟨True, book, t, thin, fun _ => 0, fun _ => 0, tendsto_const_nhds, ?_⟩⟩
  filter_upwards [e] with i k
  refine ⟨k.2, le_rfl, le_rfl, fun n => (n trivial).elim,
    {v | Test (t i).profile v.s v.t}, fun _ hv => hv, T.slots.sparse_zero _ _ _, ?_⟩
  rw [Slots.tri_le]
  exact ⟨(T.slots.has_draw ..).1,
    fun j s u h => T.slots.piece_le_draw _ _ (v := ⟨j, s, u⟩) (h.mono k.1)⟩

variable [Nonempty ι] [NoMinOrder ι] [NoMaxOrder ι]

theorem seeded (h : T.Strong) : T.slots.Seeded where
  mds := T.slotMDS
  mobile := T.mobile
  seed := by
    intro α l _ z f m p q w b
    obtain ⟨c⟩ := crowd_strong h p q b
    have pair : T.slots.Pair p.chart q.chart := ⟨T.slotMDS, T.mobile, w⟩
    rw [Slots.Seed, Chart.width_chart, Chart.width_chart]
    apply c.seed b w h.weak
    intro X Y X₀ Y₀
    simpa only [Chart.width_chart, Slots.kernel, Slots.lost] using
      (fun k => pair.lower_seed b (X := X) (Y := Y) (X₀ := X₀) (Y₀ := Y₀) k)

end Forum
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
