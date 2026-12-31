module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Energization
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Pricing
import OAI.NumberTheory.Langlands.CopiesCost
import OAI.NumberTheory.Langlands.SlotPeriod

/-!
# Price limit for energized stages
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter Function TimeGroup
open scoped NNReal ENNReal Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

variable {ι : Type} [LinearOrder ι] {S : Space} {T : Stage G ι S}
    {h : ℝ → Profile G → ℝ≥0∞} {E : (TimeGroup G → ℝ) → ℝ≥0∞}

namespace Stage.Energized

theorem cut_eq (he : T.Energized h E)
    {i : ι} {Q : Chart G ι} (hq : Q.Fresh i) (f : Profile G) :
    (T.gauge i).cut (T.slots.slot Q (.single i f)) = h Q.width f := by
  rw [Slots.slot_eq, Slots.atPack, (T.gauge i).cut_copies, Pack.card_keys]
  simpa [Pack.size] using! he.cost_eq i Q.pack Q.base hq f

theorem tendsto_price [Nonempty ι] [NoMinOrder ι]
    (he : T.Energized h E) (t : T.Priced)
    {f : Profile G} (hf : f.Jordan) (d : ℝ) :
    Tendsto (fun e => ENNReal.ofReal (T.slots.number f e d - e*f.mass))
      atTop (𝓝 (h d f)) := by
  let i : ι := Classical.ofNonempty
  obtain ⟨Q,rfl,hq⟩ := Chart.exists_width_fresh G i d
  rw [← he.cut_eq hq]
  exact t.tendsto_height hq hf

end Stage.Energized

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
