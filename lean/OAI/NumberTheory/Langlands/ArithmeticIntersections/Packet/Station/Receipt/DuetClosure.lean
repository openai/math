module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Plus
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.DuetAssembly
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.WeakDLOVia
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.PricingClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.PowerClosure

/-!
# Corner-completion certificates for stabilized Receipts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
  [SecondCountableTopology G] [T2Space G]
variable {ι : Type} [LinearOrder ι] [Nonempty ι] [NoMinOrder ι] [NoMaxOrder ι] {K : WordKit}

theorem Station.Receipt.plus {A : Station G ι K} {T : K.Stabilization}
    {N : Profile G → ℝ → ℝ → ℝ} {h : ℝ → Profile G → ℝ≥0∞}
    {E : (TimeGroup G → ℝ) → ℝ≥0∞} (r : A.Receipt T N h E)
    (m : A.MDS) (hi : A.Indisc T) : A.Plus N h := by
  have := power
  have := weakDLOVia
  have := stabilization
  exact r.plusVia m hi

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
