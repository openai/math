module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Counterpart.Mill.Schedule
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Counterpart.Treaty
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Counterpart.Weave
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.StabilizeConstruction.StabilizeClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Forum.PollPick

/-!
# Chart comparison (P1 stabilization:compare)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Counterpart
open _root_.Filter
open scoped Ac Topology

open Set TimeGroup Station
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} [LinearOrder ι] {K : WordKit}

variable [T2Space G] [SecondCountableTopology G] [NoMinOrder ι] [NoMaxOrder ι]

/-- For two quotient charts there is a single asymptotic span giving a
correspondence after passive amplification of both sides. The correspondence
covers all linear calculations in slots with external parameters; for charts
by fresh cuts (in gauge j) the span is flat and a correspondence also covers
linear calculations on specializations in any measured window. -/
theorem treaty (A : Station G ι K) (h : A.MDS)
    (p q : Slice G ι) (z : TimeGroup G) (j : ι)
    (pos : 0 < p.width) (match_width : p.width = scale z * q.width) :
    ∃ w : Pact A p q z, w.Treaty j ∧ w.M.Scheduled z := by
  have : Nonempty ι := ⟨j⟩
  obtain ⟨T⟩ := Stabilize.build K
  have can := Forum.canPoll (A.forum T h) (A.weak_forum T h)
  obtain ⟨t⟩ := thread can (p.chart ∅) (q.chart univ) z j (wire_ne p q)
    (by simpa only [Slice.width_chart]) (by simpa only [Slice.width_chart])
  exact t.treaty

end Counterpart
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
