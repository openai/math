module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Counterpart.Span
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Thin

/-!
# Realizing scale with band parameters
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Counterpart
open Filter
open scoped Ac Topology

open TimeGroup
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

/-- Realizing the scale, including the o(m) assertions:
one can take m = band mass. -/
def Mill.Scheduled (M : Mill) (z : TimeGroup G) : Prop :=
  ∃ f : Strip G → M.α, Tendsto f (thin z) M.l ∧ ∀ a, M.m (f a) = a.mass

end Counterpart
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
