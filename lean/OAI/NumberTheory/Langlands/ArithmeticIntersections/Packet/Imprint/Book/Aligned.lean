module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Imprint.InterpolationAPI

/-!
# Fresh slot as unit corner
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Imprint

open Langlands

open Set
open scoped Langlands.Ac

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

/-- The axis corner is isomorphic by a flat (constant) isomorphism to a
rank-one fresh slot on this wire. Criterion: a predicate projecting
onto each with both kernels null (additivity of length along projections).
Here we ask for this for *every* rank-one fresh-slot choice,
in each active gauge. -/
def Book.Aligned (B : Book G) : Prop :=
  ∀ (j : ℝ) (p : PacketName) (f : MP G ℝ)
    (_ : ∀ i ∈ f.support, i < j) (_ : f.mass = 1),
    B.carrier.len (B.slot p f) = 1 ∧
    ∃ r : B.carrier.pred (bip Mat.one p.shape),
      Supports {p.wire} r ∧ B.gauge j r = 0 ∧ B.carrier.len r = 1 ∧
        B.carrier.map bip.fst r = ⊤ ∧ B.carrier.map bip.snd r = B.slot p f

end Imprint
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
