module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Seams
public import OAI.NumberTheory.Langlands.Regularize
public import OAI.NumberTheory.Langlands.FreshChart
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Stage.StageSlots

/-!
# Statements: column lower bound and multi-slot triangle pricing
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} [LinearOrder ι] {S : Space}

namespace Stage

/-- Matched pairs for the multi-slot triangle price formula. Intuitively:
* Y on the active side
* D, the corresponding join of triangles, in the tensor product with P

Everything as subobjects **including** denominator. See `MatchPricing`.
Markers are flat but need not be split. -/
inductive Matches (T : Stage G ι S) (j : ι) (p : Pack) (z : TimeGroup G) :
    Cut S → Cut S → Prop
  | flat {X} (f : (T.gauge j).Flat X) (a : Apart p.wire X) :
      Matches T j p z X (Cut.axis p.keys ⊗ᵤ X)
  | tri {Q : Chart G ι} (hq : Q.Fresh j) (w : p.wire ≠ Q.wire)
      {f : Profile G} (hf : f.Jordan)
      {M} (m : (T.gauge j).Flat M) (a : Apart p.wire M) (b : Apart Q.wire M) :
      Matches T j p z
        (T.slots.slot Q (.single j f) ⊗ᵤ M)
        (T.slots.tri p.chart Q (f.right z⁻¹) ⊗ᵤ M)
  | sup {Y₁ Y₂ D₁ D₂} (h : Matches T j p z Y₁ D₁) (k : Matches T j p z Y₂ D₂) :
      Matches T j p z (Y₁ ⊔ Y₂) (D₁ ⊔ D₂)

end Stage

/-- Multi-slot pricing. Generation is required for the triangle terms. -/
class MatchPricing : Prop where
  bid_eq {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    {ι : Type} [LinearOrder ι] [Nonempty ι] [NoMinOrder ι] {S : Space}
    {T : Stage G ι S} (gen : T.slots.Generated)
    {j p z Y D} (h : T.Matches j p z Y D) :
    (T.gauge j).bid (p.size * scale z) Y = scale z * D.rk

/-- Lower bound from covering a column. -/
class ColumnLaw : Prop where
  lower {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    {ι : Type} [LinearOrder ι] [Nonempty ι] [NoMinOrder ι] {S : Space}
    (T : Stage G ι S) {j : ι} {B Z : Cut S} (b : (T.gauge j).Flat B)
    {p : Pack} (a : Apart p.wire B) {f : Profile G} (hf : f.Jordan)
    (h : T.slots.atPack p (.single j f) ⊗ᵤ B ≤ Z) :
    ENNReal.ofReal (f.moment * (p.size * B.rk - Z.rk)) ≤ (T.gauge j).cut Z

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
