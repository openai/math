module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.HighAPI
public import OAI.NumberTheory.Langlands.LProfile.Shave

/-!
# Tiny projection identity for query

Spot profile F of tiny positive mass near identity. Its quotient on the slot has
nearly constant slope equal to width. Here is the downstream preimage formula,
uniform also after translating.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cen

open ArithmeticIntersections Arith TimeGroup Filter Topology
open scoped Ac


class SpotAPI : Prop where
  spot {R : Arith} [Ambient R]
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
      [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      {p : PrimePlaces R} {s : Sample p G}
      (x : Slot s) (hx : 0 < x.w)
      {U : Set (TimeGroup G)} (hU : U ∈ 𝓝 1) {c : ℝ} (hc : 0 < c) {ε : ℝ} (he : 0 < ε) :
    ∃ F : LProfile G, F.Tiny U c ∧ 0 < F.mass ∧
      ∀ (z : TimeGroup G) (A : R.Bundle) (_ : A.Neutral) (Y : A.Cut),
        |cap z (A.tensor x.space) (Y.boxPlus (x.kernel (F.right z))) F.mass /
            (x.mu * F.mass) -
          cap z A Y x.w| ≤ ε * A.rank

export SpotAPI (spot)

end OAI.NumberTheory.Langlands.FundamentalCurve.Cen
