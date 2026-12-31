module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Wing

/-!
# High-frequency query rule and one exit inequality

Contract filled by the High development. Neither result needs prior masks.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cen

open ArithmeticIntersections Arith TimeGroup Filter Topology
open scoped Ac

/-- Rescaled capacity for degrees divided by scale z. -/
def cap {R : Arith} [Coherent R] {G : Type}
    (z : TimeGroup G) (A : R.Bundle) (X : A.Cut) (w : ℝ) : ℝ :=
  A.degree.capacity X (scale z * w) / scale z

structure HighLaws {R : Arith} [Ambient R]
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
    {p : PrimePlaces R} (s : Sample p G) : Prop where
  query {T : Room R} (hne : T.Neutral) (W : Wing s T) (x : Slot s) :
    Tendsto (fun z => cap z T.space (W.opp z) x.w) (comap scale atTop)
      (𝓝 (rk (W.cut x) / x.mu))
  leave {T : Room R} (hne : T.Neutral)
      (g : Guest s T) (u : Slot s) (P F : LProfile G)
      (V : T.space.Cut) (C : u.space.Cut) (hc : C ≤ u.kernel P)
      (N : ℕ) (hN : 0 < N) (hu : P.mass < u.w)
      (hlt : u.w - P.mass < N * F.mass) :
    rk (V.tensor C) ≤ N * gap (V.tensor C)
      (bond (g.map (.inl ..)) (rear T u) F)

class HighAPI : Prop where
  laws {R : Arith} [Ambient R]
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
      [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      {p : PrimePlaces R} (s : Sample p G) :
    HighLaws s

export HighAPI (laws)

end OAI.NumberTheory.Langlands.FundamentalCurve.Cen
