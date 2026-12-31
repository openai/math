module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Effective
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Cost

/-!
# Chamber comparison as local input to the global argument
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cen

open ArithmeticIntersections Arith TimeGroup Filter Topology
open scoped Ac

variable {R : Arith} [Ambient R]
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {p : PrimePlaces R} {s : Sample p G}

/-- Allow precision e; move widths by δ and 2δ respectively. -/
def Comparison (M : Source s) : Prop :=
  ∀ {T : Room R}, T.Neutral → ∀ (C : Chamber s T) {P Q : LProfile G} {e δ : ℝ},
    Pays M Q P e → 0 < δ → ∀ (a b : ℝ),
      (1 - e / δ / δ) * C.eff M a b P ≤ C.eff M (a + δ) (b + (δ + δ)) Q

end OAI.NumberTheory.Langlands.FundamentalCurve.Cen
