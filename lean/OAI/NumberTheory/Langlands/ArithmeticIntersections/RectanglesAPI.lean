module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Good
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.KernelSection
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EC

/-! # Approximating section cuts by clear rectangles: interface -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open scoped Ac

class RectanglesAPI : Prop where
  approx {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
      [Group G] [IsTopologicalGroup G] [CompactSpace G]
      [T2Space G] [SecondCountableTopology G]
      {R : Arith} [Arith.Ambient R] {Λ : Cardinal} (ec : R.EC Λ)
      {P : PrimePlaces R} {s : Sample P G} {m : ℝ} {k : KernelSource R G} (hk : k.Good s m)
      {w : ℝ} (hw : 0 ≤ w) {A : R.Bundle} {X : A.Cut} (hx : s.Core A X)
      {ε : ℝ} (hε : 0 < ε) :
    ∃ (ι : Type) (_ : Fintype ι) (a : ι → A.Cut) (b : ι → (k.T w).Cut),
      (∀ i, A.Clear (a i)) ∧ (∀ i, (k.T w).Clear (b i)) ∧
      rdist (k.sections s w A X) (⨅ i, (a i).boxPlus (b i)) < ε

end OAI.NumberTheory.Langlands.ArithmeticIntersections
