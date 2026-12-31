module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Height
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation

/-! Jet degree for lower semicontinuous prior (`transfer:jets`). -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open _root_.MeasureTheory
open scoped ENNReal

/-- API for jet degree in the kernel setting. -/
class JetDegreeAPI : Prop where
  capacity_prior {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
      [Group G] [IsTopologicalGroup G] [CompactSpace G]
      [T2Space G] [SecondCountableTopology G]
      {R : Arith} [Arith.Ambient R] {P : PrimePlaces R} {s : Sample P G} {m : ℝ}
      {k : KernelSource R G} (hk : k.Good s m)
      {A : R.Bundle} {X : A.Cut} (hx : s.Code A X)
      {v : ℝ} (hv : 0 ≤ v) {M : Profile G} (hM : LowerSemicontinuous M) (w : ℝ) :
    (A.tensor (k.T v)).degree.capacity (k.prior s v A X M) w =
      k.mult * ∫ t, k.surface M (v+t) w ∂hx.rational.subbundle.slope
  height_prior {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
      [Group G] [IsTopologicalGroup G] [CompactSpace G]
      [T2Space G] [SecondCountableTopology G]
      {R : Arith} [Arith.Ambient R] {P : PrimePlaces R} {s : Sample P G} {m : ℝ}
      {k : KernelSource R G} (hk : k.Good s m)
      {A : R.Bundle} {X : A.Cut} (hx : s.Code A X)
      {v : ℝ} (hv : 0 ≤ v) {M : Profile G} (hM : LowerSemicontinuous M) :
    (A.tensor (k.T v)).height (k.prior s v A X M) =
      ENNReal.ofReal k.mult * ∫⁻ t, k.height (v+t) M ∂hx.rational.subbundle.slope

namespace KernelSource.Good
export JetDegreeAPI (capacity_prior height_prior)
end KernelSource.Good

end OAI.NumberTheory.Langlands.ArithmeticIntersections
