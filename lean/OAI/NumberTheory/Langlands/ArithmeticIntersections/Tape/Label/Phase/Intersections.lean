module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Intersections
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.IntersectionsProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeDepth.Depth
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeRank.Rank

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open Profile TimeGroup Arith Set _root_.MeasureTheory
open scoped Ac

section
variable {R S : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [MeasurableSpace G] [TopologicalSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable [LengthComplete R.G] [T2Space G] [SecondCountableTopology G]
variable {l : t.Label G} {m : PrimeMotion P G}

public theorem Phase.primal_interpolation (h : l.Phase m) :
    l.PrimalInterpolation := by
  have := HaveTapeRank.proved
  exact primalInterpolationProof h

public theorem Phase.transfer_interpolation (h : l.Phase m) :
    l.Interpolation := by
  have := HaveTapeRank.proved
  exact interpolationProof h

end

public theorem Phase.primal_local : PrimalIntersections := by
  have := HaveTapeRank.proved
  have := HaveTapeDepth.proved
  have := EvalRank.proved
  exact primalIntersectionsProof

public theorem Phase.transfer_local : Intersections := by
  have := HaveTapeRank.proved
  have := HaveTapeDepth.proved
  have := EvalRank.proved
  exact intersectionsProof

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label
