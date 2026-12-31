module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Coincidence
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeRank.Rank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeRow.Row

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open Profile TimeGroup Arith Set _root_.MeasureTheory
open scoped Ac

variable {R S : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [MeasurableSpace G] [TopologicalSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable [LengthComplete R.G] [T2Space G] [SecondCountableTopology G]
variable {l : t.Label G} {m : PrimeMotion P G}

public theorem Phase.coincidence (h : l.Phase m)
    {p} (hp : p ∈ m.retained) (B C : Box L) (j : ℕ+)
    (shift : C.band = B.band.shift ((j.val : ℝ) * logPrime p)) :
    Coincidence t p B C := by
  have := HaveTapeRank.proved
  have := HaveTapeRow.proved
  exact coincidenceProof h hp B C j shift

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label
