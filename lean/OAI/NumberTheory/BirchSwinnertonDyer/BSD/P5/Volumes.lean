module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Marked
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Degree


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5

open Common P4

theorem absolute_marked_volumes (B : Basin) {S : Finset Nat.Primes}
    (A : AV ℚ) [A.BlochSetup] (hs : Guarded S) (ha : Entry S A.toGS.primary) :
    AbsoluteMarked B A S ∧ AbsoluteCircle B hs :=
  ⟨absolute_marked_of_stamp B A hs ha (B.pool.stamp_zero _),
    absolute_circle_of_stamp B hs (B.pool.stamp_zero _)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5
