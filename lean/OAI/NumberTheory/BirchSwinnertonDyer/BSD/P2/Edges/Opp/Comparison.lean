module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Opp.Arena
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Opp.Reduction.Limit


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Opp

variable {A : H.Arith} [H.Shifts A] [H.Good A] (T : Tape A) [T.Good]

theorem compare (F : Level) (r : Nat.Primes) : (stage T F r).Compares := by
  exact Reduction.compares T F r

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Opp
