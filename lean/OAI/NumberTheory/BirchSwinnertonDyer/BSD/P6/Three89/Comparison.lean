module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Curves
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Pair

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Mod
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Ranks
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Uniform
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Double.Double

/-!
# Comparing the quotient via the explicit doubling
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89

open Common Interpolation

theorem coupled : Coupled F0 F1 :=
  .of_twin ((show E.Twin F0 from iso0).symm.trans iso1) rankF0 rankF1

theorem double_comparison : PairComparison E F1 F0 F1 1 := by
  exact comp_of_degree E F1 F0 F1 1 ⟨_,iso0,rankF0⟩ coupled.peer
       (EC.hasPeer_zero rankF0) coupled.peer
       (fun B => by rw [Nat.cast_one, one_mul]; exact Double.degree B)
       (by rw [rankE,rankF0,rankF1])

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89
