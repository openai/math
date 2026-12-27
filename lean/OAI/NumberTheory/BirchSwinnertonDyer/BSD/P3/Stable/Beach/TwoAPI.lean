module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Beach.BeachAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Two.Finish

/-!
# Cutoff costs stay finite, and limits give both variants
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable

open _root_.CategoryTheory CategoryTheory Limits SharedCat Stars

open Common P4 Raw Formal _root_.HomologicalComplex HomologicalComplex
open scoped Formal.Lengths

variable {C : Context} {S : Finset Nat.Primes}
variable (D : Sheet C) (M : FRep (GalS ℚ S))

open Push

namespace Beach

theorem calm : (coast D M).Calm ActualProbe ProProbe FinLen := by
  exact Two.calm D M

end Beach
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable
