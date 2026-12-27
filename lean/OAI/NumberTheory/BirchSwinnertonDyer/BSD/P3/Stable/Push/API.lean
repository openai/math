module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Push.Tide
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.RailTest
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Push.Swell

/-!
# Depth-slot motions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable

open _root_.CategoryTheory CategoryTheory Limits SharedCat Stars

open Common P4 Raw Formal _root_.HomologicalComplex HomologicalComplex
open scoped Formal.Lengths

variable {C : Context} {S : Finset Nat.Primes}
variable (D : Sheet C) (M : FRep (GalS ℚ S))

namespace Push

theorem motion (v : Place ℚ) :
    (tide D M v).Motion (Node.reach S) D.width (budget M v).fee := by
  exact motion_full D M v

end Push
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable
