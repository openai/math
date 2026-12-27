module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Beach.TwoAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Push.API

/-!
# All hypotheses for transfer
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

theorem fair : (coast D M).Fair (Node.reach S) D.width (fun v => (budget M v.val).fee)
    ActualProbe ProProbe FinLen where
  pos := Node.reach_pos S
  motion v := Push.motion D M v.val
  tested := tested D M .b
  tested' := tested D M .f
  clear := clear D M
  calm := calm D M

end Beach
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable
