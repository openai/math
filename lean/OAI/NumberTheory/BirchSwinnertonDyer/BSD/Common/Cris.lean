module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.CrisCompatible
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.StandardTori
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CrisImpl.Cris


@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

theorem AV.crisCompatible (A : AV ℚ) (p : Nat.Primes) (h : A.GoodAt (ratPlace p)) :
    A.CrisCompatible p := by
  exact CrisImpl.av A p h

theorem GS.crisCompatible_Gm (p : Nat.Primes) : (Gm ℚ).CrisCompatible p := by
  exact CrisImpl.gm p

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
