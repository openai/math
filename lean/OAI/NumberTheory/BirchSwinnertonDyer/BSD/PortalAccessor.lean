module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Gate
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.Portal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Portal

/-! # Portal implementation accessor -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Raw.Sheet

lemma portal_eq_gate {C : BSD.P4.Context} (D : Sheet C) (a A c p n) :
    D.portal a A c p n = D.gate a A c p n := by
  rfl

end BSD.P3.Raw.Sheet

lemma BSD.P4.Primary.reserve_eq_bank (A : BSD.P4.Primary) (p n) :
    A.reserve p n = BSD.P3.Raw.Cabin.bank A p n := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer
