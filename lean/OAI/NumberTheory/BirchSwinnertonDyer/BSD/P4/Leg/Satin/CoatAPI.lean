module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.InsertAvail
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WAtom.Macro
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg.Satin.Shuttle
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg.Satin.CoatImpl

/-! # The satin coating operations (Tate pairs) at leg fee -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg.Satin
variable {I : Type}

lemma uncoat_avail (s : Satin I) (w : Wrd I) : (uncoat w s).op.Avail := by
  exact uncoat_impl s w

lemma encoat_avail (s : Satin I) (w : Wrd I) : (encoat w s).op.Avail := by
  exact encoat_impl s w

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg.Satin
