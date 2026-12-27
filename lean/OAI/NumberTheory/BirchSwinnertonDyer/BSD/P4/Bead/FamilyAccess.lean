module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.FamilyImpl
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Basic

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead

public theorem family_access (C : Context) (s : Spec) :
    family C s = FamilyImpl.family C s := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead
