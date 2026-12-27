module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.RestrictionImpl
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Restriction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Restriction

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead

public theorem restriction_access (C : Context) (s : Spec) (τ) :
    restrictionVP C s τ = RestrictionImpl.restrictionVP C s τ := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead
