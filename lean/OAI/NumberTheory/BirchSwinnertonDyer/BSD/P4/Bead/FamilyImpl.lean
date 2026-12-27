module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Swatch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.ScriptImpl.ScriptImpl

/-!
# Constructing the family by the hub observations
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead

/-- Derived from the Station. -/
public noncomputable def swatch (C : Context) (s : Spec) : Swatch C s := by
  exact ScriptImpl.swatch C s

public noncomputable abbrev script (C : Context) (s : Spec) :=
  (swatch C s).toScript

@[expose] public noncomputable def FamilyImpl.family (C : Context) (s : Spec) :
    Family C s :=
  (script C s).publish.choose

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead
