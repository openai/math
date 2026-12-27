module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Metal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bench

/-!
# The four interval properties

See also `Ribbon.Valid.mu_pilot` in `OAI/NumberTheory/BirchSwinnertonDyer/BSD/P4/StarPilot.lean`.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

theorem Forge.metal (a : Forge) {C : Context} {X : Ribbon} (v : X.Valid C) :
    a.Metal v := by
  exact SoundImpl.metal a v

theorem Forge.sound (a : Forge) {C : Context} {X : Ribbon} (v : X.Valid C) :
    a.Sound v :=
  (a.metal v).sound

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
