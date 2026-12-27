module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Stamp.Outputs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Stamp.Bench.Trader

/-! # Stamping a single edge -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Stamp

open P2

/-- Construction of the stamping device for any realization. -/
theorem nonempty_anvil {ι : Shape} (R : Realization) [R.World] (F : Height ι) :
    Nonempty (Anvil R F) := by
  exact ⟨Bench.anvil R F⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Stamp
