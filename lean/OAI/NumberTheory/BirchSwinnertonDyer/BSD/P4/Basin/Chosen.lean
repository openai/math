module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BasinBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Exists

/-!
# The common choice
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin

theorem nonempty : Nonempty Basin :=
  let ⟨C,h⟩ := Context.exists b₀ b₀_pos
  ⟨ofContext C h⟩

/-- An arbitrary fixed Basin. -/
noncomputable opaque chosen : Basin := Classical.choice nonempty

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin
