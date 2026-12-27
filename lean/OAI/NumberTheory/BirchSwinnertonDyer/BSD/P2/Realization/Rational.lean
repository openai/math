module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.SupportReal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Rings
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Charter

/-!
## Support of tame rational operators

Public API definition; see also `OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Arch`.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization

/-- Supported tame rational operators. -/
public noncomputable def Λsupport (R : Realization)
    (S : Set ℝ) : Subalgebra ℚ R.W.Λ := by
  exact R.program.rational S

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
