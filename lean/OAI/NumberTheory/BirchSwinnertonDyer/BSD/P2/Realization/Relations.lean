module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Label
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Support.Core
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Charter

/-!
## Support of finite relations

Public API definition (kept non-exposed to keep downstream imports light).
See also `OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.SupportFinite` for finite support operators.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization

open P3.Support

/-- Relations on `Wmod m` supported on the given set of axes. -/
public noncomputable def relations (R : Realization) (m : ℕ) [NeZero m]
    (S : Set ℝ) : PPSystem (R.Wmod m) := by
  exact R.program.system m S

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
