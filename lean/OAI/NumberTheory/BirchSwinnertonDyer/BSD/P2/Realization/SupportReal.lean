module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rings
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Charter

/-!
## Support of real operators

Public API definition (kept non-exposed to keep downstream imports light).
See also `OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Arch` for support rings and the basic lemmas.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization

open _root_.CategoryTheory CategoryTheory

/-- Real operators supported on the given set of axes. -/
public noncomputable def realSupport (R : Realization)
    (S : Set ℝ) : Subalgebra ℝ (End R.W.arch) := by
  exact R.program.real S

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
