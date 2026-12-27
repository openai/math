module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Cycles.Cycles
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Numeric.ZX.Spread

/-!
# Spread API: realization is insensitive to the support field
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Cycles

theorem Patch.realizes_iff {n : ℕ} (P : Patch n) (r : ℕ) (C : Stencil n (2 * r)) :
    P.realizes false r C ↔ P.realizes true r C := by
  exact ⟨BSD.Numeric.ZX.spread P r C false true, BSD.Numeric.ZX.spread P r C true false⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Cycles
