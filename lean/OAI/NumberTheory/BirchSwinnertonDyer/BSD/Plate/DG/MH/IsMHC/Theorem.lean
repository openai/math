module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Complex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.MH.Attach

/-!
# Mixed Hodge theorem for complexes

See [Attach](../Attach.lean) for the proof.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Function

namespace BSD.Plate.DG

namespace MH

variable {A : DG} [Module ℂ A] [A.Linear ℂ] {M : A.MH}

/-- The cohomology carries a mixed Hodge structure. -/
theorem IsMHC.coh (h : M.IsMHC) : M.coh.Good := h.clean.good

/-- Strict differential for the Hodge filtration. -/
theorem IsMHC.adapted_f (h : M.IsMHC) (p) : (M.F p).Adapted := h.clean.f p

theorem IsMHC.adapted_g (h : M.IsMHC) (q) : (M.G q).Adapted :=
  h.clean.g q

end MH
end BSD.Plate.DG

end OAI.NumberTheory.BirchSwinnertonDyer
