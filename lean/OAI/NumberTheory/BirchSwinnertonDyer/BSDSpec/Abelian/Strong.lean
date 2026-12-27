module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Arithmetic
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.B
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.ComparatorAbelianEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Strong
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical

/-!
# Comparator: strong BSD
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian

open BSD BSD.Common

/-- **Strong BSD** in the standalone formulation. -/
theorem strong : Strong := by
  intro K _ _ X h
  let := Places.canonical K
  let A := h.av
  change Conclusion A.spec
  refine ⟨footing A, fun X D hD => ?_⟩
  rw [(isEuler_iff _ _).mp hD, X.B_eq A, rank_eq A]
  exact hasLeading_ofCovariant _ (P7.strong_bsd A)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian
