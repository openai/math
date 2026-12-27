module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Arithmetic
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.B
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.ComparatorAbelianEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.ViaRelative
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical

/-!
# Comparator: strong BSD via geometric isogeny comparison

Parallel endpoint to `OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Strong`.
We keep separate files to emphasize the dependencies of each proof.
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian

open BSD BSD.Common

/-- **Strong BSD**, via geometric isogeny comparison, in the standalone formulation. -/
theorem strong_via_rel : Strong := by
  intro K _ _ X h
  let := Places.canonical K
  let A := h.av
  change Conclusion A.spec
  refine ⟨footing A, fun X D hD => ?_⟩
  rw [(isEuler_iff _ _).mp hD, X.B_eq A, rank_eq A]
  exact hasLeading_ofCovariant _ (P7.strong_via_rel A)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian
