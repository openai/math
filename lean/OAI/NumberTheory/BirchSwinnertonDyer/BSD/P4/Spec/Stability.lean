module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Potential
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Dock
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Invariant
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Jumps

/-!
# Determinant stability
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory BSDSpec Laurent Filter Opposite
open scoped Topology ENNReal

namespace BSD.P4.Spec

open Ports

/-- The chosen dock has stable determinants. -/
theorem stable (C : Context) : (dock C).Stable where
  valid Q h := valid C _ (jumps_strict C Q h)
  invariant Q R h h' := invariant C Q R (jumps_strict C Q h) (jumps_strict C R h')

end BSD.P4.Spec

end OAI.NumberTheory.BirchSwinnertonDyer
