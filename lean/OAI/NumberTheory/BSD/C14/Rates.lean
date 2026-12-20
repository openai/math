module

public import OAI.NumberTheory.BSD.C14.Dual.PlaceDefs

/-!
# Rates in the recurrence and comparison theorems

Numerical requirements on a single cut. The target packet is an explicit argument.
No side conditions on the parameters are built into the predicates; durations here
will be positive at all applications. All cuts in dual convention.
-/

@[expose] public section

set_option autoImplicit false

open OAI.NumberTheory.HeckeWeil.AR
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD.C14

variable {A : AC} [A.Tensor]

/-- A witness of return to packet J. -/
structure Returning (v : A.Place) (R W : ℝ) (L : A.Bundle) (J Y : L.DCut) : Prop where
  good : L.DGood Y
  ne : Y ≠ ⊥
  fee : L.fee Y ≤ 1e-300 * (R * W) * len Y
  gap : gap (v.dspec (R * W) L Y) (v.dspec (R * W) L J) ≤ 1e-300 * (R * W * len Y)

/-- A cut admissible for comparison (relative to packet J). -/
structure Comparing (v : A.Place) (R b : ℝ) (L : A.Bundle) (J T : L.DCut) : Prop where
  good : L.DGood T
  size : 1e-41 * L.rank ≤ len T
  fee : L.fee T ≤ 1e-40 * (R * b) * len T
  gap : gap (v.dspec (1e-13 * R * b) L T) (v.dspec (1e-13 * R * b) L J) ≤
    1e-27 * (1e-13 * R * b * len T)

end OAI.NumberTheory.BSD.C14
