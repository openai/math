module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoBasic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.GroupTheory.Index
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeakMWImpl

/-!
# Weak Mordell–Weil
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV

/-- Weak Mordell–Weil theorem. -/
theorem weakMW {K : Type} [Field K] [NumberField K] (A : AV K)
    (n : ℕ) (hn : 0 < n) :
    (nsmulAddMonoidHom (α := A.pts K) n).range.FiniteIndex := by
  exact A.weakMWImpl n hn

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV
