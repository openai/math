module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Curves
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SelmerSha

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Descent.Setup

/-! # Ranks by two-descent -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89
open Common

@[expose] def Cleared (X : EC ℚ) (n : ℕ) : Prop :=
  X.rank = n ∧ ∀ x : X.Sha, 2 • x = 0 → x = 0

theorem cleared : Cleared E 2 ∧ Cleared F0 0 ∧ Cleared F1 1 := by
  exact Descent.done_all

theorem rankE : E.rank = 2 := cleared.1.1

theorem rankF0 : F0.rank = 0 := cleared.2.1.1

theorem rankF1 : F1.rank = 1 := cleared.2.2.1

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89
