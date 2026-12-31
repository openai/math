module

public import OAI.NumberTheory.Langlands.AG.Pearl.Character
public import OAI.NumberTheory.Langlands.AG.Concrete.Closure

import OAI.NumberTheory.Langlands.AG.Pearl.Atlas
import OAI.NumberTheory.Langlands.AG.Concrete.VouchClosure
import OAI.NumberTheory.Langlands.AG.Pearl.MixedProof
import OAI.NumberTheory.Langlands.AG.Concrete.RegClosure
import OAI.NumberTheory.Langlands.AG.ChowBuild.Ordinary
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.AffineLimitClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.WK.EGAPI.ClosureEG
import OAI.NumberTheory.Langlands.AG.ClosureAPI
import OAI.NumberTheory.Langlands.AG.Concrete.ClosureGeometry
import OAI.NumberTheory.Langlands.AG.Concrete.ClosureExcision

/-!
# Supported branch characters closure
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG.Concrete

variable (k : Type) [Field k] [ChowField k] [IsAlgClosed k]

theorem branchCharacter : Pearl.BranchCharacter k := by
  obtain ⟨c,-,-,-,_,_⟩ := anchorReads k
  obtain ⟨-,r,-,_,_,_⟩ := anchorVouched k
  have := ChowBuild.ordinaryAPI k
  have := Pearl.mixedAPI k
  have := ChowField.prime (k := k)
  have := ChowField.perfect (k := k)
  exact Pearl.character (ringChar k) Pearl.windowExists c r
    (G.rr_pull_etale (ringChar k))

end OAI.NumberTheory.Langlands.AG.Concrete
