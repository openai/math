module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.SectorCondition
public import OAI.AlgebraicGeometry.ZilberPink.Period.LimitedSize

/-!
# Sector cost input
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Nonstandard Period

variable [M : World]

def LimitedSafe (A : InternalSystem) : Prop :=
  ∃ c : ★ ℕ, Standard c ∧ ☆(∀ j, Safe c A.X.base (A.X.U j))

structure ReadyArea (A : InternalSystem) : Prop where
  good : ☆(A.X.Good)
  size : LimitedSize A
  safe : LimitedSafe A

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
