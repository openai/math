module

public import OAI.NumberTheory.Langlands.ActionA.ModuleAction

/-!
# Commuting with an action, without coherences

We only ask for one isomorphism natural in both variables. Such isomorphisms
are useful for law arguments: they provide conjugacy for external paired
arrows, hence transfer the compatibility condition.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ActionA

variable {C D A : Ac} [Tensor A]

/-- Iso moving a coefficient through a functor. -/
abbrev Move (S : ActionA C A) (T : ActionA D A) (F : AF C D) :=
  BiAI (T.pre F (AF.id A)) (S.post F)

def ModFun.movement {S : ActionA C A} {T : ActionA D A}
    (F : ModFun S T) : Move S T F := ⟨F.move, F.natural⟩

end OAI.NumberTheory.Langlands.ActionA
