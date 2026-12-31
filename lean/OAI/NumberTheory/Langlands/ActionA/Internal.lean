module

public import OAI.NumberTheory.Langlands.Law.Realizable

/-!
# Realizability of the internal law
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ActionA

variable {C A : Ac.{0}} [Abel C] [Measured C] [Tensor A]
open Law

/-- The internal law on this measured category with action. -/
abbrev law (S : ActionA C A) : TLaw C A := observeBi S.toBiAF

variable [Abel A] [Measured A]

/-- Realizability of the internal law. -/
def IsRealizable (S : ActionA C A) : Prop := Realizable S.law

end OAI.NumberTheory.Langlands.ActionA
