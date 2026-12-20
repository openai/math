module

public import OAI.NumberTheory.BSD.C10.Outer.ExtInd
public import OAI.NumberTheory.BSD.C10.Stage.System
public import OAI.NumberTheory.BSD.C10.Twins.Carrier

/-!
# Outer index on a stage system

Abbreviations for discussing existence of realizations.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage

namespace OAI.NumberTheory.BSD.C10

/-- Construct a carrier with the given structure functor. -/
abbrev Carrier.of {L M : Stage} [L.Tensor] [M.Tensor] (F : AddFun L M) [F.Monoidal]
    (piece : M.Obj) : Carrier L M where
  F := F
  piece := piece

namespace XSystem
variable {e : Engine} {Ω : Sample} (X : XSystem e Ω)

/-- Outer index for realizations. -/
abbrev Index := ExtInd X.Sel

abbrev forget : X.Index → Ind := ExtInd.forget X.Sel

abbrev ultra : Ultrafilter X.Index := ExtInd.ultra X.Sel

end XSystem
end OAI.NumberTheory.BSD.C10
