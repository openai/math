module

public import OAI.NumberTheory.BSD.C10.Twins.Carrier
public import OAI.NumberTheory.BSD.Cat.Ultra.Defs

/-!
# Carrier cube with external coefficient
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage

namespace OAI.NumberTheory.BSD.C10

/-- `P.cube` with an external coefficient. -/
abbrev Carrier.base {ι : Type*} {C : ι → Stage} {L M : Stage}
    [L.Tensor] [M.Tensor] {T : Transport C L} (P : Carrier L M) (I : Idx) (E : T.External) :=
  P.cube I E.lim

end OAI.NumberTheory.BSD.C10
