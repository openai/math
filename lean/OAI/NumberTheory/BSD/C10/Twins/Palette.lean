module

public import OAI.NumberTheory.BSD.C10.Twins.Carrier
public import OAI.NumberTheory.BSD.C09.Chart.Defs

/-! Palette on sites with arbitrary coefficient objects. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C10.Carrier
open ShaFiniteness ShaFiniteness.Stage

variable {L M : Stage} [L.Tensor] [M.Tensor] (P : Carrier L M)

@[implicit_reducible] def palette (I : Idx) : BSD.Palette M where
  Expr := L.Obj
  obj := P.cube I
  pair E T := E ×ₒ T
  pairIso := P.prodIso I

end OAI.NumberTheory.BSD.C10.Carrier
