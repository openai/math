module
public import OAI.NumberTheory.BSD.C09.Chart.Column
public import OAI.NumberTheory.BSD.C10.Twins.Carrier

/-!
# Columns of a cube

A convenient Sheet realized by taking copies on the coefficient slot.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C10.Carrier
open ShaFiniteness Stage Obj

variable {L M : Stage} [L.Tensor] [M.Tensor] (P : Carrier L M)
variable (I : Idx) (E : L.Obj) (κ : Type) [Finite κ]

@[implicit_reducible] def columns : Sheet (P.cube I E) where
  idx := κ
  obj := P.cube I (L.copies κ E)
  repr := P.piIso I (fun _ => E)

theorem columns_idx : (P.columns I E κ).idx = κ := rfl
theorem columns_obj : (P.columns I E κ).obj = P.cube I (L.copies κ E) := rfl
theorem columns_repr : (P.columns I E κ).repr = P.piIso I (fun _ => E) := rfl

end OAI.NumberTheory.BSD.C10.Carrier
