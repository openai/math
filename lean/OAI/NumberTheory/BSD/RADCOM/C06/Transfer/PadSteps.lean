module
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Studio
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.StateBasic
import OAI.NumberTheory.BSD.RADCOM.C06.PP.Basic

/-!
# Padding by atoms
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer

open Sheet PP

variable {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}

namespace State.Valid
variable {d : State W P E} {c : ℝ} {A : HMat ℕ}
  (h : d.Valid c)
include h

theorem atWidth (M : Meter W) (hA : Width A) :
    (d.atWidth M A).Valid :=
  valid_both _ (h.dia.on.wallStack hA) M.valid

theorem atStep (M : Meter W) {u : Atom} (hu : u.Valid) (hA : Width A) :
    (d.atWidth M A).Hom (d.atWidth M (u.go A)) (d.atStep M u A) :=
  hom_both _ (h.dia.on.wallStack hA) (h.dia.on.wallStack (hu.go hA))
    M.valid M.valid (h.dia.wallStack_hom hu hA) M.valid.id

end State.Valid

theorem State.atWidth_zero (d : State W P E) (M : Meter W) :
    d.atWidth M 0 = d.play M := by rw [State.atWidth,Dia.wallStack_zero]; rfl

end OAI.NumberTheory.BSD.RADCOM.C06.Transfer
