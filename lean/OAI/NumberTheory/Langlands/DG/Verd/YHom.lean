module

public import OAI.NumberTheory.Langlands.DG.DGCat.YonedaRep

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Verd

open _root_.CategoryTheory Limits DGCat Vec _root_.OAI.NumberTheory.Langlands.DG.Left Arity

variable {C : DGCat.{0}} {X Y : C.Obj}

theorem lift_eval (f : X ⟶ Y) :
    H 0 (atV (C.y.h.map (C.opHom f)) Y) (C.yId Y) = C.asExt f := by
  have h := C.y_eval_extMap (i := Y) (j := X) (C.op.asExt (C.opHom f))
  rw [Strict.extMap_as,Ext.atE_as,appH_as] at h
  exact h

end Verd
end OAI.NumberTheory.Langlands.DG
