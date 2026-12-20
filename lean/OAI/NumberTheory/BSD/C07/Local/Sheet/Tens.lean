module

public import OAI.NumberTheory.BSD.C07.Local.Sheet.Charge
public import OAI.NumberTheory.BSD.C06.Lex.WidthPush
import OAI.NumberTheory.BSD.C06.Lex.Scalars
import OAI.NumberTheory.BSD.Cat.Mat.KLin
import OAI.NumberTheory.BSD.Cat.Exact

/-!
# Tensor with a spectator
-/

-- Local workaround to avoid costly instance searches over Kalg.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Local

open RankCircuits.EC (Geo)

namespace Sheet
open ShaFiniteness Stage Obj

variable {E : Geo} {C : Stage} {g : Grid E} {X Y : Sheet C}

@[implicit_reducible] def push (X : Sheet C) (p : AddFun C C) : Sheet C where
  obj a := p.obj (X.obj a)
  op i a b s := p.map (X.op i a b s)

def IsoOn.push (e : IsoOn g X Y) (p : AddFun C C) :
    IsoOn g (X.push p) (Y.push p) where
  iso ha := p.mapIso (e.iso ha)
  sq m := by
    constructor
    change p.map _ ∘ₒ p.map _ = p.map _ ∘ₒ p.map _
    rw [← p.map_comp, ← p.map_comp, (e.sq m).w]

variable {F : LexMod (widthChart E g.J) C}

theorem Model.push {k : C.Scalars Kalg} (h : Model g X k F)
    {p : AddFun C C} [p.Exact] (lin : p.Linear k k) :
    Model g (X.push p) k (F.push p) where
  linear := h.linear.push lin
  good := h.good.push _
  iso := ⟨h.iso.some.push p⟩

variable [C.Tensor] [C.TensorFlat]

@[implicit_reducible] def tens (X : Sheet C) (A : C.Obj) : Sheet C :=
  X.push A.tensLeft

theorem Model.tens {k : C.KLin Kalg} (h : Model g X k.toScalars F)
    (A : C.Obj) :
    Model g (X.tens A) k.toScalars (F.push A.tensLeft) :=
  h.push (k.tensLeft_linear _)

variable [ChorusAPI] [MarkAPI]

theorem Valid.tens {k : C.KLin Kalg} (h : X.Valid g k.toScalars) (A : C.Obj) :
    (X.tens A).Valid g k.toScalars :=
  (h.model.tens A).valid

variable [C.TensorVol] [Probes.ShortAPI] [Probes.API] {d : Gauge E C}

theorem Valid.charge_tens (h : X.Valid g d.r) (A : C.Obj) :
    (X.tens A).charge d g = A.vol • X.charge d g :=
  (h.model.tens A).charge.trans (d.good.api.H_tensLeft h.model.regular A 0)

theorem HC.tens {L : QPair} (h : X.HC d g L) (A : C.Obj) :
    (X.tens A).HC d g (A.vol • L) :=
  ⟨h.valid.tens A, by rw [h.valid.charge_tens]; exact h.matchOn.smul _⟩

end Sheet
end OAI.NumberTheory.BSD.C07.Local
