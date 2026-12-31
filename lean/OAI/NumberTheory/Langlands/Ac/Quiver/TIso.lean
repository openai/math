module

public import OAI.NumberTheory.Langlands.Ac.Quiver.Tensor
public import OAI.NumberTheory.Langlands.TFun.TIso

@[expose] public section

namespace OAI.NumberTheory.Langlands.Ac.Quiver

variable (Q : Ac.Quiver) {C D : Ac}

/-- Identification of mapped constant diagrams. -/
def constAI (F : AF C D) : AI ((Q.const C).seq (Q.map F)) (F.seq (Q.const D)) where
  app X := Q.iso (fun _ => IsoA.refl (F X)) (fun _ => by simp)
  natural _ := Q.ext fun i => by simp

@[simp] theorem eval_constAI_hom (F : AF C D) (X i) :
    (Q.eval i).map ((Q.constAI F).app X).hom = aid (F X) := rfl
@[simp] theorem eval_constAI_inv (F : AF C D) (X i) :
    (Q.eval i).map ((Q.constAI F).app X).inv = aid (F X) := rfl

def constTIso [Tensor C] [Tensor D] (F : TFun C D) :
    TI ((Q.constT C).seq (Q.mapT F)) (F.seq (Q.constT D)) where
  toAI := Q.constAI F.toAF
  mul _ _ := Q.ext fun i => by simp [constT, mapT]
  unit := Q.ext fun i => by simp [constT, mapT]

@[simp] theorem constTIso_toAI [Tensor C] [Tensor D] (F : TFun C D) :
    (Q.constTIso F).toAI = Q.constAI F.toAF := rfl

end OAI.NumberTheory.Langlands.Ac.Quiver
