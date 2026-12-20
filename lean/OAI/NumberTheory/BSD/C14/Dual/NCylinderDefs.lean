module

public import OAI.NumberTheory.BSD.C14.DCut
public import OAI.NumberTheory.BSD.Cat.NCyl

/-!
# Cylinder on one factor in an n-ary tensor
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj

open OrderDual

variable {C : Stage} [C.Tensor] {ι : Type*} [Finite ι]

/-- Dual cylinder on a single factor. -/
def dcyl (X : ι → C.Obj) (i : ι) (U : (X i).DCut) : (tensor X).DCut :=
  toDual (cyl X i (ofDual U))

@[simp] theorem ofDual_dcyl (X : ι → C.Obj) (i : ι) (U : (X i).DCut) :
    ofDual (dcyl X i U) = cyl X i (ofDual U) := rfl

end OAI.NumberTheory.ShaFiniteness.Stage.Obj
