module

public import OAI.NumberTheory.BSD.Cat.Grid.CutDefs

/-! # Unary cylinders in finite tensor products -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj

variable {C : Stage} [C.Tensor] {ι : Type*} [Finite ι]

open Classical in
/-- The cylinder on a single tensor factor. -/
def cyl (X : ι → C.Obj) (i : ι) (U : (X i).Cut) : (tensor X).Cut :=
  Cut.tensor (Function.update (fun _ => ⊤) i U)

theorem cyl_def [DecidableEq ι] (X : ι → C.Obj) (i : ι) (U : (X i).Cut) :
    cyl X i U = Cut.tensor (Function.update (fun _ => ⊤) i U) := by
  unfold cyl
  congr!

end OAI.NumberTheory.ShaFiniteness.Stage.Obj
