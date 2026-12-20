module

public import OAI.NumberTheory.BSD.Cat.Grid.CutDefs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage

variable {C D : Stage} [C.Tensor] [D.Tensor]

namespace Obj.Cut

variable {X Y Z : C.Obj}

def edge12 (W : (X ⊗ₒ Y).Cut) (Z : C.Obj) :
    ((X ⊗ₒ Y) ⊗ₒ Z).Cut :=
  W ⊗ₛ ⊤

def edge23 (W : (Y ⊗ₒ Z).Cut) (X : C.Obj) :
    ((X ⊗ₒ Y) ⊗ₒ Z).Cut :=
  (X.assoc Y Z).symm.hom.map (⊤ ⊗ₛ W)

def edge13 (W : (X ⊗ₒ Z).Cut) (Y : C.Obj) :
    ((X ⊗ₒ Y) ⊗ₒ Z).Cut :=
  ((Y.braid X).tens (.refl Z)).hom.map (W.edge23 Y)

variable [C.Full]

def scatter (W : (X ⊗ₒ Y).Cut) : ℝ :=
  dist (W.edge12 Y) (W.edge13 Y)

def HasDescent (W : (X ⊗ₒ Y).Cut) : Prop :=
  ∃ U : X.Cut, Y.vol * dist (U ⊗ₛ ⊤) W ≤ W.scatter

end Obj.Cut

/-- Quantitative descent property of a monoidal map. -/
def AddFun.Descends [D.Full] (F : AddFun C D) [F.Monoidal] : Prop :=
  ∀ (X Y : C.Obj) (W : (X ⊗ₒ Y).Cut),
    (((F.root X).tens (F.root Y)).cut W).HasDescent

end OAI.NumberTheory.ShaFiniteness.Stage
