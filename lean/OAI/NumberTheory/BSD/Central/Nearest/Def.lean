module
public import OAI.NumberTheory.BSD.Cat.Grid.CutDefs

/-!
# Distance from a cut to source cuts along a functor
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun

variable {C D : Stage} [D.Strict]

/-- Distance to cuts from the source stage. -/
def Link.defect {F : AddFun C D} {X : C.Obj} {x : D.Obj}
    (l : F.Link X x) (u : x.Cut) : ℝ :=
  ⨅ U, dist (l.cut U) u

/-- The functor has perfect defect scaling on cylinder cuts. -/
def Cylindrical (F : AddFun C D) [C.Tensor] [D.Tensor] [F.Monoidal] : Prop :=
  ∀ {X Y : C.Obj} {x y : D.Obj} (l : F.Link X x) (m : F.Link Y y) (u : x.Cut),
    (l.tens m).defect (u ⊗ₛ ⊤) = l.defect u * y.vol

end OAI.NumberTheory.ShaFiniteness.Stage.AddFun
