module
public import OAI.NumberTheory.BSD.Cat.Cyl.Corr
public import OAI.NumberTheory.BSD.Cat.TensPi
public import OAI.NumberTheory.BSD.Cat.Grid.CutBasic

/-! # Cuts of tensor-extended relations -/

public section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj.Corr
variable {C : Stage} [C.Tensor] {X Y : C.Obj}

theorem cut_tensRight (r : Corr X Y) (Z : C.Obj) :
    (r.tensRight Z).cut = (X.prodTens Y Z).hom.map (r.cut ⊗ₛ ⊤) := by
  rw [← Obj.tensRight_cut]
  rfl

theorem cut_tensLeft (r : Corr X Y) (Z : C.Obj) :
    (r.tensLeft Z).cut = (Z.tensProd X Y).hom.map (⊤ ⊗ₛ r.cut) := by
  rw [← Obj.tensLeft_cut]
  rfl

end OAI.NumberTheory.ShaFiniteness.Stage.Obj.Corr
