module

public import OAI.NumberTheory.BSD.Cat.Gen.Tensor
public import OAI.NumberTheory.BSD.Cat.Grid.RectStage
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic

/-!
# Rectangles in an evaluation of a tensor seed
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.AddSeed.Model
open BSD Stage

variable {S : AddSeed} [S.Tensor] {G : Stage} [G.Tensor] [G.TensorFlat] [G.TensorVol]
         (m : S.Model G) [m.Monoidal] (x y : S.Obj)

/-- The rectangle law on a pair of expressions. -/
def rect : Rect (m.obj x).Cut (m.obj y).Cut (m.obj (x ⊗ₚ y)).Cut :=
  Obj.rectOfIso (m.tensIso x y)

theorem rect_box (U V) :
    (m.rect x y).box U V = (m.tensIso x y).symm.hom.map (U ⊗ₛ V) := rfl

theorem rect_left (U) :
    (m.rect x y).left U = m.rightCut y U := by
  rw [← Rect.box_top_right, m.rect_box, rightCut, Obj.tensRight_cut]

theorem rect_right (V) :
    (m.rect x y).right V = m.leftCut x V := by
  rw [← Rect.box_top_left, m.rect_box, leftCut, Obj.tensLeft_cut]

end OAI.NumberTheory.ShaFiniteness.AddSeed.Model
