module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Cord
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Motor

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
open scoped Ac
variable {I : Type} {c : Clock I}
open Arith
variable {C : Ac.{0}} [Tensor C] {R : I → Arith} {S : Arith}
variable {J : Ribbon C} {G : ∀ i, TFun C (R i).B} {p : Passage c.U R S}


variable {F : Frame c S.B}

/-- Horizontal part of a normalized motor: through the evaluation of a shelf. -/
structure Float [QLinear C] (J : Ribbon C) (G : ∀ i, TFun C (R i).B)
    (p : Passage c.U R S) (F : Frame c S.B) where
  bridge (X : PureWire c) : Bridge p (fun i ↦ G i (shelf J X i).obj) (F X)
  mat (X Y) (h : X.energy = Y.energy) (m) :
    (bridge X).mor (bridge Y) (fun i ↦ (G i).map (shelfMap J X Y i (m i))) = F.map X Y m
  mul (X Y) :
    ((bridge X).tensor (bridge Y)).mor (bridge (X.tensor Y))
      (fun i ↦ ((G i).mul _ _).hom ≫ₐ (G i).map (shelfMul J X Y i).hom) = (F.mul X Y).hom

namespace Float
variable [QLinear C] (l : Float J G p F) (a b : Cable c)

def cord : Cord J G p (fun i ↦ (a.box i).obj C) a.energy (F a.wire) where
  stack i := (shelf J a.wire i).obj
  tie i := tieShelf J a i
  model i := G i (shelf J a.wire i).obj
  tether _ := .refl _ _
  bridge := l.bridge a.wire

set_option backward.isDefEq.respectTransparency.types false in
theorem matrix (h : a.energy = b.energy) (m) :
    (l.cord a).send (l.cord b) (a.send b m) = F.map a.wire b.wire m := by
  refine Eq.trans ?_ (l.mat _ _ h m)
  simp [Cord.send, cord, Cable.send, shelf_nor_mat, TFun.Tie.refl, TFun.Tie.nor]


theorem fuse :
    ((l.cord a).pair (l.cord b)).send (l.cord (a.pair b)) (fun _ ↦ aid _) =
      (F.mul a.wire b.wire).hom := by
  refine Eq.trans ?_ (l.mul a.wire b.wire)
  simp [Cord.send, Cord.pair, cord, shelf_nor_fuse, TFun.Tie.refl, TFun.Tie.nor,
    TFun.Tie.pair_hom]
  rfl

end Float

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle

