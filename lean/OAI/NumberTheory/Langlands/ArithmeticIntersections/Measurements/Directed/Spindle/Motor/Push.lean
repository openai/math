module
public import OAI.NumberTheory.Langlands.TFun.Tie.TFunTie
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Motor

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Motor
open scoped Ac

variable {I : Type} {c : Clock I} {C D E : Ac.{0}} [Tensor C] [Tensor D] [Tensor E]
  {k : Kit C} {F : Frame c D}
  (M : Motor k F) (G : TFun D E)

def harness (X : Arbor c k) :
    G.Tie (M.obj X) (mark (F.push G) (fun v ↦ G (M.vert v)) X) :=
  Node.ind (motive := fun X ↦ G.Tie (M.obj X)
      (mark (F.push G) (fun v ↦ G (M.vert v)) X))
    (.unit G)
    (fun _ ↦ .refl _ _)
    (fun _ ↦ .refl _ _)
    (fun _ _ x y ↦ x.pair y) X

@[expose] def push : Motor k (F.push G) where
  vert v := G (M.vert v)
  send X Y f := (M.harness G X).nor (M.harness G Y) (M.send X Y f)

variable [QLinear C] {M}

theorem Law.push (l : M.Law) : (M.push G).Law where
  cong hf h := by simp only [Motor.push]; erw [l.cong hf h]
  add hf hg := by simp only [Motor.push]; erw [l.add hf hg, TFun.Tie.nor_add]; rfl
  id X := by simp only [Motor.push]; erw [l.id, TFun.Tie.nor_aid]
  seq hf hg := by simp only [Motor.push]; erw [l.seq hf hg]; exact TFun.Tie.nor_seq ..
  tensor {X Y Z P f g} hf hg := by
    simp only [Motor.push]
    erw [l.tensor hf hg]
    exact (M.harness G X).nor_pair ..
  assoc X Y Z := by
    simp only [Motor.push]
    erw [l.assoc]
    exact (M.harness G X).nor_assoc (M.harness G Y) (M.harness G Z)
  braid X Y := by
    simp only [Motor.push]
    erw [l.braid]
    exact (M.harness G X).nor_braid (M.harness G Y)
  lunit X := by
    simp only [Motor.push]
    erw [l.lunit]
    exact (M.harness G X).nor_lunit
  runit X := by
    simp only [Motor.push]
    erw [l.runit]
    exact (M.harness G X).nor_runit
  matrix a b e f := by
    simp only [Motor.push]
    erw [l.matrix a b e, TFun.Tie.nor]
    change aid _ ≫ₐ G.map _ ≫ₐ aid _ = _
    rw [Mor.aid_seq, Mor.seq_aid]
    rfl
  fuse a b := by
    simp only [Motor.push]
    erw [l.fuse]
    apply TFun.Tie.nor_eq
    let X := F a.wire
    let Y := F b.wire
    let f := (F.mul a.wire b.wire).hom
    change ((aid _ ⊗ₐ aid _ ≫ₐ (G.mul X Y).hom) ≫ₐ G.map f) =
      ((G.mul X Y).hom ≫ₐ G.map f) ≫ₐ aid _
    rw [tMap_aid, Mor.aid_seq, Mor.seq_aid]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Motor

