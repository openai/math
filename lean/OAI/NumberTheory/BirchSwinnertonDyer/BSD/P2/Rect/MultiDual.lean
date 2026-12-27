module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Multi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Reflect

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect

open Arc
variable {C : Type*} [Category* C]
variable {I : Type*}

attribute [local instance 2000] Preorder.smallCategory


section
variable {P : Type*} [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]

/-- Reflect all coordinates. -/
def revAll (k : P) (x : I → Arc P) : I → Arc P := fun i => Arc.rev k (x i)

theorem revAll_anti (k : P) : Antitone (revAll (I := I) k) := fun _ _ h i => rev_le k (h i)

@[simp] theorem revAll_rev (k : P) (x : I → Arc P) : revAll k (revAll k x) = x :=
  funext fun _ => rev_rev _ _

def dualNet (k : P) (F : Net (I → Arc P) C) : Net (I → Arc P) Cᵒᵖ where
  obj x := Opposite.op (F.obj (revAll k x))
  map f := (F.go (revAll_anti k f.le)).op
  map_id x := by simp
  map_comp _ _ := by rw [← op_comp, F.go_go]

def dualNat (k : P) {F G : Net (I → Arc P) C} (α : F ⟶ G) :
    dualNet k G ⟶ dualNet k F where
  app x := (α.app (revAll k x)).op
  naturality x y f := by
    simpa only [op_comp] using! congrArg Quiver.Hom.op (α.go_naturality (revAll_anti k f.le)).symm

theorem dual_line (k : P) (F : Net (I → Arc P) C) (i : I) (s : I → Arc P) :
    line (dualNet k F) i s = dual k (line F i (revAll k s)) := by
  have e (a) : revAll k (put i s a) = put i (revAll k s) (Arc.rev k a) := by
    funext j; by_cases he : j = i <;> simp [he, revAll]
  apply Same.functor_eq
  intro x y h
  exact (Same.go F (e y) (e x) (revAll_anti k (put_mono i s h))
    (put_mono i (revAll k s) (rev_le k h))).op

end

variable {P W : Type*}
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup W] [Lattice W] [IsOrderedAddMonoid W] [Mass P W]
  [Preadditive C] {o : I → W} {F : Net (I → Arc P) C}

theorem ArcLaw.dual {k : P} (h : ArcLaw o F) (hk : mass k = 0) :
    ArcLaw (-o) (dualNet k F) := by
  intro i s
  rw [dual_line]
  exact (h i _).dual hk

end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
