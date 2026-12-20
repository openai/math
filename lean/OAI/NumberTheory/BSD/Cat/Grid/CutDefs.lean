module

public import OAI.NumberTheory.BSD.Cat.Tensor

/-!
# Boxes and crosses of cuts

Core definitions for binary and n-ary tensor images and kernels. Given
cuts U, V of X, Y, we call

* `U ⊗ₛ V` their box, the image of U ⊗ V → X ⊗ Y;
* `U.cross V` their cross, the join of U ⊗ Y and X ⊗ V inside X ⊗ Y;
  equivalently the kernel of X ⊗ Y → (X/U) ⊗ (Y/V).

N-ary versions via image resp. kernel. A cylinder is a box with just one
potentially proper factor (`U ⊗ₛ ⊤` etc.).

We do not assume exactness here, only right exactness (in `Stage.Tensor`).
So for example a box need not identify literally with the product and a
box need not generally be the intersection of cylinders.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj.Cut

variable {C : Stage} [C.Tensor] {X Y : C.Obj}

/-- Box, the image of the tensor of the inclusions. -/
def tens (U : X.Cut) (V : Y.Cut) : (X ⊗ₒ Y).Cut :=
  (U.incl ⊗ₕ V.incl).range

infixr:72 " ⊗ₛ " => ShaFiniteness.Stage.Obj.Cut.tens

/-- Cross, the join of the two cylinders. -/
def cross (U : X.Cut) (V : Y.Cut) : (X ⊗ₒ Y).Cut :=
  (U ⊗ₛ ⊤) ⊔ (⊤ ⊗ₛ V)

variable {ι : Type*} [Finite ι] {n : ℕ}

/-- N-ary box. -/
def tensor {X : ι → C.Obj} (U : ∀ i, (X i).Cut) : (tensor X).Cut :=
  (Hom.tensor fun i => (U i).incl).range

/-- N-ary cross. -/
def crossMany {X : ι → C.Obj} (U : ∀ i, (X i).Cut) : (Obj.tensor X).Cut :=
  (Hom.tensor fun i => (U i).proj).ker

variable {X : Fin n → C.Obj}

def pack (U : ∀ i, (X i).Cut) : (Obj.pack X).Cut :=
  (Hom.pack fun i => (U i).incl).range

def packCross (U : ∀ i, (X i).Cut) : (Obj.pack X).Cut :=
  (Hom.pack fun i => (U i).proj).ker

def fold (U : ∀ i, (X i).Cut) : (Obj.fold X).Cut :=
  (Hom.fold fun i => (U i).incl).range

def foldCross (U : ∀ i, (X i).Cut) : (Obj.fold X).Cut :=
  (Hom.fold fun i => (U i).proj).ker

end OAI.NumberTheory.ShaFiniteness.Stage.Obj.Cut
