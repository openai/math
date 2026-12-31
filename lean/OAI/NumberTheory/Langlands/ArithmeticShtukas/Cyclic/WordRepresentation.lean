module

public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Group
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Tensor

/-!
# Representations on words

Step representation `exterior`. Tensor representations `rho`; arrows
for elements of the Frobenius coset; rotation matrices.
See Paper 5, particularly around cyc:rotation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

open LatticeModifications Step
open scoped Matrix

/-- Increasing exterior product indices. -/
abbrev Picks (n r : ℕ) := {I : Finset (Fin n) // I.card = r}

variable {n r : ℕ} {R E : Type} [CommRing R]

/-- Increasing enumeration. -/
def inc (I : Picks n r) : Fin r → Fin n :=
  I.val.orderEmbOfFin I.property

/-- Exterior power matrix. -/
def compound (r : ℕ) (M : Sq n R) : Matrix (Picks n r) (Picks n r) R :=
  Matrix.of fun I J => (M.submatrix (inc I) (inc J)).det

/-- Standard (`down=true`) or dual (`down=false`) representation. -/
def leg (down : Bool) (g : InvMat n R) : Sq n R :=
  if down then g.val else (g⁻¹).valᵀ

/-- Step representation. -/
def exterior (s : Step n E) (g : D n E R) : Matrix s.Idx s.Idx R :=
  compound s.rank (leg s.down (g s.factor))


/-- Representation on the word. -/
def rho (A : Word n E) (g : D n E R) : Mat A A R :=
  Matrix.of fun i j => ∏ t, exterior (A.get t) g (i t) (j t)

/-- Intertwining matrices. -/
def Intertwines {A B : Word n E} (f : Mat A B R) : Prop :=
  ∀ g : D n E R, rho B g * f = f * rho A g

variable (θ : Equiv.Perm E)

/-- Coset element `x` acting on `A`. Remember that `x` is indexed by its
source factors (not its target factors). -/
def arrow (A : Word n E) (x : D n E R) : Mat A (relabel θ A) R :=
  Matrix.reindex (Idxs.rename θ A) (Equiv.refl _) (rho A x)

/-- Rotation matrix on tensors: the swap followed by `x` acting on `B`. -/
def turn (A B : Word n E) (x : D n E R) : Mat (A ++ B) (relabel θ B ++ A) R :=
  tensor (arrow θ B x) (1 : Mat A A R) * swap A B

/-- Arrow as a tensor. -/
def coeff (W : Word n E) (x : D n E R) : Vec (relabel θ W ++ dual W) R :=
  turn θ (dual W) W x * cup W

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
