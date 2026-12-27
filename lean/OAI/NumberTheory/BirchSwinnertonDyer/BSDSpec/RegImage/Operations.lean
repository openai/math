module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Matrix operations

Used to specify our K-theoretic regulator source in [Source](Source.lean).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage

abbrev SquareGL (R : Type) [CommRing R] (r : ℕ) := (Matrix (Fin r) (Fin r) R)ˣ

def SquareGL.map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (r : ℕ) :
    SquareGL R r →* SquareGL S r :=
  Units.map f.mapMatrix.toMonoidHom

abbrev WedgeIndex (r : ℕ) := {p : Fin r × Fin r // p.1 < p.2}
abbrev wedgeRank (r : ℕ) := Fintype.card (WedgeIndex r)

def wedgeEquiv (r : ℕ) : WedgeIndex r ≃ Fin (wedgeRank r) :=
  Fintype.equivFin _

/-- Stabilization by padding with identity, tensor square, exterior square. -/
structure Operations (R : Type) [CommRing R] where
  pad {r s : ℕ} : r ≤ s → SquareGL R r →* SquareGL R s
  tensor (r : ℕ) : SquareGL R r →* SquareGL R (r * r)
  wedge (r : ℕ) : SquareGL R r →* SquareGL R (wedgeRank r)
  pad_entry {r s : ℕ} (h : r ≤ s) (g : SquareGL R r) (i j) :
    (pad h g).val i j =
      if H : i.val < r ∧ j.val < r then g.val ⟨_, H.1⟩ ⟨_, H.2⟩
      else if i = j then 1 else 0
  tensor_entry {r : ℕ} (g : SquareGL R r) (i j : Fin r × Fin r) :
    (tensor r g).val (finProdFinEquiv i) (finProdFinEquiv j) =
      g.val i.1 j.1 * g.val i.2 j.2
  wedge_entry {r : ℕ} (g : SquareGL R r) (i j : WedgeIndex r) :
    (wedge r g).val (wedgeEquiv r i) (wedgeEquiv r j) =
      g.val i.val.1 j.val.1 * g.val i.val.2 j.val.2 -
      g.val i.val.1 j.val.2 * g.val i.val.2 j.val.1

/-! Also specify the ring for our affine replacement:
the coordinate ring of the symmetric square of an affine scheme. -/

open scoped TensorProduct

variable (R : Type) [CommRing R] [Algebra ℚ R]

def symPairSub : Subalgebra ℚ (R ⊗[ℚ] R) :=
  (Algebra.TensorProduct.comm ℚ R R).toAlgHom.equalizer (AlgHom.id _ _)

abbrev SymPair : Type := ↥(symPairSub R)

/-- Restriction to diagonal. -/
def symPairDiag : SymPair R →ₐ[ℚ] R :=
  (Algebra.TensorProduct.lmul' ℚ).comp (symPairSub R).val

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
