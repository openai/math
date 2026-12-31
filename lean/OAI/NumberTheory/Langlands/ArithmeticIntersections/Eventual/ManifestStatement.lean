module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Eventual.Data
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleCat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Graph

/-!
# Statement of spectator descent

An eventual system `P` is identified with an underline on all the finite sets
of its given range. On any eventual range between two underlines, compatible
families of maps descend uniquely, integral (i.e., in the bundle category)
as well as generic. This also handles rational maps since rationality of the
graph is preserved and reflected. Includes the involution example, and the
lattice corollary (for subobjects even with arbitrary lower bound).

See `ManifestClosure` for premises. See `Data` for the indexing and tensor arrow conventions;
in particular, in the generic assertion the tensor powers are still of bundles,
but maps and compatibility equations live in generic fibers (using there the
same canonical structural arrows).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Eventual

open CategoryTheory.Langlands

open scoped Ac

variable {R : Arith}

/-- A generic map is rational if its graph is rational. -/
abbrev Rational {A B : R.GB} (f : Mor A B) : Prop := Arith.Bundle.Rat A B f

structure Spectator (W : R.Bundle) : Prop where
  objects : ∀ n (P : System W.inB n),
    ∃ D, Isomorphic (underline W.inB n D) P
  integral : MapsDescend W.inB
  generic : MapsDescend W.inGB
  rational {A B : R.GB} (f : Mor A B) (n : ℕ) :
    Rational f ↔ ∀ i, Rational (inflate W.inGB n f i)
  involution : InvolutionEffective W.inB
  lattice (P : R.Bundle) (S : Sb P.obj)
      (L : Sb (P.obj ⊗ₒ W.obj)) (lower : (tRight W.obj).sub S ≤ L)
      (swap : (tSwapRight P.obj W.obj W.obj).hom.push ((tRight W.obj).sub L) =
        (tRight W.obj).sub L) :
    ∃! T : Sb P.obj, S ≤ T ∧ (tRight W.obj).sub T = L

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Eventual
