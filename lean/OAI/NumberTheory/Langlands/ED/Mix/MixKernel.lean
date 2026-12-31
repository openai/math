module

public import OAI.NumberTheory.Langlands.ED.Mix.MixTest
public import OAI.NumberTheory.Langlands.ED.RelDiagram
public import OAI.NumberTheory.Langlands.BiproDefs
public import OAI.NumberTheory.Langlands.RelA.RelAdd

/-!
# Two-pencil relations

We use not literally the relation of the two-pencil matrix but the
intersection after its first factor, inside the middle bundle of the
factorization. This simplifies grading in slot calculations.

All powers (copies) are finite biproducts in bundles; passing projections
and injections through the generic functor, we compute relations there.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Mix

open ArithmeticIntersections
open scoped Ac

variable {R : Arith}

/-- Constant-index finite biproduct of bundles. -/
def copies (I : Type) [Finite I] (A : R.Bundle) : R.Bundle :=
  bipro (fun _ : I => A.inB)

/-- Assemble a matrix of relations between bundles into a relation between
biproducts, with the same input used for each entry of a column and the
outputs summed over each row. -/
def relMatrix {I J : Type} [Fintype I] [Fintype J] (A B : R.Bundle)
    (r : I → J → RelA A.gen B.gen) :
    RelA (copies J A).gen (copies I B).gen :=
  ∑ i, ∑ j,
    (R.gen.map (bipro.proj (fun _ => A.inB) j)).asRel ≫ᵣ r i j ≫ᵣ
      (R.gen.map (bipro.incl (fun _ => B.inB) i)).asRel

namespace Test

variable [Division] {neg : Bool}
variable (t : Test neg) (X Y : RelDiagram Unit R)

/-- The middle bundle, after vertical arrows and before horizontal arrows. -/
def middle : R.Bundle :=
  copies t.N ((X four).tensor (Y 0))

/-- First relation in the factorization on the mixed space. -/
def first : RelA (copies Bool ((X 0).tensor (Y 0))).gen (t.middle X Y).gen :=
  relMatrix _ ((X four).tensor (Y 0))
    (fun k j => (tRight (Y 0).gen).relMap (X.rel (t.f k j)))

/-- Second relation in the factorization on the mixed space. -/
def second : RelA (t.middle X Y).gen (copies Bool ((X four).tensor (Y four))).gen :=
  relMatrix ((X four).tensor (Y 0)) _
    (fun i k => (tLeft (X four).gen).relMap (Y.rel (t.g i k)))

/-- Intersection cut in the middle bundle. -/
def kernel : (t.middle X Y).Cut :=
  (t.first X Y).range ⊓ (t.second X Y).ker

/-- Generic rank of intersection cut. -/
def rank : ℝ := R.rank (t.kernel X Y).obj

/-- Degree cost of intersection cut. -/
def degree : EReal := (t.middle X Y).d (t.kernel X Y)

end Test
end OAI.NumberTheory.Langlands.ED.Mix
