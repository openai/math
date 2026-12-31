module

public import OAI.NumberTheory.Langlands.DG.Enh
public import OAI.NumberTheory.Langlands.DG.Tri
public import OAI.NumberTheory.Langlands.DG.Weak
public import OAI.NumberTheory.Langlands.TriCat.TriShift
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

open CategoryTheory Limits Module

/-- An ample supply of Kan extensions into these coefficients, at the
level of adjoints on homotopy categories. For adjointhood to evaluation
at an object of a dg category, we can describe the values up to (noncanonical)
isomorphism: tensors and cotensors by the graded arrows. -/
structure Thickened (D : DGCat) [Stable D] : Prop where
  products : HasProducts.{0} D.Obj
  coproducts : HasCoproducts.{0} D.Obj
  diag_products (K : Shape) : HasProducts.{0} (K ⤇ D).Obj
  diag_coproducts (K : Shape) : HasCoproducts.{0} (K ⤇ D).Obj
  pullL {K L} (r : Shape.Hom K L) : (r.pull D).h.IsRightAdjoint
  pullR {K L} (r : Shape.Hom K L) : (r.pull D).h.IsLeftAdjoint
  vertL {K : Shape} (i : K.Obj) : (vert D i).h.IsRightAdjoint
  vertR {K : Shape} (i : K.Obj) : (vert D i).h.IsLeftAdjoint
  left_basis {C : DGCat.{0}} (i : C.Obj)
    {L} (_ : L ⊣ (vert D (K := C.bar) i).h)
    (X j) {I : ℤ → Type} (_ : ∀ n, Basis (I n) ℚ ((C.hom i j).H n)) :
    letI := coproducts
    Nonempty ((L.obj X).ob j ≅ ∐ fun k : Sigma I => D.triCat.shift X (-k.1))
  right_basis {C : DGCat.{0}} (i : C.Obj)
    {R} (_ : (vert D (K := C.bar) i).h ⊣ R)
    (X j) {I : ℤ → Type} (_ : ∀ n, Basis (I n) ℚ ((C.hom j i).H n)) :
    letI := products
    Nonempty ((R.obj X).ob j ≅ ∏ᶜ fun k : Sigma I => D.triCat.shift X k.1)

class KanLaw : Prop where
  thicken (C : DGCat.{0}) :
    ∃ (D : DGCat.{1}) (_ : Stable D) (J : Strict C D),
      Thickened D ∧ J.QFF ∧ ∀ X,
        (∀ Y n, Subsingleton (J.obj Y ⟶ D.triCat.shift X n)) → IsZero X

namespace Thickened

variable {D : DGCat} [Stable D] (t : Thickened D) {C : DGCat.{0}}

theorem left_value (i : C.Obj) {L} (a : L ⊣ (vert D (K := C.bar) i).h) (X j) :
    letI := t.coproducts
    ∃ (I : Type) (n : I → ℤ), (∀ k, ¬ Subsingleton ((C.hom i j).H (n k))) ∧
      Nonempty ((L.obj X).ob j ≅ ∐ fun k => D.triCat.shift X (-n k)) :=
  let b n := Free.chooseBasis ℚ ((C.hom i j).H n)
  ⟨_,Sigma.fst,fun k _ => (b k.1).ne_zero k.2 (Subsingleton.elim ..),
    t.left_basis i a X j b⟩

theorem right_value (i : C.Obj) {R} (a : (vert D (K := C.bar) i).h ⊣ R) (X j) :
    letI := t.products
    ∃ (I : Type) (n : I → ℤ), (∀ k, ¬ Subsingleton ((C.hom j i).H (n k))) ∧
      Nonempty ((R.obj X).ob j ≅ ∏ᶜ fun k => D.triCat.shift X (n k)) :=
  let b n := Free.chooseBasis ℚ ((C.hom j i).H n)
  ⟨_,Sigma.fst,fun k _ => (b k.1).ne_zero k.2 (Subsingleton.elim ..),
    t.right_basis i a X j b⟩

end Thickened
end OAI.NumberTheory.Langlands.DG
