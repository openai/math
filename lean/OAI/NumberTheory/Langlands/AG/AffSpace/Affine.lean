module

public import OAI.NumberTheory.Langlands.AG.AffSpace.Basic
public import OAI.NumberTheory.Langlands.SpacePullback
public import Mathlib.Algebra.MvPolynomial.Eval

/-! # Affine space over an affine -/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k] {X Y Z : Space k}
  {ι : Type} {A B : CommAlgCat.{0} k}

namespace AffSpace

lemma isPullback (f : Y ⟶ X) (ι : Type) :
    IsPullback (map f ι) (π Y ι) (π X ι) f :=
  Space.isPullback_of_app (map_π f)
    (fun A _ _ h h' => Prod.ext h'
      (congrArg (fun z : AffSpace X ι A => z.2) h))
    (fun _ x y h => ⟨(y, x.2), Prod.ext h.symm rfl, rfl⟩)

abbrev Poly (A : CommAlgCat.{0} k) (ι : Type) :=
  CommAlgCat.of k (MvPolynomial ι A)

def polyMap (A : CommAlgCat.{0} k) (ι : Type) : A ⟶ Poly A ι :=
  CommAlgCat.ofHom (IsScalarTower.toAlgHom k A (MvPolynomial ι A))

lemma polyMap_apply (a : A) :
    polyMap A ι a = MvPolynomial.C a := rfl

/-- Identification of the polynomial spectrum with affine space. -/
def ofSpec (A : CommAlgCat.{0} k) (ι : Type) :
    Spec (Poly A ι) ⟶ AffSpace (Spec A) ι :=
  Space.ofPoint (polyMap A ι, MvPolynomial.X)

lemma ofSpec_app (x : Poly A ι ⟶ B) :
    (ofSpec A ι).app x =
      (polyMap A ι ≫ x, fun i => x (MvPolynomial.X i)) := rfl

lemma ofSpec_π :
    ofSpec A ι ≫ π _ ι = Spec.map (polyMap A ι) := rfl

instance (A : CommAlgCat.{0} k) (ι : Type) : IsIso (ofSpec A ι) := by
  rw [Space.isIso_iff_bijective]
  intro B
  constructor
  · intro x y h
    apply CommAlgCat.hom_ext
    apply MvPolynomial.algHom_ext'
    · exact congrArg (fun z => (z.1 : A ⟶ B).hom) h
    · exact fun i => congrArg (fun z => z.2 i) h
  · rintro ⟨(f : A ⟶ B), x⟩
    refine ⟨CommAlgCat.ofHom (MvPolynomial.aevalTower f.hom x),
      Prod.ext (CommAlgCat.hom_ext ?_) (funext (MvPolynomial.aevalTower_X _ _))⟩
    exact MvPolynomial.aevalTower_comp_toAlgHom _ _

end AffSpace
end OAI.NumberTheory.Langlands.AG
