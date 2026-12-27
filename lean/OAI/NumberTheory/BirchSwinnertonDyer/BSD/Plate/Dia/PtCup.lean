module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Pt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.BCup

/-!
# Betti cup product at a complex point

See BCup for general `cupAlong` API.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe v v' v'' u u' u''

namespace BSD.Plate

namespace Dia

variable {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
variable {D D' E E' : Dia (QP R)} {k l : ℤ} {r s : R →+* ℂ}

/-- Betti cup product. -/
abbrev ptCup (D E : Dia (QP R)) (r : R →+* ℂ) (A : Type) [CommRing A] :
    DG.Pair ((D.pt r).B A) ((E.pt r).B A) (((D.tensor E).pt r).B A) :=
  D.cupAlong E (QP.ptFunctor r) A

lemma ptCup_eq (D E : Dia (QP R)) (r : R →+* ℂ) (A : Type) [CommRing A] (x y) :
    D.ptCup E r A x y = (D.ptTensor E r).hom.B A ((D.pt r).cup (E.pt r) A x y) :=
  D.cupAlong_cmp E (QP.ptFunctor r) A x y

lemma ptCup_bc (D E : Dia (QP R)) (a : R →+* S) (b : S →+* ℂ)
    (A : Type) [CommRing A] :
    (D.bc a).ptCup (E.bc a) b A = D.ptCup E (b.comp a) A :=
  rfl

lemma ptCup_bilinear (D E : Dia (QP R)) (r : R →+* ℂ) (A : Type) [CommRing A] :
    (D.ptCup E r A).Bilinear A :=
  D.cupAlong_bilinear E (QP.ptFunctor r) A


lemma tensor_ptCup (f : D ⟶ᵈ D') (g : E ⟶ᵈ E')
    (r : R →+* ℂ) (A : Type) [CommRing A] (x y) :
    ((f.tensor g).pt r).B A (D'.ptCup E' r A x y) =
      D.ptCup E r A ((f.pt r).B A x) ((g.pt r).B A y) :=
  tensor_cupAlong f g (QP.ptFunctor r) A x y

lemma extB_ptCup (D E : Dia (QP R)) (r : R →+* ℂ) (σ : A →+* B) (x y) :
    ((D.tensor E).pt r).extB σ (D.ptCup E r A x y) =
      D.ptCup E r B ((D.pt r).extB σ x) ((E.pt r).extB σ y) :=
  D.extB_cupAlong E (QP.ptFunctor r) σ x y

lemma ptConj_ptCup (D E : Dia (QP R)) (h : (starRingEnd ℂ).comp r = s)
    (A : Type) [CommRing A] (x y) :
    ((D.tensor E).ptConj h).hom.B A (D.ptCup E s A x y) =
      D.ptCup E r A ((D.ptConj h).hom.B A x) ((E.ptConj h).hom.B A y) :=
  D.nat_cupAlong E (QP.ptConj h).hom A x y

end Dia
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
