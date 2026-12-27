module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Pt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DiagramQP
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.ProdTop
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DiagramTensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProductTopology

/-!
# Complex points of a quasi-projective diagram

Pt commutes with base change strictly and products up to canonical isomorphism.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe v v' v'' u u' u''

namespace BSD.Plate

open scoped ComplexConjugate Common.Analytic

namespace Dia

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

lemma bc_tensor (D E : Dia (QP R)) (a : R →+* S) :
    (D.tensor E).bc a = (D.bc a).tensor (E.bc a) := rfl

lemma tensorCmp_bc (D E : Dia (QP R)) (a : R →+* S) :
    D.tensorCmp E (QP.baseChange a) = ((D.tensor E).bc a).id :=
  rfl

end Dia

namespace QP

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

lemma preserves_ptFunctor (b : R →+* ℂ) : ProdCat.Preserves (ptFunctor b) :=
  fun X Y => (TopCat.isIso_iff_isHomeomorph _).mpr
    (X.space.prodHomeo Y.space b).isHomeomorph

lemma cmp_ptFunctor_apply (b : R →+* ℂ) (X Y : QP R) (z : (X.prod Y).pt b) :
    ProdCat.cmp (ptFunctor b) X Y z = z := rfl

lemma cmp_ptFunctor_bc (a : R →+* S) (b : S →+* ℂ) (X Y : QP R) :
    ProdCat.cmp (ptFunctor b) (X.bc a) (Y.bc a) =
      ProdCat.cmp (ptFunctor (b.comp a)) X Y := rfl

lemma pt_bcTransport {a b : R →+* S} (h : a = b) (c : S →+* ℂ) (X : QP R) :
    (X.bcTransport h).hom.pt c =
      (ptTransport (show c.comp a = c.comp b by rw [h])).hom.app X := rfl

end QP

namespace Dia

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
variable {D E K : Dia (QP R)} {k l : ℤ}
variable {r s t : R →+* ℂ}

/-- Complex points diagram. -/
abbrev pt (D : Dia (QP R)) (r : R →+* ℂ) : Dia TopCat.{0} :=
  D.map (QP.ptFunctor r)

abbrev Hom.pt (f : D.Hom E k) (r : R →+* ℂ) : (D.pt r).Hom (E.pt r) k :=
  f.map (QP.ptFunctor r)

abbrev Iso.pt (e : D.Iso E) (r : R →+* ℂ) : (D.pt r).Iso (E.pt r) :=
  e.map (QP.ptFunctor r)

lemma pt_bc (D : Dia (QP R)) (a : R →+* S) (b : S →+* ℂ) :
    (D.bc a).pt b = D.pt (b.comp a) := rfl

lemma pt_of (X : QP R) (r : R →+* ℂ) :
    (of X).pt r = of (X.pt r) := rfl

lemma pt_ofHom {X Y : QP R} (u : X ⟶ Y) (r : R →+* ℂ) :
    (ofHom u).pt r = ofHom (u.pt r) := rfl

abbrev ptMap (D : Dia (QP R)) (i : ℂ →+* ℂ) (h : i.comp r = s) (hi : Continuous i) :
    D.pt r ⟶ᵈ D.pt s :=
  D.nat (QP.ptMap i h hi)

abbrev ptMapIso (D : Dia (QP R)) (i : ℂ →+* ℂ) (h : i.comp r = s) (hi : Continuous i) :
    (D.pt r).Iso (D.pt s) :=
  D.natIso (QP.ptMapIso i h hi)

lemma ptMap_id (D : Dia (QP R)) (r : R →+* ℂ) :
    D.ptMap (.id _) (r := r) (s := r) rfl continuous_id = (D.pt r).id :=
  congrArg D.nat (QP.ptMap_id r)

lemma ptMap_comp (D : Dia (QP R)) (i j : ℂ →+* ℂ)
    (h : i.comp r = s) (k : j.comp s = t) (hi : Continuous i) (hj : Continuous j) :
    D.ptMap i h hi ≫ᵈ D.ptMap j k hj =
      D.ptMap (j.comp i) (by rw [RingHom.comp_assoc, h, k]) (hj.comp hi) :=
  congrArg D.nat (QP.ptMap_comp i j h k hi hj)

lemma ptMap_cancel (D : Dia (QP R)) (i : ℂ →+* ℂ)
    (h : i.comp r = s) (k : i.comp s = r) (hi : Continuous i) :
    D.ptMap i h hi ≫ᵈ D.ptMap i k hi = (D.pt r).id :=
  congrArg D.nat (QP.ptMap_cancel i h k hi)

lemma ptMap_natural (f : D.Hom E k)
    (i : ℂ →+* ℂ) (h : i.comp r = s) (hi : Continuous i) :
    f.pt r ≫ᵈ E.ptMap i h hi = (f.pt s).pre (D.ptMap i h hi) :=
  naturality ..

lemma ptMap_of (X : QP R) (i : ℂ →+* ℂ) (h : i.comp r = s) (hi : Continuous i) :
    (of X).ptMap i h hi = ofHom ((QP.ptMap i h hi).app X) := rfl

abbrev ptTransport (D : Dia (QP R)) (h : r = s) :
    (D.pt r).Iso (D.pt s) :=
  D.natIso (QP.ptTransport h)

abbrev ptConj (D : Dia (QP R)) (h : (starRingEnd ℂ).comp r = s) :
    (D.pt r).Iso (D.pt s) :=
  D.natIso (QP.ptConj h)

@[simp] lemma ptTransport_rfl (D : Dia (QP R)) (r : R →+* ℂ) :
    D.ptTransport (r := r) rfl = Iso.refl (D.pt r) :=
  Iso.ext (D.ptMap_id r)

lemma ptTransport_natural (f : D.Hom E k) (h : r = s) :
    f.pt r ≫ᵈ (E.ptTransport h).hom = (f.pt s).pre (D.ptTransport h).hom :=
  ptMap_natural f (.id _) h continuous_id

lemma ptConj_natural (f : D.Hom E k) (h : (starRingEnd ℂ).comp r = s) :
    f.pt r ≫ᵈ (E.ptConj h).hom = (f.pt s).pre (D.ptConj h).hom :=
  ptMap_natural f _ h Complex.continuous_conj

lemma ptConj_inv (D : Dia (QP R)) (h : (starRingEnd ℂ).comp r = s)
    (h' : (starRingEnd ℂ).comp s = r) :
    (D.ptConj h).inv = (D.ptConj h').hom := rfl

lemma ptTransport_inv (D : Dia (QP R)) (h : r = s) :
    (D.ptTransport h).inv = (D.ptTransport h.symm).hom := rfl

lemma ptTransport_trans (D : Dia (QP R)) (h : r = s) (h' : s = t) :
    (D.ptTransport h).hom ≫ᵈ (D.ptTransport h').hom =
      (D.ptTransport (h.trans h')).hom := by
  subst s t; simp

lemma ptConj_cancel (D : Dia (QP R)) (h : (starRingEnd ℂ).comp r = s)
    (h' : (starRingEnd ℂ).comp s = r) :
    (D.ptConj h).hom ≫ᵈ (D.ptConj h').hom = (D.pt r).id :=
  (D.ptConj h).hom_inv

lemma ptConj_of (X : QP R) (h : (starRingEnd ℂ).comp r = s) :
    (of X).ptConj h = ofIso ((QP.ptConj h).app X) := rfl

lemma ptTransport_of (X : QP R) (h : r = s) :
    (of X).ptTransport h = ofIso ((QP.ptTransport h).app X) := rfl

/-- Product comparison isomorphism. -/
def ptTensor (D E : Dia (QP R)) (r : R →+* ℂ) :
    ((D.tensor E).pt r).Iso ((D.pt r).tensor (E.pt r)) :=
  D.tensorCmpIso E _ (QP.preserves_ptFunctor r)

lemma ptTensor_hom (D E : Dia (QP R)) (r : R →+* ℂ) :
    (D.ptTensor E r).hom = D.tensorCmp E (QP.ptFunctor r) := rfl

variable {D' E' : Dia (QP R)}

lemma ptTensor_natural (f : D.Hom D' k) (g : E.Hom E' l) (r : R →+* ℂ) :
    (f.tensorDeg g).pt r ≫ᵈ (D'.ptTensor E' r).hom =
      ((f.pt r).tensorDeg (g.pt r)).pre (D.ptTensor E r).hom :=
  tensorCmp_natural ..

lemma ptTensor_natural₀ (f : D ⟶ᵈ D') (g : E ⟶ᵈ E') (r : R →+* ℂ) :
    (f.tensor g).pt r ≫ᵈ (D'.ptTensor E' r).hom =
      (D.ptTensor E r).hom ≫ᵈ (f.pt r).tensor (g.pt r) :=
  tensorCmp_natural₀ ..

lemma ptMap_tensor (D E : Dia (QP R))
    (i : ℂ →+* ℂ) (h : i.comp r = s) (hi : Continuous i) :
    (D.tensor E).ptMap i h hi ≫ᵈ (D.ptTensor E s).hom =
      (D.ptTensor E r).hom ≫ᵈ (D.ptMap i h hi).tensor (E.ptMap i h hi) := rfl

lemma ptConj_tensor (D E : Dia (QP R)) (h : (starRingEnd ℂ).comp r = s) :
    ((D.tensor E).ptConj h).hom ≫ᵈ (D.ptTensor E s).hom =
      (D.ptTensor E r).hom ≫ᵈ (D.ptConj h).hom.tensor (E.ptConj h).hom := rfl

lemma ptTransport_tensor (D E : Dia (QP R)) (h : r = s) :
    ((D.tensor E).ptTransport h).hom ≫ᵈ (D.ptTensor E s).hom =
      (D.ptTensor E r).hom ≫ᵈ (D.ptTransport h).hom.tensor (E.ptTransport h).hom := rfl

end Dia
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
