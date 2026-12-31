module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Absolute
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Plot
public import OAI.NumberTheory.Langlands.AG.AffSpace.Affine
public import OAI.NumberTheory.Langlands.AG.Smooth
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms.EtaleCoords

/-! # Étale coordinates via maps to affine space -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR

open CategoryTheory NumberTheory.Langlands.AG Space

def affSwitch (S : CommAlgCat.{0} ℤ) : spec S ≅ Spec S where
  hom := Spec.map (ofRingMap (.id S))
  inv := Spec.map (ofRingMap (.id S))

def plan (K : Type) [CommRing K] (ι : Type) : Plot (AffSpace (spec K) ι) where
  A := MvPolynomial ι K
  x := (affSwitch (AffSpace.Poly (aff K) ι)).hom ≫ AffSpace.ofSpec (aff K) ι
  iso := inferInstanceAs (IsIso
    ((affSwitch (AffSpace.Poly (aff K) ι)).hom ≫ AffSpace.ofSpec (aff K) ι))

variable {K : Type} [CommRing K] {ι : Type} {V W : Spc}

structure Square (u : V ⟶ spec K) (ι : Type) where
  p : V ⟶ AffSpace (spec K) ι
  et : Etale p
  base : p ≫ AffSpace.π _ _ = u

namespace Square

variable {u : V ⟶ spec K} (s : Square u ι) (a : Plot V) (b : Plot W)
  {f : W ⟶ V}

def res (hf : Etale f) : Square (f ≫ u) ι :=
  ⟨_,hf.comp s.et,by rw [Category.assoc,s.base]⟩

def ringMap : MvPolynomial ι K →+* a.A :=
  (plan K ι).ringMap a s.p

def coord (i : ι) := s.ringMap a (MvPolynomial.X i)

lemma ringMap_C (k) : s.ringMap a (MvPolynomial.C k) = a.base u k :=
  DFunLike.congr_fun
    (((plan K ι).base_comp a (AffSpace.π _ _) s.p).symm.trans (congrArg _ s.base)) k

lemma coords : Forms.Coords (a.base u) (s.coord a) := by
  refine .of_formallyEtale _ _ ?_
  have h : MvPolynomial.eval₂Hom (a.base u) (s.coord a) = s.ringMap a :=
    MvPolynomial.ringHom_ext
      (by intro r; rw [MvPolynomial.eval₂Hom_C,s.ringMap_C])
      (by intro i; rw [MvPolynomial.eval₂Hom_X']; rfl)
  rw [h]
  let := (s.ringMap a).toAlgebra
  have : Algebra.Etale (MvPolynomial ι K) a.A :=
    (s.et.base (IsPullback.of_horiz_isIso ⟨(plan K ι).w a s.p⟩)).spec
  exact inferInstanceAs (Algebra.FormallyEtale _ _)

lemma res_coord (hf : Etale f) (i) :
    a.ringMap b f (s.coord a i) = (s.res hf).coord b i :=
  DFunLike.congr_fun ((plan K ι).comp a b s.p f).symm (MvPolynomial.X i)

end Square

def HasSquare (u : V ⟶ spec K) : Prop := ∃ d, Nonempty (Square u (Fin d))

lemma HasSquare.res {u : V ⟶ spec K} (s : HasSquare u) {f : W ⟶ V} (hf : Etale f) :
    HasSquare (f ≫ u) := by
  obtain ⟨_,⟨s⟩⟩ := s
  exact ⟨_,⟨s.res hf⟩⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR
