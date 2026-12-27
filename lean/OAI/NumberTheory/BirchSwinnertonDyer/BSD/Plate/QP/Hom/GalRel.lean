module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GalQP
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.EvalFiber

/-!
Wrappers for `Dia.gal` on pairs:

* `u.relGal A r σ τ`, `u : X ⟶ Y`

Base change of `relGal` is not necessarily defeq.

Lemmas here can compile slowly (~100 CPU seconds),
because they interface via definitional equality of pairs with diagrams.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open scoped BSD.Common.Analytic

namespace BSD.Plate

open Sing

namespace QP

variable {R k K : Type} [CommRing R]
variable [Field k] [Field K] [IsAlgClosed k] [IsAlgClosed K]
variable {X Y X' Y' : QP R}

def Hom.relGal (u : X ⟶ Y) (A : Type) [CommRing A] [GalTag A]
    (r : R →+* k) (σ τ : k →+* ℂ) :
    (u.relB (σ.comp r) A).Hom (u.relB (τ.comp r) A) :=
  (Dia.pair u).gal A r σ τ

namespace Hom

variable (u : X ⟶ Y)
variable (r : R →+* k) (σ τ ν : k →+* ℂ)
variable (A : Type) [CommRing A] [GalTag A]

lemma relGal_linear : (u.relGal A r σ τ).Linear A :=
  without_expected_type (Dia.pair u).gal_linear r σ τ A

lemma relGal_bijective : Function.Bijective (u.relGal A r σ τ) :=
  without_expected_type (Dia.pair u).gal_bijective r σ τ A

@[simp]
lemma relGal_self (x) : u.relGal A r σ σ x = x :=
  without_expected_type (Dia.pair u).gal_self r σ A x

lemma relGal_relGal (x) : u.relGal A r τ ν (u.relGal A r σ τ x) = u.relGal A r σ ν x :=
  without_expected_type (Dia.pair u).gal_gal r σ τ ν A x

lemma relGal_extend (i : k →+* K) (σ τ : K →+* ℂ) :
    u.relGal A (i.comp r) σ τ = u.relGal A r (σ.comp i) (τ.comp i) :=
  without_expected_type (Dia.pair u).gal_extend r i σ τ A

lemma bRelCoeff_relGal {A B : Type} [CommRing A] [CommRing B] [GalTag A] [GalTag B]
    (v : A →+* B) (x) :
    bRelCoeff _ v.toAddMonoidHom (u.relGal A r σ τ x) =
      u.relGal B r σ τ (bRelCoeff _ v.toAddMonoidHom x) :=
  without_expected_type (Dia.pair u).extB_gal r σ τ v x

lemma bRelCoeff_relGal_fin {A B : Type} [CommRing A] [CommRing B] [Finite A] [Finite B]
    (v : A →+ B) (x) :
    bRelCoeff _ v (u.relGal A r σ τ x) =
      u.relGal B r σ τ (bRelCoeff _ v x) :=
  without_expected_type (Dia.pair u).coeff_gal r σ τ v x

variable {u' : X' ⟶ Y'} {i : X ⟶ X'} {j : Y ⟶ Y'}

lemma relGal_relBMap (sq : u ≫ j = i ≫ u') (x) :
    u.relGal A r σ τ (relBMap sq _ A x) =
      relBMap sq _ A (u'.relGal A r σ τ x) :=
  without_expected_type Dia.gal_naturality r σ τ (Dia.pairMap i j sq) A x

private lemma along {D E : Dia (QP R)} {n : ℤ} (f : D.Hom E n)
    (g : ∀ b : R →+* ℂ, ((E.pt b).B A).Hom ((D.pt b).B A) n)
    (h : ∀ b, g b = (f.pt b).B A)
    (x) :
    D.gal A r σ τ (g (σ.comp r) x) = g (τ.comp r) (E.gal A r σ τ x) := by
  rw [h, h]
  apply Dia.gal_naturality

lemma relGal_bRelIn (x) :
    u.relGal A r σ τ (bRelIn _ A x) =
      bRelIn _ A (X.gal A r σ τ x) :=
  without_expected_type along r σ τ A (Dia.pairπ u)
    (fun b => bRelIn (u.cont b) A)
    (fun b => without_expected_type congrArg DG.Hom.H
      (Dia.eval_pairπ u ((Sing A).pre (QP.ptFunctor b))).symm) x

lemma gal_bRelOut (x) :
    Y.gal A r σ τ (bRelOut (u.cont _) A x) =
      bRelOut _ A (u.relGal A r σ τ x) :=
  without_expected_type along r σ τ A (Dia.pairι u)
    (fun b => bRelOut (u.cont b) A)
    (fun b => without_expected_type congrArg DG.Hom.H
      (Dia.eval_pairι u ((Sing A).pre (QP.ptFunctor b))).symm) x

end Hom
end QP
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
