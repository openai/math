module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Gact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Beta

/-!
# Galois comparisons for singleton diagrams

* PairRule: convenient criterion to check compatibility with
  operations induced at theory level (also for diagrams).
* `X.gal`, `X.gact` and wrappers.

-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Filter
open scoped _root_.Topology

namespace BSD.Plate

open Sing

namespace Theory

variable {C : Type*} [Category* C]

/-- A recipe to obtain a product on diagram cohomology
from a product of theories. -/
structure PairRule (D E L : Dia C) where
  pair (T : Theory C) (p : T.Pair T T) :
    (D.ev T).Pair (E.ev T) (L.ev T)
  comm (T U : Theory C) (p : T.Pair T T) (q : U.Pair U U)
    (i : T.Hom U) (h : p.CommSq q i i i)
    (x y) :
    i.ev L (pair T p x y) = pair U q (i.ev D x) (i.ev E y)

namespace PairRule

def vertex (X : C) : PairRule (.of X) (.of X) (.of X) where
  pair T p := (p.app X).H
  comm T U p q i h := by
    change ∀ x y, (i.app X).H ((p.app X).H x y) =
      (q.app X).H ((i.app X).H x) ((i.app X).H y)
    intro x y
    induction x using DG.H_induction
    induction y using DG.H_induction
    simp only [DG.Hom.H_cl,DG.Pair.H_cl]
    exact DG.cl_congr (h X _ _)

def rule {D E L : Dia C} (b : PairRule D E L) : Rule D E L where
  op T p x y := b.pair T p x y
  comm := b.comm


variable {R : Type} [CommRing R] {D E L : Dia (QP R)}
variable (b : PairRule D E L) (a : R →+* ℂ)

abbrev ptPair (A : Type) [CommRing A] :
    ((D.pt a).B A).Pair ((E.pt a).B A) ((L.pt a).B A) :=
  b.pair _ ((tCup A).pre (QP.ptFunctor a))

lemma extB_ptPair {A B : Type} [CommRing A] [CommRing B] (i : A →+* B) (x y) :
    (L.pt a).extB i (b.ptPair a A x y) =
      b.ptPair a B ((D.pt a).extB i x) ((E.pt a).extB i y) :=
  b.comm _ _ ((tCup A).pre _) ((tCup B).pre _)
    ((tCoeff i.toAddMonoidHom).pre (QP.ptFunctor a))
    (fun X => tCup_coeff i (X.pt a)) x y

variable {k : Type} [Field k] [IsAlgClosed k]

lemma gal_ptPair (r : R →+* k) (σ τ : k →+* ℂ) :
    ∀ (A : Type) [CommRing A] [GalTag A] x y,
      L.gal A r σ τ (b.ptPair (σ.comp r) A x y) =
        b.ptPair (τ.comp r) A (D.gal A r σ τ x) (E.gal A r σ τ y) := by
  refine Dia.adic_eq₂ (Et.ft _ _) (Et.ft _ _) (Et.ft _ _) ?_ ?_ ?_
  · exact fun A _ _ => Dia.gal_rule r σ τ b.rule A
  · simp only [Dia.extB_gal, extB_ptPair, implies_true]
  · simp only [map_nsmul, AddMonoidHom.smul_apply, implies_true]


end PairRule
end Theory

namespace QP

variable {R S k K : Type} [CommRing R] [CommRing S]
variable [Field k] [Field K] [IsAlgClosed k] [IsAlgClosed K]
variable (X : QP R) {Y : QP R}

abbrev gal (A : Type) [CommRing A] [GalTag A] (r : R →+* k) (σ τ : k →+* ℂ) :
    (X.B (σ.comp r) A).Hom (X.B (τ.comp r) A) :=
  (Dia.of X).gal A r σ τ

abbrev gact (b : R →+* Qbar) (A : Type) [CommRing A] [GalTag A] (g : GalAbs ℚ) :
    (X.B (arch b) A).Hom (X.B (arch b) A) :=
  (Dia.of X).gact b A g

variable (r : R →+* k) (σ τ υ : k →+* ℂ)

lemma bCoeff_gal {A B : Type} [CommRing A] [CommRing B] [GalTag A] [GalTag B]
    (i : A →+* B) (x) :
    bCoeff _ i.toAddMonoidHom (X.gal A r σ τ x) =
      X.gal B r σ τ (bCoeff _ i.toAddMonoidHom x) :=
  Dia.extB_gal (.of X) r σ τ i x

lemma bCoeff_gal_fin {A B : Type} [CommRing A] [CommRing B] [Finite A] [Finite B]
    (i : A →+ B) (x) :
    bCoeff _ i (X.gal A r σ τ x) =
      X.gal B r σ τ (bCoeff _ i x) :=
  Dia.coeff_gal (.of X) r σ τ i x


variable (b : R →+* Qbar) (A : Type) [CommRing A] [GalTag A]

lemma gal_linear : (X.gal A r σ τ).Linear A :=
  Dia.gal_linear (.of X) r σ τ A

lemma gal_smul (a : A) (x) : X.gal A r σ τ (a • x) = a • X.gal A r σ τ x :=
  X.gal_linear r σ τ A a x

lemma gal_self (x) : X.gal A r σ σ x = x :=
  Dia.gal_self (.of X) r σ A x

lemma gal_gal (x) : X.gal A r τ υ (X.gal A r σ τ x) = X.gal A r σ υ x :=
  Dia.gal_gal (.of X) r σ τ υ A x

lemma gal_inverse (x) : X.gal A r τ σ (X.gal A r σ τ x) = x := by
  rw [gal_gal,gal_self]

lemma gal_bijective : Function.Bijective (X.gal A r σ τ) :=
  Dia.gal_bijective (.of X) r σ τ A

lemma gal_bCnst (a : A) : X.gal A r σ τ (bCnst _ A a) = bCnst _ A a :=
  Dia.gal_bCnst r σ τ X A a

lemma gal_bOne : X.gal A r σ τ (bOne _ A) = bOne _ A :=
  X.gal_bCnst r σ τ A 1

lemma gal_bCup (x y) :
    X.gal A r σ τ (bCup _ A x y) = bCup _ A (X.gal A r σ τ x) (X.gal A r σ τ y) :=
  (Theory.PairRule.vertex X).gal_ptPair r σ τ A x y


lemma gal_B {X : QP R} (f : X ⟶ Y) (x) :
    X.gal A r σ τ (f.B (σ.comp r) A x) = f.B (τ.comp r) A (Y.gal A r σ τ x) :=
  Dia.gal_naturality r σ τ (Dia.ofHom f) A x

lemma gal_extend (i : k →+* K) (σ τ : K →+* ℂ) :
    X.gal A (i.comp r) σ τ = X.gal A r (σ.comp i) (τ.comp i) :=
  Dia.gal_extend (.of X) r i σ τ A

lemma gal_bc (a : R →+* S) (b : S →+* k) :
    (X.bc a).gal A b σ τ = X.gal A (b.comp a) σ τ := rfl


lemma gact_linear (g : GalAbs ℚ) : (X.gact b A g).Linear A :=
  Dia.gact_linear (.of X) b A g

lemma gact_eq {g : GalAbs ℚ} (h : X.Close b (drift g b)) (x) :
    X.gact b A g x =
      h.hom.B qbarComplex.toRingHom A
        (X.gal A b qbarComplex.toRingHom (arch g.toAlgHom.toRingHom) x) :=
  Dia.gact_eq (.of X) b A (.of h) x


lemma gact_bCnst {g : GalAbs ℚ} (h : X.Close b (drift g b)) (a : A) :
    X.gact b A g (bCnst _ A a) = bCnst _ A a := by
  rw [gact_eq _ _ _ h, gal_bCnst]
  exact h.hom.B_bCnst ..

lemma gact_bCup (g : GalAbs ℚ) (x y) :
    X.gact b A g (bCup _ A x y) = bCup _ A (X.gact b A g x) (X.gact b A g y) := by
  by_cases h : (Dia.of X).Close b (drift g b)
  · have e := gact_eq X b A (h.obj ())
    rw [e,e,e,gal_bCup]
    exact Hom.B_bCup ..
  · have : X.gact b A g = 0 := _root_.dite_eq_right h
    simp [this]

lemma eventually_gact_B {X : QP R} (f : X ⟶ Y) :
    ∀ᶠ g in seat b, ∀ (A : Type) [CommRing A] [GalTag A] x,
      X.gact b A g (f.B (arch b) A x) = f.B (arch b) A (Y.gact b A g x) :=
  Dia.eventually_gact_naturality b (Dia.ofHom f)

lemma gact_one (x) : X.gact b A 1 x = x :=
  Dia.gact_one (.of X) b A x

lemma gact_mul {g h : GalAbs ℚ} (hg : X.Close b (drift g b)) (hh : X.Close b (drift h b)) (x) :
    X.gact b A (g * h) x = X.gact b A g (X.gact b A h x) :=
  Dia.gact_mul (.of X) b A (Dia.Close.of hg) (Dia.Close.of hh) x

lemma gact_bijective {g : GalAbs ℚ} (h : X.Close b (drift g b)) :
    Function.Bijective (X.gact b A g) :=
  Dia.gact_bijective (.of X) b A (Dia.Close.of h)

lemma eventually_gact_bc (a : R →+* S) (b : S →+* Qbar) :
    ∀ᶠ g in seat b, ∀ (A : Type) [CommRing A] [GalTag A],
      (X.bc a).gact b A g = X.gact (b.comp a) A g :=
  Dia.eventually_gact_bc (.of X) a b

end QP
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
