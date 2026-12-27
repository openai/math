module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Adic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Et.Fleet

/-!
# Galois comparisons on diagram cohomology

`D.gal A r σ τ`: comparison from σ to τ, on Betti realization with
coefficients A. Here D a smooth quasi-projective diagram over R,
r:R→k, σ τ:k→ℂ where k algebraically closed.
A any GalTag (finite commutative ring, ℤp or ℚp).

Strict (defeq) across base change in R (unchanged k). Across
algebraically closed extensions of k, use `D.gal_extend`.

The comparison commutes with pullback along diagram morphisms
(`Dia.gal_naturality`) and with change of coefficient rings (`Dia.extB_gal`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Filter

namespace BSD.Plate

namespace Et

variable {C : Type*} [Category* C] {I : Type} {F : I → C ⥤ TopCat.{0}}

def Race.seed (b : Race F) (i j : I) (D : Dia C) :
    (D.map (F i)).AdicSeed (D.map (F j)) where
  app A _ _ := b.glide A i j D
  coeff u := b.coeff u i j D

def fleet : Fleet := Classical.choice exists_fleet

variable {k R : Type} [Field k] [CommRing R]

def race [IsAlgClosed k] (r : R →+* k) :
    Race (fun σ : k →+* ℂ => QP.ptFunctor (σ.comp r)) :=
  (fleet.nav k).over r

end Et

namespace Dia

variable {R S k K : Type} [CommRing R] [CommRing S]
variable [Field k] [Field K] [IsAlgClosed k] [IsAlgClosed K]
variable (D : Dia (QP R)) {E L : Dia (QP R)}

/-- Galois comparison. -/
def gal (A : Type) [CommRing A] [GalTag A] (r : R →+* k) (σ τ : k →+* ℂ) :
    ((D.pt (σ.comp r)).B A).Hom ((D.pt (τ.comp r)).B A) :=
  ((Et.race r).seed σ τ D).extend A

variable (r : R →+* k) (σ τ ν : k →+* ℂ)

lemma extB_gal {A B : Type} [CommRing A] [CommRing B] [GalTag A] [GalTag B]
    (u : A →+* B) (x) :
    (D.pt (τ.comp r)).extB u (D.gal A r σ τ x) =
      D.gal B r σ τ ((D.pt (σ.comp r)).extB u x) :=
  AdicSeed.extB_extend _ (Et.ft _ _) (Et.ft _ _) u x

lemma coeff_gal {A B : Type} [CommRing A] [CommRing B] [Finite A] [Finite B]
    (u : A →+ B) (x) :
    (D.pt (τ.comp r)).coeff u (D.gal A r σ τ x) =
      D.gal B r σ τ ((D.pt (σ.comp r)).coeff u x) :=
  (Et.race r).coeff u σ τ D x


lemma gal_linear (A : Type) [CommRing A] [GalTag A] :
    (D.gal A r σ τ).Linear A :=
  AdicSeed.linear_extend _ _

lemma gal_smul {A : Type} [CommRing A] [GalTag A] (a : A) (x) :
    D.gal A r σ τ (a • x) = a • D.gal A r σ τ x :=
  D.gal_linear r σ τ A a x

@[simp] lemma gal_self :
    ∀ (A : Type) [CommRing A] [GalTag A] x, D.gal A r σ σ x = x := by
  refine adic_eq₁ (Et.ft _ _) (Et.ft _ _) ?_ ?_ ?_
  · intro A _ _
    exact (Et.race r).self A σ D
  · simp only [extB_gal, implies_true]
  · simp only [map_nsmul, implies_true]

lemma gal_gal :
    ∀ (A : Type) [CommRing A] [GalTag A] x,
      D.gal A r τ ν (D.gal A r σ τ x) = D.gal A r σ ν x := by
  refine adic_eq₁ (Et.ft _ _) (Et.ft _ _) ?_ ?_ ?_
  · intro A _ _
    exact (Et.race r).trans A σ τ ν D
  · simp only [extB_gal, implies_true]
  · simp only [map_nsmul, implies_true]


variable {D}

lemma gal_naturality {n : ℤ} (f : D.Hom E n) :
    ∀ (A : Type) [CommRing A] [GalTag A] x,
      D.gal A r σ τ ((f.pt (σ.comp r)).B A x) =
        (f.pt (τ.comp r)).B A (E.gal A r σ τ x) := by
  refine adic_eq₁ (Et.ft _ _) (Et.ft _ _) ?_ ?_ ?_
  · intro A _ _
    exact (Et.race r).natural A σ τ f
  · simp only [extB_gal,extB_B, implies_true]
  · simp only [map_nsmul, implies_true]

lemma connect_gal (A : Type) [CommRing A] [Finite A] :
    Theory.Connect
      ((Sing A).pre (QP.ptFunctor (σ.comp r)))
      ((Sing A).pre (QP.ptFunctor (τ.comp r)))
      (fun D => D.gal A r σ τ) :=
  (Et.race r).connect A σ τ

lemma gal_rule (b : Theory.Rule D E L)
    (A : Type) [CommRing A] [Finite A] (x y) :
    L.gal A r σ τ (b.atPt (σ.comp r) A x y) =
      b.atPt (τ.comp r) A (D.gal A r σ τ x) (E.gal A r σ τ y) :=
  (Et.race r).rule b A σ τ x y

variable (D)


lemma gal_extend (i : k →+* K) (σ τ : K →+* ℂ)
    (A : Type) [CommRing A] [GalTag A] :
    D.gal A (i.comp r) σ τ = D.gal A r (σ.comp i) (τ.comp i) := by
  unfold gal Et.race
  rw [Et.fleet.extend]
  rfl

lemma gal_ptMap (i : ℂ →+* ℂ) (h : i.comp τ = σ) (hi : Continuous i) :
    ∀ (A : Type) [CommRing A] [GalTag A] x,
      D.gal A r σ τ x =
        (D.ptMap i (show i.comp (τ.comp r) = σ.comp r by rw [← h]; rfl) hi).B A x := by
  refine adic_eq₁ (Et.ft _ _) (Et.ft _ _) ?_ ?_ ?_
  · intro A _ _
    exact (Et.fleet.nav k).ptMap_over r D A σ τ i h hi
  · simp only [extB_gal,extB_B, implies_true]
  · simp only [map_nsmul, implies_true]

variable (A : Type) [CommRing A] [GalTag A]

lemma gal_conj (h : (starRingEnd ℂ).comp σ = τ) (x) :
    D.gal A r σ τ x =
      (D.ptConj (show (starRingEnd ℂ).comp (σ.comp r) = τ.comp r by rw [← h]; rfl)).inv.B A x := by
  have h' : (starRingEnd ℂ).comp τ = σ := by rw [← h]; ext; simp
  exact D.gal_ptMap r σ τ _ h' Complex.continuous_conj A x


@[simp] lemma gal_inverse (x) :
    D.gal A r τ σ (D.gal A r σ τ x) = x := by rw [gal_gal,gal_self]

lemma gal_bijective : Function.Bijective (D.gal A r σ τ) :=
  ⟨Function.LeftInverse.injective (D.gal_inverse r σ τ A),
   Function.RightInverse.surjective (D.gal_inverse r τ σ A)⟩

lemma gal_eq_iff (x y) :
    D.gal A r σ τ x = y ↔ x = D.gal A r τ σ y := by
  rw [← (D.gal_bijective r τ σ A).injective.eq_iff,gal_inverse]

lemma gal_bc (a : R →+* S) (b : S →+* k) :
    (D.bc a).gal A b σ τ = D.gal A (b.comp a) σ τ := rfl


end Dia

namespace Dia

variable {R k : Type} [CommRing R] [Field k] [IsAlgClosed k]
variable (r : R →+* k) (σ τ : k →+* ℂ)

private def stamp (X : TopCat.{0}) (A : Type) [CommRing A] : A → (of X).B A :=
  Sing.bCnst X A

private lemma extB_stamp {A B : Type} [CommRing A] [CommRing B]
    (X : QP R) (b : R →+* ℂ) (c : A →+* B) (a) :
    ((of X).pt b).extB c (stamp (X.pt b) A a) = stamp (X.pt b) B (c a) :=
  Sing.bCoeff_bCnst _ c.toAddMonoidHom a

private lemma gal_stamp_one (X : QP R) :
    ∀ (A : Type) [CommRing A] [GalTag A],
      (of X).gal A r σ τ (stamp (X.pt (σ.comp r)) A 1) =
      stamp (X.pt (τ.comp r)) A 1 := by
  refine adic_eq₀ (Et.ft (of X) _) ?_ ?_
  · intro A _ _
    exact (Et.race r).cnst X A σ τ 1
  · simp only [extB_gal, extB_stamp, map_one, implies_true]

lemma gal_bCnst (X : QP R) (A : Type) [CommRing A] [GalTag A] (a : A) :
    (of X).gal A r σ τ (Sing.bCnst (X.pt (σ.comp r)) A a) =
    Sing.bCnst (X.pt (τ.comp r)) A a := by
  have e := gal_stamp_one r σ τ X A
  unfold stamp at e
  rw [show a = a • (1:A) from (mul_one a).symm, Sing.bCnst_smul, Sing.bCnst_smul,
    gal_smul,e]


lemma eventually_gal_close {I : Type*} {f : Filter I}
    (D : Dia (QP R)) (A : Type) [CommRing A] [Finite A]
    (g : I → k →+* ℂ) (hg : ∀ x, ∀ᶠ i in f, g i x = σ x) :
    ∀ᶠ i in f, ∀ (h : D.Close ((g i).comp r) (σ.comp r)) x,
      D.gal A r σ (g i) x = h.atId.B A x :=
  (Et.fleet.nav k).close_over r D A σ g hg

end Dia
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
