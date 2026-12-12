module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Affine.Chart
import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.PolynomialModel.Squares

/-!
# Substitution into an étale chart

Packaging Six.Rock.Square and algebra API.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence

variable (E : Type) [CommRing E] {A S : Type}
  [CommRing A] [CommRing S] [Algebra E A] [Algebra E S] {ι : Type}
  (z : ι → S) (u : ι → A)

open MvPolynomial

structure Fork where
  C : Type
  [ring : CommRing C]
  [alg : Algebra E C]
  a : A →ₐ[E] C
  s : S →ₐ[E] C
  et : a.toRingHom.Etale
  eqn (i : ι) : s (z i) = a (u i)
  uniq {T : Type} [CommRing T] [Algebra E T] (f g : C →ₐ[E] T)
    (e : ∀ x, f (a x) = g (a x)) (h : ∀ y, f (s y) = g (s y)) : f = g

attribute [instance] Fork.ring Fork.alg

variable {E z u}

def Fork.Full (r : Fork E z u) : Prop :=
  ∀ {T : Type} [CommRing T] [Algebra E T] (a : A →ₐ[E] T) (s : S →ₐ[E] T)
    (_e : ∀ i, s (z i) = a (u i)),
    ∃ f : r.C →ₐ[E] T, (∀ x, f (r.a x) = a x) ∧ ∀ x, f (r.s x) = s x

open OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.PolynomialModel

private lemma from_sq (h : Charted E z) {C : Type} [CommRing C] [Algebra E C]
    (a : A →ₐ[E] C) (s : S →ₐ[E] C) (sq : RSq (aeval (R := E) z).toRingHom
      (aeval u).toRingHom s.toRingHom a.toRingHom) :
    ∃ r : Fork E z u, r.Full := by
  refine ⟨⟨C,a,s,sq.etale h,fun i => ?_,fun f g ea es => ?_⟩,?_⟩
  · simpa using RingHom.congr_fun sq.sq (X i)
  · exact AlgHom.ext (RingHom.congr_fun (show f.toRingHom = g.toRingHom from
      sq.uniq (RingHom.ext es) (RingHom.ext ea)))
  intro T _ _ b t e
  have : t.comp (aeval z) = b.comp (aeval u) := by ext; simpa using e _
  obtain ⟨f,es,ea⟩ := sq.lift _ _ (congrArg AlgHom.toRingHom this)
  exact ⟨⟨f,fun x => by
      change f (algebraMap E C x) = _
      rw [← a.commutes]
      exact (RingHom.congr_fun ea _).trans (b.commutes x)⟩,
    RingHom.congr_fun ea,RingHom.congr_fun es⟩

open scoped TensorProduct

-- As Rock.exists_PB, giving the algebra structure via the left factor.
lemma Charted.fork (h : Charted E z) (u : ι → A) : ∃ r : Fork E z u, r.Full := by
  let P := MvPolynomial ι E
  let := (aeval (R := E) z).toRingHom.toAlgebra
  let := (aeval (R := E) u).toRingHom.toAlgebra
  let C := S ⊗[P] A
  let a : A →+* C := Algebra.TensorProduct.includeRight.toRingHom
  let s := algebraMap S C
  let := (s.comp (algebraMap E S)).toAlgebra
  have sq := RSq.tensor P S A
  refine from_sq h ⟨a,fun x => ?_⟩ ⟨s,fun _ => rfl⟩ sq
  change a (algebraMap E A x) = s (algebraMap E S x)
  rw [← (aeval u).commutes, ← (aeval z).commutes]
  exact RingHom.congr_fun sq.sq.symm _

variable (E)

structure Trim (x : A) where
  D : Type
  [ring : CommRing D]
  [alg : Algebra E D]
  a : A →ₐ[E] D
  et : a.toRingHom.Etale
  unit : IsUnit (a x)
  uniq {T : Type} [CommRing T] [Algebra E T] (f g : D →ₐ[E] T)
    (e : ∀ y, f (a y) = g (a y)) : f = g
  lift {T : Type} [CommRing T] [Algebra E T] (b : A →ₐ[E] T)
    (_h : IsUnit (b x)) : ∃ f : D →ₐ[E] T, ∀ y, f (a y) = b y

attribute [instance] Trim.ring Trim.alg

lemma trim (x : A) : Nonempty (Trim E x) :=
  let D := Localization.Away x
  ⟨⟨D,Algebra.algHom E A D,RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway x),
    IsLocalization.Away.algebraMap_isUnit _,
    fun _ _ e => IsLocalization.algHom_ext (Submonoid.powers x) (AlgHom.ext e),
    fun b h =>
      let hh : ∀ y : Submonoid.powers x, IsUnit (b y) :=
        by rintro ⟨_,n,rfl⟩; simpa using h.pow n
      ⟨IsLocalization.liftAlgHom hh,IsLocalization.lift_eq _⟩⟩⟩

lemma charted_X : Charted E (X : ι → MvPolynomial ι E) := by
  rw [Charted,aeval_X_left]
  exact RingHom.etale_algebraMap.mpr (inferInstanceAs (Algebra.Etale (MvPolynomial ι E) (MvPolynomial ι E)))

end OAI.AlgebraicGeometry.ZilberPink.Jacobi
