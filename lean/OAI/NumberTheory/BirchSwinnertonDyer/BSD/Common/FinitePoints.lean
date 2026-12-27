module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Properties
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Affine

/-!
# Finiteness of points over finite local rings
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open AlgebraicGeometry CategoryTheory

variable {R S : Type} [CommRing R] [CommRing S] [Finite S]

private lemma finiteSpec (f : R →+* S) {A : Type} [CommRing A]
    (u : Spec (.of A) ⟶ Spec (.of R)) (hu : LocallyOfFiniteType u) :
    Finite (spOver f ⟶ Over.mk u) := by
  obtain ⟨a,rfl⟩ : ∃ a, spMap a = u := ⟨_, spMap_spPreimage _⟩
  let := a.toAlgebra
  let := f.toAlgebra
  have : RingHom.FiniteType a := HasRingHomProperty.Spec_iff.mp hu
  have : Algebra.FiniteType R A := this
  obtain ⟨s,hs⟩ := this.out
  have : Finite (A →ₐ[R] S) := Finite.of_injective
    (fun g => fun x : s => g x) (fun _ _ h =>
      AlgHom.ext_of_adjoin_eq_top hs (fun x hx => congrFun h ⟨x,hx⟩))
  let toAlg (v : {i : A →+* S // i.comp a = f}) : A →ₐ[R] S := {
    __ := v.1
    commutes' := DFunLike.congr_fun v.2
  }
  have := Finite.of_injective toAlg (fun _ _ h => Subtype.ext (congrArg AlgHom.toRingHom h))
  exact Finite.of_equiv _ (spOverEquiv a f)

variable [IsLocalRing S]

public lemma finite_over_hom (f : R →+* S) (X : Over (Spec (.of R)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] :
    Finite (spOver f ⟶ X) := by
  have := QuasiCompact.compactSpace_of_compactSpace X.hom
  let U := X.left.affineCover.finiteSubcover
  let Y i := Over.mk (U.f i ≫ X.hom)
  have hf (i) : Finite (spOver f ⟶ Y i) :=
    let hu : LocallyOfFiniteType (U.f i ≫ X.hom) := inferInstance
    finiteSpec f _ hu
  let toX i : Y i ⟶ X := Over.homMk (U.f i)
  refine Finite.of_surjective
    (fun z : Σ i, spOver f ⟶ Y i => z.2 ≫ toX z.1) (fun u => ?_)
  obtain ⟨i,y,hy⟩ := U.exists_eq (u.left (IsLocalRing.closedPoint S))
  have h : Set.range u.left ⊆ Set.range (U.f i) := by
    rintro _ ⟨x,rfl⟩
    exact ((IsLocalRing.specializes_closedPoint x).map u.left.continuous).mem_open
      (U.f i).opensRange.isOpen ⟨y,hy⟩
  let z := IsOpenImmersion.lift (U.f i) u.left h
  have hz : z ≫ U.f i = u.left := IsOpenImmersion.lift_fac ..
  have hw : z ≫ U.f i ≫ X.hom = (spOver f).hom := by rw [←Category.assoc, hz, Over.w]
  refine ⟨⟨i, Over.homMk z hw⟩, ?_⟩
  ext1
  exact hz

public instance (G : GS R) [h : G.FiniteType] (f : R →+* S) :
    Finite (G.pt f) := by
  obtain ⟨m,h₁,h₂⟩ := h.exists_model
  have := finite_over_hom f m.obj
  exact Finite.of_equiv _ (m.equiv f).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
