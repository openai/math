module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.Place
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.FibTop
import OAI.NumberTheory.Transcendence.Geo.Smooth.PD
import Mathlib.RingTheory.Flat.TorsionFree

/-! Smooth vertical points. -/

@[expose] public section
noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Neron

open IsLocalRing


section
open RingHom

variable {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing S]
  {f : R →+* S} [IsLocalHom f]

/-- As in RingHom.fiber in Geo.Smooth.RegularSmooth. -/
lemma regular_fiber [IsLocalRing R] (h : f.FormallySmooth) (ft : f.EssFiniteType) :
    IsRegularLocalRing (S ⧸ (maximalIdeal R).map f) := by
  have : IsLocalRing (S ⧸ (maximalIdeal R).map f) :=
    quotient_of_ne_top _ (ne_top_of_le_ne_top (maximalIdeal.isMaximal S).ne_top (map_maximalIdeal_le f))
  let g : ResidueField R →+* S ⧸ (maximalIdeal R).map f := Ideal.quotientMap _ f Ideal.le_comap_map
  obtain ⟨x,hx⟩ := h.exists_chart ft
  have hg : g.FormallySmooth := (hx.baseQuotient _).formallySmooth
  exact hg.isRegularLocalRing (EssFiniteType.of_comp (residue R)
    (ft.comp (FiniteType.of_surjective (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective).essFiniteType))

lemma prime_uniformizer [IsDomain R] [IsDiscreteValuationRing R]
    (h : f.FormallySmooth) (ft : f.EssFiniteType)
    {π : R} (hπ : maximalIdeal R = Ideal.span {π}) : Prime (f π) := by
  have hn : π ≠ 0 := by
    intro he
    exact IsDiscreteValuationRing.not_isField R
      (isField_iff_maximalIdeal_eq.mpr (by rw [hπ,he]; simp))
  let := f.toAlgebra
  have : IsLocalHom (algebraMap R S) := ‹IsLocalHom f›
  have : Algebra.FormallySmooth R S := h
  have : Algebra.EssFiniteType R S := ft
  have := Algebra.FormallySmooth.flat_of_local R S
  have hi : f π ≠ 0 := (map_ne_zero_iff f (FaithfulSMul.algebraMap_injective R S)).mpr hn
  have := regular_fiber h ft
  have := (Ideal.Quotient.isDomain_iff_prime _).mp
    (IsRegularLocalRing.isDomain (S ⧸ (maximalIdeal R).map f))
  rwa [hπ, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_prime hi] at this

end


variable {B : Base} {X : SFT B.X} [Smooth X.π]

variable {v : B.V} {x : X.X}

lemma os_prime (h : X.π x = v.x) : Prime (overOs h).par := by
  have aux (y : B.X) (e : X.π x = y) :
      (X.π.mapOs' x y e).FormallySmooth ∧ (X.π.mapOs' x y e).EssFiniteType := by
    subst y
    exact ⟨(X.π.smoothAt x).formal, (X.π.smoothAt x).fpAt.essFiniteType⟩
  have h' : (overOs h).hom.FormallySmooth ∧ (overOs h).hom.EssFiniteType := by
    rw [show (overOs h).hom = X.π.mapOs' x v.x h from hom_os X.π x _]
    exact aux _ h
  exact prime_uniformizer h'.1 h'.2 v.span_uniformizer.symm

lemma regularOs (x : X.X) : IsRegularLocalRing (X.X.Os x) :=
  ((X.π ≫ B.π).smoothAt x).isRegularLocalRing

scoped instance (x : X.X) : IsDomain (X.X.Os x) :=
  ((X.π ≫ B.π).smoothAt x).isDomain

scoped instance (x : X.X) : UniqueFactorizationMonoid (X.X.Os x) := by
  have := regularOs x
  exact IsRegularLocalRing.uniqueFactorizationMonoid _

lemma FibTop.span (t : FibTop X.π x) (h : X.π x = v.x) :
    maximalIdeal _ = Ideal.span {(overOs h).par} := by
  let P := Ideal.span {(overOs h).par}
  have : P.IsPrime := (Ideal.span_singleton_prime (os_prime h).ne_zero).mpr (os_prime h)
  let f := algebraMap (X.X.Os x) (Localization.AtPrime P)
  let z := mv f rfl (osPt x)
  have b : Over v ((osBase x).map f) := by
    apply ((overOs h).map_or_horiz f).resolve_right
    rw [(overOs h).horiz_map_iff]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ P _).mpr
      (Ideal.subset_span rfl)
  have e : loc z = x := by
    apply t ((loc_osPt x).ge.trans (loc_le_mv f rfl (osPt x)))
    rw [base_loc,h]; exact b
  have eq : z.val.evalOs' x e = f := Scheme.pt.evalOs'_ptOs_map ..
  have ez : z.val.support = x := e
  have hz : IsLocalHom (z.val.evalOs' x ez) := inferInstance
  have : IsLocalHom f := eq ▸ hz
  ext y
  exact ((isUnit_map_iff f _).symm.not).trans
    (IsLocalization.AtPrime.to_map_mem_maximal_iff _ P _)

lemma FibTop.dvr (t : FibTop X.π x) (h : X.π x = v.x) :
    IsDiscreteValuationRing (X.X.Os x) := by
  have := regularOs x
  have nf : ¬ IsField (X.X.Os x) := by
    rw [isField_iff_maximalIdeal_eq,t.span h,Ideal.span_singleton_eq_bot]
    exact (os_prime h).ne_zero
  exact ((IsDiscreteValuationRing.TFAE _ nf).out 5 1).mp
    (show (maximalIdeal (X.X.Os x)).IsPrincipal from ⟨⟨_, t.span h⟩⟩)

section products

variable {S : Scheme.{0}} (T U : SFT S)

scoped instance [Smooth U.π] : Smooth (SFT.fst T U).hom := by
  let : MorphismProperty.IsStableUnderBaseChangeAlong (@Smooth.{0}) T.π :=
    ⟨fun square h => MorphismProperty.IsStableUnderBaseChange.of_isPullback square h⟩
  exact MorphismProperty.pullback_fst _ _ inferInstance

scoped instance [Smooth T.π] : Smooth (SFT.snd T U).hom := by
  let : MorphismProperty.IsStableUnderBaseChangeAlong (@Smooth.{0}) U.π :=
    ⟨fun square h => MorphismProperty.IsStableUnderBaseChange.of_isPullback square h⟩
  exact MorphismProperty.pullback_snd _ _ inferInstance

-- cf. Geo.PD.Smooth
scoped instance [Smooth T.π] [Smooth U.π] : Smooth (T.prod U).π :=
  inferInstanceAs (Smooth ((SFT.fst T U).hom ≫ T.π))

end products
end OAI.AlgebraicGeometry.FunctionFieldBSD.Neron
