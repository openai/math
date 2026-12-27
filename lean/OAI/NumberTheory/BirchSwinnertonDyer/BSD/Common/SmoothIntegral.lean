module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Bridge
import Mathlib.RingTheory.Smooth.IntegralClosure
import Mathlib.RingTheory.Etale.Field

/-!
# Integrality for smooth connected schemes

Over a noetherian UFD (e.g., a field or DVR), a smooth connected scheme is integral;
the stalks are integrally closed domains.

Strategy: cover by connected affine charts étale over polynomial rings (hence over integrally
closed domains). For such an étale algebra A/R, A embeds into the ring of the generic fiber,
a finite étale algebra over a field. As integral closure commutes with smooth base change
(mathlib), A is relatively integrally closed in it. Thus idempotents already come from A:
the generic fiber is connected, hence its ring is a field, so A is an integrally closed domain.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

namespace SmoothIntegral

open Polynomial in
lemma integral_idempotent [Algebra R S] {x : S} (h : IsIdempotentElem x) :
    _root_.IsIntegral R x :=
  ⟨X * (X-C 1), monic_X.mul (monic_X_sub_C _), by simp [mul_sub, h.eq]⟩

open PrimeSpectrum in
lemma field_of_normalization [ConnectedSpace (PrimeSpectrum R)] [Algebra R S]
    [_root_.IsReduced S] [IsArtinianRing S]
    (inj : Function.Injective (algebraMap R S))
    (sur : ∀ x : S, _root_.IsIntegral R x → ∃ a, algebraMap R S a = x) :
    IsField S := by
  have : Nontrivial R := nonempty_iff_nontrivial.mp inferInstance
  have : Nontrivial S := inj.nontrivial
  rw [← subsingleton_iff_isField_of_isReduced]
  constructor
  intro p q
  obtain ⟨e,id,h⟩ := PrimeSpectrum.isClopen_iff.mp (isClopen_discrete {q})
  obtain ⟨a,rfl⟩ := sur _ (integral_idempotent id)
  have ia : IsIdempotentElem a := inj (by rw [map_mul]; exact id)
  have ha : IsClopen (basicOpen a : Set _) := PrimeSpectrum.isClopen_iff.mpr ⟨a,ia,rfl⟩
  have hp (r : PrimeSpectrum S) : comap (algebraMap R S) r ∈ basicOpen a ↔ r = q := by
    rw [← Set.mem_singleton_iff, h]; rfl
  exact (hp p).mp (show comap (algebraMap R S) p ∈ (basicOpen a : Set (PrimeSpectrum R)) by
    rw [ha.eq_univ ⟨_,(hp q).mpr rfl⟩]; trivial)

open scoped TensorProduct

section

variable [Algebra R S] (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]

lemma generic_inj [Module.Flat R S] :
    Function.Injective (algebraMap S (S ⊗[R] K)) := by
  convert! (Module.Flat.lTensor_preserves_injective_linearMap (Algebra.linearMap R K)
    (IsFractionRing.injective R K)).comp (TensorProduct.rid R S).symm.injective using 1
  ext x
  simp [Algebra.TensorProduct.algebraMap_apply]

lemma generic_normal [IsIntegrallyClosed R] [Algebra.Smooth R S]
    (x : S ⊗[R] K) (h : _root_.IsIntegral S x) :
    ∃ a, algebraMap S (S ⊗[R] K) a = x := by
  obtain ⟨z,hz⟩ := TensorProduct.toIntegralClosure_bijective_of_smooth (R := R)
    (S := S) (B := K) |>.2 ⟨x,h⟩
  rw [show x = (TensorProduct.toIntegralClosure R S K z).val from congrArg Subtype.val hz.symm]
  clear hz
  induction z with
  | add z w hz hw =>
    obtain ⟨a,ha⟩ := hz
    obtain ⟨b,hb⟩ := hw
    exact ⟨a+b,by rw [map_add,map_add,ha,hb]; rfl⟩
  | tmul a b =>
    obtain ⟨r,hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp b.2
    refine ⟨r • a,?_⟩
    change (r • a) ⊗ₜ[R] 1 = a ⊗ₜ[R] b.val
    rw [TensorProduct.smul_tmul, Algebra.smul_def, mul_one, hr]

lemma generic_field [IsIntegrallyClosed R] [ConnectedSpace (PrimeSpectrum S)] [Algebra.Etale R S] :
    IsField (S ⊗[R] K) := by
  let : Algebra K (S ⊗[R] K) := Algebra.TensorProduct.rightAlgebra
  have : Algebra.Etale K (S ⊗[R] K) :=
    Algebra.Etale.of_equiv (A := K ⊗[R] S)
      { (Algebra.TensorProduct.comm R K S).toRingEquiv with commutes' := fun _ => rfl }
  have := Algebra.FormallyUnramified.isReduced_of_field K (S ⊗[R] K)
  have := Algebra.FormallyUnramified.finite_of_free K (S ⊗[R] K)
  have := IsArtinianRing.of_finite K (S ⊗[R] K)
  exact field_of_normalization (generic_inj K) (generic_normal K)

end

lemma normal_sub [Algebra R S] (hf : IsField S) (inj : Function.Injective (algebraMap R S))
    (sur : ∀ x : S, _root_.IsIntegral R x → ∃ a, algebraMap R S a = x) :
    IsDomain R ∧ IsIntegrallyClosed R := by
  let := hf.toField
  have : IsDomain R := inj.isDomain _
  let f : FractionRing R →ₐ[R] S :=
    IsFractionRing.liftAlgHom (g := Algebra.ofId R S) inj
  refine ⟨this, (isIntegrallyClosed_iff (FractionRing R)).mpr ?_⟩
  intro x h
  obtain ⟨a,ha⟩ := sur _ (h.map f)
  exact ⟨a,f.injective ((f.commutes a).trans ha)⟩

lemma etale_normal (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
    [IsDomain R] [IsIntegrallyClosed R] [Algebra.Etale R S] [ConnectedSpace (PrimeSpectrum S)] :
    IsDomain S ∧ IsIntegrallyClosed S :=
  normal_sub (generic_field (R := R) (FractionRing R)) (generic_inj _) (generic_normal _)

open TopologicalSpace Set in
lemma clopen_component {X : Type*} [TopologicalSpace X] [NoetherianSpace X] (x : X) :
    IsClopen (connectedComponent x) := by
  let F := {s ∈ irreducibleComponents X | s ⊆ (connectedComponent x)ᶜ}
  have hF : F.Finite := NoetherianSpace.finite_irreducibleComponents.sep _
  have h : (connectedComponent x)ᶜ = ⋃ s ∈ F, s := by
    refine Subset.antisymm (fun y hy => ?_) (iUnion₂_subset (fun _ h => h.2))
    obtain ⟨s,hs,hys⟩ : y ∈ ⋃₀ irreducibleComponents X := by
      rw [sUnion_irreducibleComponents]; trivial
    refine mem_biUnion (show s ∈ F from ⟨hs,?_⟩) hys
    intro z hz hzx
    apply hy
    rw [connectedComponent_eq hzx]
    exact hs.1.2.isPreconnected.subset_connectedComponent hz hys
  refine ⟨isClosed_connectedComponent, isClosed_compl_iff.mp ?_⟩
  rw [h]
  exact hF.isClosed_biUnion (fun s hs => isClosed_of_mem_irreducibleComponents s hs.1)

open PrimeSpectrum in
lemma exists_connected_away [IsNoetherianRing R] (x : PrimeSpectrum R) :
    ∃ r : R, x ∈ basicOpen r ∧ ConnectedSpace (PrimeSpectrum (Localization.Away r)) := by
  obtain ⟨r,-,e⟩ := PrimeSpectrum.isClopen_iff.mp (clopen_component x)
  refine ⟨r, (show x ∈ (basicOpen r : Set (PrimeSpectrum R)) from
    e ▸ mem_connectedComponent), ?_⟩
  have h : Topology.IsEmbedding (comap (algebraMap R (Localization.Away r))) :=
    (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r)))).isOpenEmbedding.isEmbedding
  rw [h.toHomeomorph.connectedSpace_iff, ← isConnected_iff_connectedSpace,
    localization_away_comap_range _ r, ← e]
  exact isConnected_connectedComponent

/-- Covered at x by the spectrum of a normal domain. -/
def NormalChart {X : Scheme.{0}} (x : X) : Prop :=
  ∃ (A : Type) (_ : CommRing A) (i : Spec (.of A) ⟶ X),
    IsOpenImmersion i ∧ x ∈ Set.range i ∧ IsDomain A ∧ IsIntegrallyClosed A

lemma NormalChart.of_open {X Y : Scheme.{0}} (i : X ⟶ Y) [IsOpenImmersion i] {x : X}
    (hx : NormalChart x) : NormalChart (i x) := by
  obtain ⟨_,_,j,_,⟨p,rfl⟩,h⟩ := hx
  exact ⟨_,_,j ≫ i,inferInstance,⟨p,rfl⟩,h⟩

lemma etale_chart (R : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Algebra R S] [Algebra.Etale R S] [IsNoetherianRing S] (x : Spec (.of S)) :
    NormalChart x := by
  obtain ⟨s,hx,_⟩ := exists_connected_away (R := S) x
  exact ⟨Localization.Away s,_,Spec.map (CommRingCat.ofHom (algebraMap S _)),inferInstance,
    (PrimeSpectrum.localization_away_comap_range (Localization.Away s) s).symm ▸ hx,
    etale_normal R _⟩

variable [IsDomain R] [IsNoetherianRing R] [UniqueFactorizationMonoid R]

lemma spec_chart [Algebra R S] [Algebra.Smooth R S] (x : Spec (.of S)) :
    NormalChart x := by
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing R S
  obtain ⟨s,hx,n,_,_,_⟩ := Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial
    (R := R) (S := S) (p := (show PrimeSpectrum S from x).asIdeal)
  obtain ⟨y,rfl⟩ : x ∈ Set.range (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away s)))) :=
    (PrimeSpectrum.localization_away_comap_range (Localization.Away s) s).symm ▸ hx
  apply NormalChart.of_open
  exact etale_chart (MvPolynomial (Fin n) R) y

lemma spec_chart' {A : CommRingCat.{0}} (f : Spec A ⟶ Spec (.of R)) (h : Smooth f) (x : Spec A) :
    NormalChart x := by
  obtain ⟨a,rfl⟩ := Spec.map_surjective f
  have h := (HasRingHomProperty.Spec_iff (P := @Smooth) (φ := a)).mp inferInstance
  algebraize [a.hom]
  exact spec_chart (R := R) x

variable {X : Scheme.{0}}

lemma normalChart (f : X ⟶ Spec (.of R)) [Smooth f] (x : X) : NormalChart x := by
  obtain ⟨i,y,rfl⟩ := X.affineCover.exists_eq x
  have h : Smooth (X.affineCover.f i ≫ f) := by infer_instance
  exact .of_open _ (spec_chart' (X.affineCover.f i ≫ f) h y)

open Set in
lemma irr_local {Z : Type*} [TopologicalSpace Z] [PreconnectedSpace Z]
    (h : ∀ x : Z, ∃ v, x ∈ v ∧ IsOpen v ∧ IsPreirreducible v) :
    PreirreducibleSpace Z := by
  have dense (u : Set Z) (hu : IsOpen u) (hn : u.Nonempty) : closure u = univ := by
    refine IsClopen.eq_univ ⟨isClosed_closure, isOpen_iff_forall_mem_open.mpr ?_⟩
      (hn.mono subset_closure)
    intro x hx
    obtain ⟨v,hxv,hv,hvv⟩ := h x
    refine ⟨v, ?_, hv,hxv⟩
    intro y hy
    rw [mem_closure_iff]
    intro w hw hyw
    obtain ⟨z,-,hz⟩ := hvv w u hw hu ⟨y,hy,hyw⟩ (mem_closure_iff.mp hx v hv hxv)
    exact ⟨z,hz⟩
  constructor
  rintro u v hu hv ⟨x,-,hx⟩ ⟨y,-,hy⟩
  obtain ⟨z,hz⟩ := mem_closure_iff.mp (show x ∈ closure v by rw [dense v hv ⟨y,hy⟩]; trivial)
    u hu hx
  exact ⟨z,trivial,hz⟩

variable (f : X ⟶ Spec (.of R)) [Smooth f]
include f

lemma irr [PreconnectedSpace X] : PreirreducibleSpace X := by
  refine irr_local (fun x => ?_)
  obtain ⟨A,_,i,_,hx,hA,-⟩ := normalChart f x
  have : AlgebraicGeometry.IsIntegral (Spec (.of A)) := (affine_isIntegral_iff _).mpr hA
  exact ⟨_,hx,i.isOpenEmbedding.isOpen_range,Set.image_univ ▸
    PreirreducibleSpace.isPreirreducible_univ.image i i.continuous.continuousOn⟩

set_option backward.isDefEq.respectTransparency false in
lemma normal_stalk (x : X) :
    IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x) := by
  obtain ⟨A,_,i,_,⟨p,rfl⟩,_,_⟩ := normalChart f x
  let e : X.presheaf.stalk (i p) ≃+* Localization.AtPrime (show PrimeSpectrum A from p).asIdeal :=
    (asIso (i.stalkMap p) ≪≫ Spec.stalkIso _ p).commRingCatIsoToRingEquiv
  have := isIntegrallyClosed_of_isLocalization
    (Localization.AtPrime (show PrimeSpectrum A from p).asIdeal) _
    (show PrimeSpectrum A from p).asIdeal.primeCompl_le_nonZeroDivisors
  exact ⟨e.injective.isDomain _, .of_equiv e.symm⟩

lemma reduced : AlgebraicGeometry.IsReduced X :=
  letI (x : X) := (normal_stalk f x).1
  isReduced_of_isReduced_stalk X

lemma integral [ConnectedSpace X] : AlgebraicGeometry.IsIntegral X :=
  letI := reduced f
  letI := irr f
  letI : IrreducibleSpace X := ⟨inferInstance⟩
  isIntegral_of_irreducibleSpace_of_isReduced X

end SmoothIntegral

namespace SmoothIntegral

lemma geomIntegral {X Y : Scheme.{0}} (f : X ⟶ Y) [Smooth f] [GeometricallyConnected f] :
    GeometricallyIntegral f := by
  constructor
  intro K _ y W fst snd h
  have : ConnectedSpace W := GeometricallyConnected.geometrically_connectedSpace _ _ _ h
  have : Smooth snd := MorphismProperty.of_isPullback h inferInstance
  exact integral snd

lemma geomReduced {X Y : Scheme.{0}} (f : X ⟶ Y) [Smooth f] : GeometricallyReduced f := by
  constructor
  refine geometrically_iff_of_isClosedUnderIsomorphisms.mpr ?_
  intro K _ y
  exact reduced (pullback.snd f y)

end SmoothIntegral

namespace GS

lemma integral_of_smooth_conn [IsDomain R] [IsNoetherianRing R] [UniqueFactorizationMonoid R]
    (G : GS R) [G.IsSmooth] [G.GeomConnected] :
    AlgebraicGeometry.IsIntegral G.scheme.left :=
  letI := GeometricallyConnected.connectedSpace G.scheme.hom G.scheme.hom.isOpenMap
  SmoothIntegral.integral G.scheme.hom

lemma isAV_of_proper {K : Type} [Field K] (G : GS K) [G.IsSmooth] [G.GeomConnected]
    [IsProper G.scheme.hom] : G.IsAV :=
  ⟨G.model, (inferInstanceAs (Smooth G.scheme.hom)),
    (inferInstanceAs (IsProper G.scheme.hom)), SmoothIntegral.geomIntegral G.scheme.hom⟩

end GS
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
