module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalLift
public import Mathlib.Topology.IsLocalHomeomorph
public import OAI.NumberTheory.BirchSwinnertonDyer.EtCover
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.SpecTopology
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.GeoCharts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.HomTopology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.NilPullback
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.EtaleTopology

/-!
# Affine analytification helpers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry
open BSD Common Plate
open scoped Analytic

variable {k K : Type} [Field k] [Field K]
variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
open Sch

namespace BSD.Common.Sch

lemma prop_spec_hom (P : MorphismProperty Scheme.{0}) [P.RespectsIso] (a : R →+* S) :
    P (spec a).scheme.hom ↔ P (spMap a) := by
  rw [← P.cancel_left_of_respectsIso ((spec a).probe (specId a)), probe_over]

lemma isAffineHom_spec_hom (a : R →+* S) : IsAffineHom (spec a).scheme.hom :=
  (prop_spec_hom (@IsAffineHom) a).mpr inferInstance

lemma isSeparated_spec_hom (a : R →+* S) : IsSeparated (spec a).scheme.hom :=
  (prop_spec_hom (@IsSeparated) a).mpr inferInstance

lemma smooth_spec_hom (a : R →+* S) : Smooth (spec a).scheme.hom ↔ a.Smooth :=
  (prop_spec_hom (@Smooth) a).trans (HasRingHomProperty.Spec_iff (φ := CommRingCat.ofHom a))

/-- Canonical homeomorphism for the underlying affine scheme. -/
def specModelHomeo (a : R →+* S) : PrimeSpectrum S ≃ₜ (spec a).scheme.left :=
  ((spec a).probe (specId a)).homeomorph

lemma spec_support_ker {a : R →+* S} {σ : R →+* k} (x : (spec a).pt σ) :
    ((specModelHomeo a).symm ((spec a).support x)).asIdeal = RingHom.ker x.1 := by
  rw [support, show (spec a).probe x = _ from probe_map x.1 x.2 (specId a), Scheme.Hom.comp_apply]
  rw [show ((spec a).probe (specId a)) _ = _ from (rfl : (specModelHomeo a) _ = _),
    Homeomorph.symm_apply_apply]
  change Ideal.comap x.1 (IsLocalRing.maximalIdeal k) = _
  rw [IsLocalRing.maximalIdeal_eq_bot]
  rfl

/-- Forget to pointwise topology. -/
lemma continuous_spec_ringHom (a : R →+* S) (σ : R →+* ℂ) :
    Continuous (fun x : (spec a).pt σ => x.1) :=
  continuous_ringHom_iff.mpr (continuous_spec_iff.mp continuous_id)

/-- Relative affine points as a fiber. -/
def specFiberHomeo (a : R →+* S) (σ : R →+* ℂ) :
    (spec a).pt σ ≃ₜ webMap a ⁻¹' {σ} where
  toFun x := ⟨x.1,x.2⟩
  invFun x := ⟨x.1,x.2⟩
  continuous_toFun := (continuous_spec_ringHom a σ).subtype_mk _
  continuous_invFun := continuous_spec_iff.mpr (continuous_ringHom_iff.mp continuous_subtype_val)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Absolute affine points. -/
def specAbsHomeo (R : Type) [CommRing R] :
    (spec (algebraMap ℤ R)).pt (algebraMap ℤ ℂ) ≃ₜ (R →+* ℂ) where
  toFun x := x.1
  invFun x := ⟨x,Subsingleton.elim _ _⟩
  continuous_toFun := continuous_spec_ringHom ..
  continuous_invFun := continuous_spec_iff.mpr (fun _ => continuous_eval_ringHom _)
  left_inv _ := rfl
  right_inv _ := rfl

end BSD.Common.Sch

lemma BSD.Common.Sch.isIso_specMap_iff {a : R →+* S} {b : R →+* T} {f : S →+* T}
    (h : f.comp a = b) : IsIso (specMap f h) ↔ Function.Bijective f := by
  rw [← isIso_scheme_iff]
  exact (prop_specMap (.isomorphisms _) h).trans
    ((isIso_iff_of_reflects_iso (CommRingCat.ofHom f).op Scheme.Spec).trans
      ((isIso_op_iff _).trans (ConcreteCategory.isIso_iff_bijective _)))

lemma BSD.Common.Sch.etale_specMap_iff {a : R →+* S} {b : R →+* T} {f : S →+* T}
    (h : f.comp a = b) : Etale (specMap f h).scheme.left ↔ f.Etale :=
  (prop_specMap (@Etale) h).trans (HasRingHomProperty.Spec_iff (φ := CommRingCat.ofHom f))

lemma RingHom.Etale.isLocalHomeomorph {f : R →+* S} (hf : f.Etale) :
    IsLocalHomeomorph (webMap f) := by
  let u : spec (algebraMap ℤ S) ⟶ spec (algebraMap ℤ R) := specMap f (Subsingleton.elim _ _)
  have : AlgebraicGeometry.Etale u.scheme.left := (etale_specMap_iff _).mpr hf
  exact (specAbsHomeo R).isLocalHomeomorph.comp
    ((u.isLocalHomeomorph_app _).comp (specAbsHomeo S).symm.isLocalHomeomorph)

lemma BSD.Common.Sch.lft_spec_hom (a : R →+* S) :
    LocallyOfFiniteType (spec a).scheme.hom ↔ a.FiniteType :=
  (prop_spec_hom (@LocallyOfFiniteType) a).trans (HasRingHomProperty.Spec_iff (φ := CommRingCat.ofHom a))

lemma RingHom.Etale.bijective_of_points [IsAlgClosed K] {f : R →+* S} (hf : f.Etale)
    {a : k →+* R} (ha : a.FiniteType) (σ : k →+* K)
    (h : Function.Bijective fun x : S →+* K => x.comp f) :
    Function.Bijective f := by
  let u : spec (f.comp a) ⟶ spec a := specMap f rfl
  have : AlgebraicGeometry.Etale u.scheme.left := (etale_specMap_iff _).mpr hf
  have := (lft_spec_hom a).mpr ha
  refine (isIso_specMap_iff _).mp (u.isIso_of_etale_bijective (σ := σ) ⟨?_, ?_⟩)
  · intro x y e
    exact Subtype.ext (h.1 (congrArg Subtype.val e))
  · intro y
    obtain ⟨x,hx⟩ := h.2 y.1
    exact ⟨⟨x,(congrArg (·.comp a) hx).trans y.2⟩,Subtype.ext hx⟩

lemma RingHom.FiniteType.point_maximal [IsAlgClosed K] {a : k →+* R} (ha : a.FiniteType)
    {p : Ideal R} (hp : p.IsMaximal) (σ : k →+* K) :
    ∃ x : R →+* K, x.comp a = σ ∧ RingHom.ker x = p := by
  algebraize [a,σ]
  let := Ideal.Quotient.field p
  have := finite_of_finite_type_of_isJacobsonRing k (R ⧸ p)
  let j : (R ⧸ p) →ₐ[k] K := IsAlgClosed.lift
  refine ⟨j.toRingHom.comp (Ideal.Quotient.mk p), DFunLike.ext _ _ j.commutes, ?_⟩
  rw [RingHom.ker_comp_of_injective _ j.toRingHom.injective, Ideal.mk_ker]

lemma RingHom.Etale.smooth_ET {f : R →+* S} (hf : f.Etale) : f.Smooth := by
  algebraize [f]
  exact inferInstanceAs (Algebra.Smooth R S)

lemma RingHom.Smooth.finiteType_ET {f : R →+* S} (hf : f.Smooth) : f.FiniteType := by
  algebraize [f]
  exact inferInstanceAs (Algebra.FiniteType R S)

/-- Spectrum point determined by a field-valued point. -/
def RingHom.specPointET (x : R →+* K) : PrimeSpectrum R :=
  ⟨RingHom.ker x, RingHom.ker_isPrime _⟩

lemma RingHom.FiniteType.lift_point_iff [IsAlgClosed K] {f : R →+* S} (hf : f.FiniteType)
    (x : R →+* K) :
    (∃ y : S →+* K, y.comp f = x) ↔ x.specPointET ∈ Set.range (PrimeSpectrum.comap f) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨y,rfl⟩; exact ⟨y.specPointET,rfl⟩
  rintro ⟨p,hp⟩
  let u : spec f ⟶ spec (.id R) := specMap f rfl
  have : LocallyOfFiniteType u.scheme.left := (prop_specMap (@LocallyOfFiniteType) _).mpr
    ((HasRingHomProperty.Spec_iff (φ := CommRingCat.ofHom f)).mpr hf)
  let x' : (spec (.id R)).pt x := ⟨x,rfl⟩
  have : x' ∈ Set.range (u.app x) := by
    rw [range_app_ac]
    refine ⟨(spec f).probe (specId f) p, ?_⟩
    rw [← Scheme.Hom.comp_apply, probe_specMap, Scheme.Hom.comp_apply]
    symm; apply ((specModelHomeo (.id R)).symm_apply_eq).mp
    apply PrimeSpectrum.ext
    exact (spec_support_ker x').trans (congrArg PrimeSpectrum.asIdeal hp.symm)
  obtain ⟨y,_⟩ := this
  exact ⟨_, y.2⟩

lemma RingHom.FaithfullyFlat.lift_point [IsAlgClosed K] {f : R →+* S} (hf : f.FaithfullyFlat)
    (ht : f.FiniteType) (x : R →+* K) : ∃ y : S →+* K, y.comp f = x :=
  (ht.lift_point_iff x).mpr
    ((RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp hf).2 _)

lemma RingHom.Smooth.open_range_spec {f : R →+* S} (hf : f.Smooth) :
    IsOpen (Set.range (PrimeSpectrum.comap f)) :=
  have : AlgebraicGeometry.Smooth (spMap f) :=
    (HasRingHomProperty.Spec_iff (φ := CommRingCat.ofHom f)).mpr hf
  (spMap f).isOpenMap.isOpen_range

lemma RingHom.FiniteType.univ_of_points [IsAlgClosed K] {a : k →+* R} (ha : a.FiniteType)
    (σ : k →+* K) {U : Set (PrimeSpectrum R)} (hu : IsOpen U)
    (h : ∀ x : R →+* K, x.comp a = σ → x.specPointET ∈ U) : U = Set.univ := by
  have := ha.isJacobsonRing
  rw [← Set.compl_empty_iff, ← closure_inter_closedPoints hu.isClosed_compl, closure_empty_iff]
  apply Set.eq_empty_of_forall_notMem
  rintro p ⟨hp,hcl⟩
  obtain ⟨x,hx,r⟩ := ha.point_maximal (p.isClosed_singleton_iff_isMaximal.mp hcl) σ
  obtain rfl : x.specPointET = p := PrimeSpectrum.ext r
  exact hp (h x hx)

lemma RingHom.Smooth.faithfullyFlat_points [IsAlgClosed K] {a : k →+* R} (ha : a.FiniteType)
    (σ : k →+* K) {f : R →+* S} (hf : f.Smooth)
    (h : ∀ x : R →+* K, x.comp a = σ → ∃ y : S →+* K, y.comp f = x) :
    f.FaithfullyFlat := by
  rw [RingHom.FaithfullyFlat.iff_flat_and_comap_surjective, ← Set.range_eq_univ]
  exact ⟨hf.flat, ha.univ_of_points σ hf.open_range_spec
    fun x hx => (hf.finiteType_ET.lift_point_iff _).mp (h x hx)⟩

lemma RingHom.specPointET_comp (x : R →+* k) (σ : k →+* K) :
    (σ.comp x).specPointET = x.specPointET :=
  PrimeSpectrum.ext (RingHom.ker_comp_of_injective x σ.injective)

lemma RingHom.exists_finite_etale_cover [IsAlgClosed K] {a : k →+* R} (ha : a.FiniteType)
    (σ : k →+* K) {L : Type} [Field L] (τ : K →+* L)
    {I : Type} {A : I → Type} [∀ i, CommRing (A i)]
    (f : ∀ i, R →+* A i) (hf : ∀ i, (f i).Etale)
    (h : ∀ x : R →+* K, x.comp a = σ → ∃ i, ∃ y : A i →+* L, y.comp (f i) = τ.comp x) :
    ∃ J : Finset I, (RingHom.pi (fun i : J => f i)).FaithfullyFlat := by
  let U i := Set.range (PrimeSpectrum.comap (f i))
  have op (i : I) : IsOpen (U i) := (hf i).smooth_ET.open_range_spec
  have eq : ⋃ i, U i = Set.univ := by
    apply ha.univ_of_points σ (isOpen_iUnion op)
    intro x hx
    obtain ⟨i,y,e⟩ := h x hx
    rw [← x.specPointET_comp τ, ← e]
    exact Set.mem_iUnion.mpr ⟨i,y.specPointET,rfl⟩
  obtain ⟨J,hJ⟩ := isCompact_univ.elim_finite_subcover U op eq.ge
  refine ⟨J, RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mpr
    ⟨(etale_pi_cover (f := fun i : J => f i) (fun i => hf i)).smooth_ET.flat, fun p => ?_⟩⟩
  obtain ⟨i,hi,q,rfl⟩ := Set.mem_iUnion₂.mp (hJ (Set.mem_univ p))
  exact ⟨PrimeSpectrum.comap (Pi.evalRingHom (fun i : J => A i) ⟨i,hi⟩) q,rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer
