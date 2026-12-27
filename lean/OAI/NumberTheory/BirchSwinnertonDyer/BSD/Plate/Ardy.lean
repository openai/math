module

public import OAI.NumberTheory.BirchSwinnertonDyer.Affine
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Full
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalLift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothIntegral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.EtaleTopology
import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Topology.Path

/-!
# Arithmetically invariant subsets
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry
open BSD Common Plate
open scoped Analytic

namespace BSD.Plate
open Sch

/-- Rings smooth over some field admitting a complex embedding. -/
inductive Ardy (R : Type) [CommRing R] : Prop
  | of_embedding {k : Type} [Field k] (σ : k →+* ℂ) (a : k →+* R) (ha : a.Smooth)

namespace Ardy

variable {k K : Type} [Field k] [Field K]
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

lemma mk [CharZero k] [Algebra.IsAlgebraic ℚ k] (a : k →+* R) (ha : a.Smooth) : Ardy R :=
  .of_embedding (IsAlgClosed.lift : k →ₐ[ℚ] ℂ).toRingHom a ha

lemma of_smooth (h : Ardy R) {f : R →+* S} (hf : f.Smooth) : Ardy S := by
  obtain ⟨σ,a,ha⟩ := h
  exact .of_embedding σ _ (ha.comp hf)

lemma of_etale (h : Ardy R) {f : R →+* S} (hf : f.Etale) : Ardy S :=
  h.of_smooth hf.smooth_ET

lemma isJacobsonRing (h : Ardy R) : IsJacobsonRing R := by
  obtain ⟨σ,a,ha⟩ := h
  exact ha.finiteType_ET.isJacobsonRing

lemma isReduced (h : Ardy R) : _root_.IsReduced R := by
  obtain ⟨σ,a,ha⟩ := h
  have : Smooth (spMap a) := (HasRingHomProperty.Spec_iff (φ := CommRingCat.ofHom a)).mpr ha
  exact (affine_isReduced_iff (.of R)).mp (SmoothIntegral.reduced (spMap a))

lemma eq_of_points (h : Ardy R) {r s : R} (e : ∀ x : R →+* ℂ, x r = x s) : r = s := by
  have := h.isReduced
  have := h.isJacobsonRing
  obtain ⟨σ,a,ha⟩ := h
  have hm : r - s ∈ nilradical R := by
    rw [nilradical, Ideal.radical_eq_jacobson, Ideal.jacobson, Ideal.mem_sInf]
    rintro p ⟨-,hp⟩
    obtain ⟨x,-,rfl⟩ := ha.finiteType_ET.point_maximal hp σ
    rw [RingHom.mem_ker, map_sub,e,sub_self]
  rw [nilradical_eq_zero] at hm
  exact sub_eq_zero.mp hm

lemma hom_ext (h : Ardy R) {f g : S →+* R} (e : ∀ x : R →+* ℂ, x.comp f = x.comp g) : f = g :=
  DFunLike.ext _ _ fun s => h.eq_of_points fun x => DFunLike.congr_fun (e x) s

lemma etale_bijective (h : Ardy R) {f : R →+* S} (hf : f.Etale)
    (he : Function.Bijective (webMap f)) : Function.Bijective f := by
  obtain ⟨σ,a,ha⟩ := h
  exact hf.bijective_of_points ha.finiteType_ET σ he

lemma triple_of_ker {x y : R →+* ℂ} (h : RingHom.ker x = RingHom.ker y) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (r : R →+* Ω) (σ τ : Ω →+* ℂ),
      σ.comp r = x ∧ τ.comp r = y := by
  let p := RingHom.ker x
  have : p.IsPrime := RingHom.ker_isPrime x
  let Ω := AlgebraicClosure p.ResidueField
  let r := (algebraMap p.ResidueField Ω).comp (algebraMap R p.ResidueField)
  have H (z : R →+* ℂ) (hz : p = RingHom.ker z) : ∃ σ : Ω →+* ℂ, σ.comp r = z := by
    let g := Ideal.ResidueField.lift p z hz.le
      (fun _ hx => isUnit_iff_ne_zero.mpr (fun he => hx (hz.ge he)))
    let := g.toAlgebra
    let σ : Ω →ₐ[p.ResidueField] ℂ := IsAlgClosed.lift
    exact ⟨σ.toRingHom, DFunLike.ext _ _ fun t =>
      (σ.commutes _).trans (Ideal.ResidueField.lift_algebraMap p z _ _ t)⟩
  obtain ⟨σ,hσ⟩ := H x rfl
  obtain ⟨τ,hτ⟩ := H y h
  exact ⟨_,_,inferInstance,r,σ,τ,hσ,hτ⟩

private lemma clopen_path {X : Type} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    {U : Set X} (h : ∀ x y, Path x y → (x ∈ U ↔ y ∈ U)) : IsClopen U :=
  ⟨isOpen_compl_iff.mp (isOpen_iff_forall_mem_open.mpr fun x hx =>
    ⟨pathComponent x, fun _ ⟨γ⟩ h' => hx ((h x _ γ).mpr h'), .pathComponent x,
      mem_pathComponent_self x⟩),
   isOpen_iff_forall_mem_open.mpr fun x hx =>
    ⟨pathComponent x, fun _ ⟨γ⟩ => (h x _ γ).mp hx, .pathComponent x, mem_pathComponent_self x⟩⟩

section

variable (X : Sch k) [LocallyOfFiniteType X.scheme.hom]

private lemma closed_lift {σ : k →+* ℂ} {U : Set (X.bc σ).scheme.left} (hu : IsClosed U)
    {p : X.scheme.left} (hp : IsClosed ({p} : Set X.scheme.left))
    (h : p ∈ X.bcProj σ '' U) :
    ∃ x : (X.bc σ).pt (.id ℂ), (X.bc σ).support x ∈ U ∧ X.support (f := σ) x = p := by
  have : LocallyOfFiniteType (X.bc σ).scheme.hom :=
    MorphismProperty.of_isPullback (X.isPullback_bc σ) inferInstance
  have := LocallyOfFiniteType.jacobsonSpace (X.bc σ).scheme.hom
  have ne : (U ∩ X.bcProj σ ⁻¹' {p}).Nonempty :=
    let ⟨_,hy,e⟩ := h
    ⟨_,hy,e⟩
  rw [← closure_inter_closedPoints (hu.inter (hp.preimage (X.bcProj σ).continuous)),
    closure_nonempty_iff, ← range_support] at ne
  obtain ⟨_,⟨hx,e⟩,x,rfl⟩ := ne
  exact ⟨x,hx,(support_bc _ _ _).symm.trans e⟩

/-- Arithmetic clopen descent for all embeddings at once. -/
lemma clopen_support (σ₀ : k →+* ℂ)
    (P : ∀ σ : k →+* ℂ, Set (X.pt σ)) (hp : ∀ σ, IsClopen (P σ))
    (hs : ∀ σ τ x y, X.support x = X.support y → x ∈ P σ → y ∈ P τ) :
    ∃ U : Set X.scheme.left, IsClopen U ∧ ∀ σ x, X.support x ∈ U ↔ x ∈ P σ := by
  have get (σ : k →+* ℂ) :
      ∃ U : Set (X.bc σ).scheme.left, IsClopen U ∧ ∀ x : (X.bc σ).pt (.id ℂ),
        (X.bc σ).support x ∈ U ↔ x ∈ P σ := by
    have : LocallyOfFiniteType (X.bc σ).scheme.hom :=
      MorphismProperty.of_isPullback (X.isPullback_bc σ) inferInstance
    obtain ⟨V,hv,e⟩ := (X.bc σ).exists_clopen (.id ℂ) (hp σ)
    exact ⟨_,⟨hv,V.opens.2⟩,fun x => (V.contains_local x).symm.trans (e x)⟩
  choose U hu e using get
  have op (σ : k →+* ℂ) : IsOpenMap (X.bcProj σ) := by
    have : UniversallyOpen (X.bcProj σ) :=
      MorphismProperty.of_isPullback (X.isPullback_bc σ).flip inferInstance
    exact (X.bcProj σ).isOpenMap
  have := LocallyOfFiniteType.jacobsonSpace X.scheme.hom
  have dense : Dense (closedPoints X.scheme.left) := by
    rw [dense_iff_closure_eq]
    simpa using (closure_inter_closedPoints (X := X.scheme.left) isClosed_univ)
  let V := ⋃ σ, X.bcProj σ '' (U σ)
  let W := ⋃ σ, X.bcProj σ '' (U σ)ᶜ
  have hV : IsOpen V := isOpen_iUnion fun σ => op σ _ (hu σ).isOpen
  have hW : IsOpen W := isOpen_iUnion fun σ => op σ _ (hu σ).compl.isOpen
  have eq : Vᶜ = W := by
    ext p
    constructor
    · intro hn
      have : Surjective (X.bcProj σ₀) := (X.fpqc_bcProj (ff_field σ₀)).1.1
      obtain ⟨y,rfl⟩ := (X.bcProj σ₀).surjective p
      exact Set.mem_iUnion.mpr ⟨σ₀,y,fun hy => hn (Set.mem_iUnion.mpr ⟨σ₀,y,hy,rfl⟩),rfl⟩
    · intro hw hv
      obtain ⟨q,⟨qv,qw⟩,qc⟩ := dense.inter_open_nonempty _ (hV.inter hW) ⟨p,hv,hw⟩
      obtain ⟨σ,hσ⟩ := Set.mem_iUnion.mp qv
      obtain ⟨τ,hτ⟩ := Set.mem_iUnion.mp qw
      obtain ⟨x,hx,ex⟩ := closed_lift X (hu σ).isClosed qc hσ
      obtain ⟨y,hy,ey⟩ := closed_lift X (hu τ).compl.isClosed qc hτ
      exact hy ((e τ y).mpr (hs σ τ x y (ex.trans ey.symm) ((e σ x).mp hx)))
  refine ⟨V,⟨isOpen_compl_iff.mp (by rw [eq]; exact hW),hV⟩, fun σ x => ?_⟩
  constructor
  · intro hv
    by_contra hn
    exact (eq.ge (Set.mem_iUnion.mpr ⟨σ,_,(e σ x).not.mpr hn,support_bc _ _ _⟩)) hv
  · exact fun hx => Set.mem_iUnion.mpr ⟨σ,_,(e σ x).mpr hx,support_bc _ _ _⟩

end

/-- Predicate invariant under both motion and arithmetic transport. -/
structure Invariant (P : (R →+* ℂ) → Prop) : Prop where
  path : ∀ {x y}, Path x y → P x → P y
  gal : ∀ {Ω : Type} [Field Ω] [IsAlgClosed Ω] (r : R →+* Ω) (σ τ : Ω →+* ℂ),
    P (σ.comp r) → P (τ.comp r)

variable {P : (R →+* ℂ) → Prop}

lemma Invariant.ker (hp : Invariant P) {x y : R →+* ℂ} (e : RingHom.ker x = RingHom.ker y) :
    P x → P y := by
  obtain ⟨_,_,_,r,σ,τ,rfl,rfl⟩ := triple_of_ker e
  exact hp.gal r σ τ

/-- Invariant predicates are given by idempotents. -/
theorem clopen (h : Ardy R) (hp : Invariant P) :
    ∃ e : R, IsIdempotentElem e ∧ ∀ x : R →+* ℂ, P x ↔ x e ≠ 0 := by
  obtain ⟨σ₀,a,ha⟩ := h
  rename_i k _
  let U (σ : k →+* ℂ) : Set ((spec a).pt σ) := {x | P x.1}
  have := (smooth_spec_hom a).mpr ha
  have cl (σ) : IsClopen (U σ) := by
    have := (spec a).locallyPathConnected_pt σ
    exact clopen_path fun x y γ =>
      let p := γ.map (continuous_spec_ringHom a σ)
      ⟨hp.path p,hp.path p.symm⟩
  obtain ⟨V,hv,ev⟩ := clopen_support (spec a) σ₀ U cl fun σ τ x y e =>
    hp.ker (by rw [← spec_support_ker x, ← spec_support_ker y,e])
  obtain ⟨e,he,eq⟩ := PrimeSpectrum.exists_idempotent_basicOpen_eq_of_isClopen
    (hv.preimage (specModelHomeo a).continuous)
  refine ⟨e,he, fun x => ?_⟩
  let y : (spec a).pt (x.comp a) := ⟨x,rfl⟩
  rw [show P x ↔ _ from (ev _ y).symm,
    ← (specModelHomeo a).apply_symm_apply ((spec a).support y), ← Set.mem_preimage, eq]
  change e ∉ _ ↔ _
  rw [spec_support_ker]
  rfl

/-- Isolate the locus by an étale quotient ring. -/
theorem restrict (h : Ardy R) (hp : Invariant P) :
    ∃ (S : Type) (_ : CommRing S) (f : R →+* S),
      f.IsEtCover ∧ Function.Surjective f ∧
      ∀ x, P x ↔ ∃ y : S →+* ℂ, y.comp f = x := by
  obtain ⟨e,he,eq⟩ := h.clopen hp
  refine ⟨_,_,algebraMap R (Localization.Away e), .of_loc he,
    IsLocalization.Away.algebraMap_surjective_of_isIdempotentElem e he, fun x => ?_⟩
  rw [eq]
  constructor
  · intro hx
    exact ⟨IsLocalization.Away.lift e (isUnit_iff_ne_zero.mpr hx),
      DFunLike.ext _ _ (IsLocalization.Away.lift_eq e (isUnit_iff_ne_zero.mpr hx))⟩
  · rintro ⟨y,rfl⟩
    exact ((IsLocalization.Away.algebraMap_isUnit e).map y).ne_zero

lemma refine_at (h : Ardy R) (hp : Invariant P) {x : R →+* ℂ} (hx : P x) :
    ∃ (S : Type) (_ : CommRing S) (f : R →+* S) (y : S →+* ℂ),
      f.IsEtCover ∧ y.comp f = x ∧ ∀ z : S →+* ℂ, P (z.comp f) := by
  obtain ⟨_,_,f,hf,-,e⟩ := h.restrict hp
  obtain ⟨y,hy⟩ := (e x).mp hx
  exact ⟨_,_,f,y,hf,hy,fun z => (e _).mpr ⟨z,rfl⟩⟩

lemma everywhere [IsDomain R] (h : Ardy R) (hp : Invariant P) {x : R →+* ℂ} (hx : P x) :
    ∀ y, P y := by
  obtain ⟨e,he,eq⟩ := h.clopen hp
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp he with rfl|rfl
  · exact ((eq x).mp hx (map_zero x)).elim
  · exact fun y => (eq y).mpr (by simp)

lemma nonempty [Nontrivial R] (h : Ardy R) : Nonempty (R →+* ℂ) := by
  obtain ⟨σ,a,ha⟩ := h
  obtain ⟨_,hp⟩ := Ideal.exists_maximal R
  obtain ⟨x,-⟩ := ha.finiteType_ET.point_maximal hp σ
  exact ⟨x⟩

end Ardy
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
