module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Affine
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PiRing
import Mathlib.RingTheory.Etale.Pi

/-!
# Marked atlases

For working even without the finite-subset affine-neighbourhood property,
we consider open subfunctors of X × Marker (Marker a finite constant scheme)
that are disjoint unions of charts.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry

namespace BSD.Common.Sch

variable {A S : Type} [CommRing A] [CommRing S]
    {X Y : Sch A} {a : A →+* S}

namespace OpenSub

lemma aff_iff_isAffineOpen (P : X.OpenSub) :
    P.obj.Aff ↔ IsAffineOpen P.opens := by
  rw [← P.opensRange_ι]
  exact (aff_iff_model P.obj.model).trans
    (IsAffine.iff_of_isIso P.ι.scheme.left.isoOpensRange.hom)

lemma aff_iSup_disjoint {I : Type*} [Finite I] (P : I → X.OpenSub)
    (ha : ∀ i, (P i).obj.Aff)
    (hd : ∀ {K} [Field K] {f : A →+* K} (x : X.pt f) (i j),
      (P i).contains x → (P j).contains x → i = j) :
    (⨆ i, P i).obj.Aff := by
  rw [aff_iff_isAffineOpen, opens_iSup]
  refine IsAffineOpen.iSup_of_disjoint (fun i => (aff_iff_isAffineOpen _).mp (ha i)) ?_
  intro i j h
  refine disjoint_iff_inf_le.mpr ?_
  intro x hx
  obtain ⟨K,_,f,x,rfl⟩ := exists_support_field x
  exact (h (hd x i j ((contains_local ..).mpr hx.1) ((contains_local ..).mpr hx.2))).elim

end OpenSub

lemma open_immersion_of_section {X Y : Scheme.{0}} (s : X ⟶ Y) (p : Y ⟶ X)
    [Etale p] (w : s ≫ p = 𝟙 X) : IsOpenImmersion s := by
  have : MorphismProperty.HasOfPostcompProperty (@IsOpenImmersion.{0}) (@Etale) := by
    rw [MorphismProperty.hasOfPostcompProperty_iff_le_diagonal]
    intro X Y f hf
    rw [MorphismProperty.diagonal_iff]
    infer_instance
  exact MorphismProperty.of_postcomp _ (W' := @Etale) s p inferInstance (by rw [w]; infer_instance)

lemma lift_artinian [IsArtinianRing S] (u : X ⟶ Y) (y : Y.pt a)
    (h : ∀ {T} [CommRing T] [IsLocalRing T] (i : S →+* T),
      ∃ x, u.app (i.comp a) x = Y.map i rfl y) :
    ∃ x, u.app a x = y := by
  let F (p : PrimeSpectrum S) := Localization.AtPrime p.asIdeal
  let e : S ≃+* ∀ p, F p := (PrimeSpectrum.toPiLocalizationEquiv S).toRingEquiv
  let b := e.toRingHom
  let c := e.symm.toRingHom
  have he : c.comp b = RingHom.id S := RingHom.ext fun _ => e.symm_apply_apply _
  let i p := (Pi.evalRingHom F p).comp b
  let f p := (i p).comp a
  choose x hx using fun p => h (i p)
  obtain ⟨x',hx'⟩ := (X.ptPi_bijective f).surjective x
  have hb : b.comp a = RingHom.pi f := rfl
  have hc : c.comp (RingHom.pi f) = a := by rw [← hb, ← RingHom.comp_assoc, he]; rfl
  have hu : u.app _ x' = Y.map b hb y := by
    apply (Y.ptPi_bijective f).injective
    funext p
    change Y.map _ _ _ = Y.map _ _ _
    rw [← u.naturality, map_map]
    exact (congrArg (u.app (f p)) (congrFun hx' p)).trans (hx p)
  refine ⟨X.map c hc x', ?_⟩
  rw [u.naturality, hu]
  exact (Y.map_map_eq he y).trans (Y.map_id y)

/-- Scheme of markers. -/
abbrev flag (A : Type) [CommRing A] (I : Type) := spec (algebraMap A (I → A))

instance (I : Type) [Finite I] : Etale (flag A I).scheme.hom :=
  (prop_model_iff (@Etale) _ (specModel _)).mpr <|
    HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr inferInstance)

instance (I : Type) : (flag A I).Aff := by unfold flag; infer_instance

variable {I : Type}

@[instance_reducible]
def flagPt (a : A →+* S) (i : I) : (flag A I).pt a :=
  ⟨a.comp (Pi.evalRingHom _ i), rfl⟩

lemma flagPt_injective [Nontrivial S] : Function.Injective (flagPt (I := I) a) := by
  classical
  intro i j h
  by_contra h'
  have h'' := DFunLike.congr_fun (congrArg Subtype.val h) (Pi.single i 1)
  change a ((Pi.single i 1 : I → A) i) = a ((Pi.single i 1 : I → A) j) at h''
  rw [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm h'), map_one, map_zero] at h''
  exact one_ne_zero h''

@[instance_reducible]
def flagMark (X : Sch A) (i : I) : X ⟶ X.prod (flag A I) where
  app a x := (x, flagPt a i)
  naturality := by
    intro S T _ _ a b i h x
    subst b
    rfl

variable [Finite I]

instance (i : I) : IsOpenImmersion (flagMark X i).scheme.left := by
  let p := prodFst X (flag A I)
  have : Etale p.scheme.left := prodFst_prop _ inferInstance
  apply open_immersion_of_section _ p.scheme.left
  have : flagMark X i ≫ p = 𝟙 X := rfl
  rw [← CategoryTheory.Over.comp_left, ← scheme_comp, this, scheme_id]
  rfl

variable (P : I → X.OpenSub)

abbrev flagMap (i : I) := (P i).ι ≫ flagMark X i

instance (i : I) : IsOpenImmersion (flagMap P i).scheme.left := by
  rw [flagMap, scheme_comp, CategoryTheory.Over.comp_left]
  infer_instance

/-- Open in X × Marker made from a family of opens. -/
def flagged : (X.prod (flag A I)).OpenSub :=
  ⨆ i, OpenSub.ofHom (flagMap P i)

lemma flagged_aff (h : ∀ i, (P i).obj.Aff) : (flagged P).obj.Aff := by
  refine OpenSub.aff_iSup_disjoint _ (fun i => Aff.of_iso
    (OpenSub.isoOfHom (flagMap P i)).symm) ?_
  intro K _ f x i j hi hj
  obtain ⟨y,rfl⟩ := hi
  obtain ⟨z,hz⟩ := hj
  exact flagPt_injective (a := f) (congrArg Prod.snd hz.symm)

lemma flagged_contains (i : I) (x : X.pt a) (hx : (P i).contains x) :
    (flagged P).contains (x,flagPt a i) :=
  OpenSub.contains_mono (le_iSup _ i) ⟨⟨x,hx⟩,rfl⟩

lemma flagged_lift [IsArtinianRing S] (x : X.pt a)
    (h : ∀ z ∈ Set.range (X.probe x), ∃ i, z ∈ (P i).opens) :
    ∃ y : (flag A I).pt a, (flagged P).contains (x,y) := by
  let u := (flagged P).ι ≫ prodFst _ _
  obtain ⟨⟨⟨x',y⟩,hy⟩, e⟩ := lift_artinian u x (by
    intro T _ _ f
    let t := X.map (g := f.comp a) f rfl x
    obtain ⟨i,hi⟩ := h (X.support t) (by
      unfold t support; rw [probe_map]; exact ⟨_,rfl⟩)
    exact ⟨⟨_,flagged_contains P i t (((P i).contains_local t).mpr hi)⟩, rfl⟩)
  change x' = x at e
  subst x'
  exact ⟨y,hy⟩

lemma finite_affine_family {s : Set X.scheme.left} (hs : IsCompact s) :
    ∃ (I : Type) (_ : Finite I) (P : I → X.OpenSub), (∀ i, (P i).obj.Aff) ∧
      ∀ z ∈ s, ∃ i, z ∈ (P i).opens := by
  have h (z : X.scheme.left) : ∃ P : X.OpenSub, P.obj.Aff ∧ z ∈ P.opens := by
    obtain ⟨W,ha,hz,-⟩ := exists_isAffineOpen_mem_and_subset
      (show z ∈ (⊤ : X.scheme.left.Opens) from True.intro)
    exact ⟨OpenSub.ofOpens W, by rw [OpenSub.aff_iff_isAffineOpen, OpenSub.opens_ofOpens]; exact ha,
      by rw [OpenSub.opens_ofOpens]; exact hz⟩
  choose Q ha hc using h
  obtain ⟨t, ht⟩ := hs.elim_finite_subcover (fun z => (Q z).opens)
    (fun z => (Q z).opens.isOpen) (fun z _ => Set.mem_iUnion.mpr ⟨z,hc z⟩)
  refine ⟨t, inferInstance, fun i => Q i, fun i => ha i, ?_⟩
  intro z hz
  obtain ⟨j,hj,hz⟩ := Set.mem_iUnion₂.mp (ht hz)
  exact ⟨⟨j,hj⟩,hz⟩

private lemma etale_prod : Etale (prodFst X (flag A I)).scheme.left :=
  prodFst_prop _ inferInstance

instance flag_prod_lfp [LocallyOfFinitePresentation X.scheme.hom] :
    LocallyOfFinitePresentation (X.prod (flag A I)).scheme.hom := by
  have := etale_prod (X := X) (I := I)
  rw [← Over.w (prodFst X (flag A I)).scheme]
  infer_instance

instance flag_prod_smooth [Smooth X.scheme.hom] :
    Smooth (X.prod (flag A I)).scheme.hom := by
  have := etale_prod (X := X) (I := I)
  rw [← Over.w (prodFst X (flag A I)).scheme]
  infer_instance

section

variable {R : Type} [CommRing R] [Algebra R A] [Module.Free R A] [Module.Finite R A]

open Weil

lemma res_quasiCompact [X.HasRes R] [LocallyOfFinitePresentation X.scheme.hom]
    (h : QuasiCompact X.scheme.hom) : QuasiCompact (X.res R).scheme.hom := by
  have := (quasiCompact_iff_compactSpace _).mp h
  obtain ⟨I,_,P,ha,hc⟩ := finite_affine_family (X := X) isCompact_univ
  have := flagged_aff P ha
  have : (flagged P).obj.HasRes R := affine_hasRes _
  let U := (flagged P).obj
  let u : U.res R ⟶ X.res R := {
    app := fun _ z => z.val.1
    naturality := fun _ _ _ => rfl }
  have hu : Function.Surjective u.scheme.left := by
    intro z
    obtain ⟨K,_,f,x,rfl⟩ := exists_support_field z
    obtain ⟨y,hy⟩ := flagged_lift (a := BC.left A f) P x (fun z _ => hc z True.intro)
    let t : (U.res R).pt f := ⟨(x,y),hy⟩
    exact ⟨_,(support_app u t).symm⟩
  have : (U.res R).Aff := (affine_res_props _).1
  have := Aff.scheme (U.res R)
  rw [quasiCompact_iff_compactSpace]
  exact hu.compactSpace u.scheme.left.continuous

end

end BSD.Common.Sch

end OAI.NumberTheory.BirchSwinnertonDyer
