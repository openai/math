module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SchematicImage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TranslateFlat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.ShortExact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AffineDescent

/-!
# The image theorem for group schemes
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]


variable {K : Type} [Field K]

namespace Sch.FpqcEpi

variable {X Y Z : Sch R}

lemma of_comp (u : X ⟶ Y) {v : Y ⟶ Z} (h : FpqcEpi (u ≫ v)) : FpqcEpi v := by
  intro S _ a z
  obtain ⟨_,_,i,hi,x,hx⟩ := h z
  exact ⟨_,_,i,hi,_,hx⟩

lemma sd {u : X ⟶ Y} (h : FpqcEpi u) : IsSchemeTheoreticallyDominant u.scheme.left := by
  obtain ⟨Z,q,i,_,_,rfl⟩ := exists_image u
  have : Mono i := (mono_scheme_iff _).mp inferInstance
  have : IsIso i.scheme.left := (isIso_scheme_iff _).mpr (isIso_of_mono (of_comp q h))
  rw [scheme_comp, Over.comp_left]; infer_instance

end Sch.FpqcEpi


lemma geomConnected_of_surj {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [Surjective f] [GeometricallyConnected (f ≫ g)] : GeometricallyConnected g := by
  constructor
  intro k _ z W p q h
  have : ConnectedSpace ↥(pullback f p) :=
    GeometricallyConnected.geometrically_connectedSpace _ _ _
      ((IsPullback.of_hasPullback f p).paste_vert h)
  exact (pullback.snd f p).surjective.connectedSpace (pullback.snd f p).continuous

namespace GS

section

variable {G H : GS R} (u : G ⟶ H)

lemma FpqcEpi.isIso_of_mono (h : FpqcEpi u) [Mono u] : IsIso u := by
  have : Mono u.space := (Sch.mono_scheme_iff _).mp ((mono_scheme_iff _).mpr inferInstance)
  exact (isIso_scheme_iff _).mp ((Sch.isIso_scheme_iff _).mpr
    (Sch.FpqcEpi.isIso_of_mono (u := u.space) h))

lemma GeomConnected.of_surj [G.GeomConnected] [Surjective u.scheme.left] :
    H.GeomConnected :=
  have : GeometricallyConnected (u.scheme.left ≫ H.scheme.hom) := by rw [Over.w]; infer_instance
  ⟨H.model, geomConnected_of_surj u.scheme.left _⟩

lemma FiniteType.of_surj [G.FiniteType] [H.LocallyFiniteType] [Surjective u.scheme.left] :
    H.FiniteType := by
  have := QuasiCompact.compactSpace_of_compactSpace G.scheme.hom
  have : QuasiCompact H.scheme.hom := HasAffineProperty.iff_of_isAffine.mpr
    (u.scheme.left.surjective.compactSpace u.scheme.left.continuous)
  exact ⟨H.model, inferInstanceAs (LocallyOfFiniteType H.scheme.hom), this⟩

end

variable {G H : GS K} (u : G ⟶ H)

lemma IsSmooth.of_sd [G.IsSmooth] [H.LocallyFiniteType]
    [IsSchemeTheoreticallyDominant u.scheme.left] [QuasiCompact u.scheme.left] : H.IsSmooth := by
  let a := algebraMap K (AlgebraicClosure K)
  have : IsSchemeTheoreticallyDominant (u.bc a).scheme.left := Sch.sd_bc u.space a
  have : QuasiCompact (u.bc a).scheme.left := prop_bc (@QuasiCompact) u inferInstance a
  have := SmoothIntegral.reduced (G.bc a).scheme.hom
  have := IsSchemeTheoreticallyDominant.isReduced (u.bc a).scheme.left
  have := (H.bc a).isSmooth_ac
  exact IsSmooth.of_bc H a

lemma IsAV.of_surj [G.IsAV] [H.IsSmooth] [Surjective u.scheme.left] : H.IsAV := by
  have := GeomConnected.of_surj u
  have := H.separated_field
  have : UniversallyClosed (u.scheme.left ≫ H.scheme.hom) := by rw [Over.w]; infer_instance
  have := UniversallyClosed.of_comp_surjective u.scheme.left H.scheme.hom
  have : IsProper H.scheme.hom := ⟨⟩
  exact H.isAV_of_proper


lemma FpqcExact.flat {B : GS K} {j : B ⟶ G} {q : G ⟶ H} (h : FpqcExact j q) :
    Flat q.scheme.left :=
  h.prop (@Flat) inferInstance

lemma FpqcExact.isSmooth {B : GS K} {j : B ⟶ G} {q : G ⟶ H} (h : FpqcExact j q)
    [G.FiniteType] [G.IsSmooth] [H.LocallyFiniteType] : H.IsSmooth :=
  have := q.quasiCompact
  have := Sch.FpqcEpi.sd (u := q.space) h.fpqcEpi
  IsSmooth.of_sd q

lemma fpqcExact_of_dom [G.FiniteType] [H.IsSmooth] [IsDominant u.scheme.left] :
    FpqcExact (kerι u) u := by
  obtain ⟨_,_⟩ := flat_surj_dom u
  exact FpqcExact.ker (Sch.fpqcEpi_flat u.space (.inl u.quasiCompact))

/-- A factorization exhibiting the scheme-theoretic image, with the first map
surjective in the fpqc topology. -/
structure ImageFactor {A : GS K} (q : G ⟶ A) (i : A ⟶ H) : Prop where
  fac : q ≫ i = u
  fpqcEpi : FpqcEpi q
  closed : IsClosedImmersion i.scheme.left

lemma LocallyFiniteType.of_closed [H.LocallyFiniteType] [IsClosedImmersion u.scheme.left] :
    G.LocallyFiniteType := by
  have : LocallyOfFiniteType G.scheme.hom := by rw [← Over.w u.scheme]; infer_instance
  exact ⟨G.model, this⟩

lemma exists_image [G.FiniteType] [G.IsSmooth] [H.LocallyFiniteType] :
    ∃ (A : GS K) (q : G ⟶ A) (i : A ⟶ H), ImageFactor u q i := by
  have := u.quasiCompact
  obtain ⟨A,q,i,_,hi,e⟩ := exists_schematic_image u
  have := LocallyFiniteType.of_closed i
  have := q.quasiCompact
  have := IsSmooth.of_sd q
  exact ⟨A,q,i,e,(fpqcExact_of_dom q).fpqcEpi,hi⟩

namespace ImageFactor

variable {u} {A : GS K} {q : G ⟶ A} {i : A ⟶ H} (h : ImageFactor u q i)
include h

lemma mono : Mono i :=
  have := h.closed
  (mono_scheme_iff _).mp inferInstance

lemma fpqcExact : FpqcExact (kerι u) q := by
  refine ⟨fun _ _ _ ↦ Subtype.ext, ?_, h.fpqcEpi⟩
  intro S _ f x
  rw [← ((mono_iff_app i).mp h.mono f).eq_iff, map_zero, ← GS.comp_app, h.fac]
  exact ⟨fun e ↦ ⟨⟨x,e⟩,rfl⟩, fun ⟨y,e⟩ ↦ by rw [← e]; exact y.prop⟩

lemma surjective : Surjective q.scheme.left := h.fpqcExact.surjective

lemma flat : Flat q.scheme.left := h.fpqcExact.flat

lemma geomConnected [G.GeomConnected] : A.GeomConnected :=
  have := h.surjective
  GeomConnected.of_surj q

variable [H.LocallyFiniteType]

lemma lft : A.LocallyFiniteType :=
  have := h.closed
  LocallyFiniteType.of_closed i


lemma finiteType [G.FiniteType] : A.FiniteType :=
  have := h.surjective
  have := h.lft
  FiniteType.of_surj q

lemma isSmooth [G.FiniteType] [G.IsSmooth] : A.IsSmooth :=
  have := h.lft
  h.fpqcExact.isSmooth

lemma isAV [G.IsAV] : A.IsAV :=
  have := h.isSmooth
  have := h.surjective
  IsAV.of_surj q

end ImageFactor

variable [G.FiniteType] [G.IsSmooth] [H.LocallyFiniteType]

lemma closedImmersion_of_mono [Mono u] : IsClosedImmersion u.scheme.left := by
  obtain ⟨A,q,i,h⟩ := exists_image u
  have : Mono (q ≫ i) := h.fac.symm ▸ ‹Mono u›
  have : Mono q := mono_of_mono q i
  have := (mono_scheme_iff q).mpr inferInstance
  have : IsIso q.scheme.left := (isIso_scheme_iff q).mpr (FpqcEpi.isIso_of_mono q h.fpqcEpi)
  have := h.closed
  rw [← h.fac, scheme_comp, Over.comp_left]
  infer_instance

lemma prop_of_ker (P : MorphismProperty Scheme.{0})
    [P.IsStableUnderBaseChange] [P.DescendsAlong fpqcMap]
    [P.IsStableUnderComposition] [IsZariskiLocalAtTarget P]
    (hc : (@IsClosedImmersion : MorphismProperty Scheme) ≤ P)
    (hk : P (ker u).scheme.hom) : P u.scheme.left := by
  obtain ⟨A,q,i,h⟩ := exists_image u
  rw [← h.fac, scheme_comp, Over.comp_left]
  exact P.comp_mem _ _ (h.fpqcExact.prop P hk) (hc _ _ _ h.closed)

lemma finite_of_ker (hk : IsFinite (ker u).scheme.hom) : IsFinite u.scheme.left :=
  prop_of_ker u (@IsFinite) (fun _ _ _ _ ↦ inferInstance) hk


lemma affineHom_of_ker (hk : IsAffineHom (ker u).scheme.hom) : IsAffineHom u.scheme.left :=
  prop_of_ker u (@IsAffineHom) (fun _ _ _ _ ↦ inferInstance) hk

lemma proper_of_ker (hk : IsProper (ker u).scheme.hom) : IsProper u.scheme.left :=
  prop_of_ker u (@IsProper) (fun _ _ _ _ ↦ inferInstance) hk

end GS

end BSD.Common

/-! ## Reduced closed subschemes -/

namespace BSD.Common

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]


variable {K : Type} [Field K]

open Scheme.IdealSheafData in
lemma reduced_vanishing {X : Scheme.{0}} (Z : TopologicalSpace.Closeds X) :
    AlgebraicGeometry.IsReduced (vanishingIdeal Z).subscheme := by
  rw [AlgebraicGeometry.IsReduced.iff_of_openCover _
    (vanishingIdeal Z).subschemeCover.openCover]
  intro V
  change X.affineOpens at V
  change AlgebraicGeometry.IsReduced (Spec (.of (_ ⧸ (vanishingIdeal Z).ideal V)))
  apply (affine_isReduced_iff _).mpr
  exact (Ideal.isRadical_iff_quotient_reduced _).mp (PrimeSpectrum.isRadical_vanishingIdeal _)


namespace Sch

variable {X Y Z : Sch R}

lemma closed_sub_of_scheme {W : Scheme.{0}} (i : W ⟶ X.scheme.left)
    [IsClosedImmersion i] [AlgebraicGeometry.IsReduced W] :
    ∃ (Y : Sch R) (j : Y ⟶ X), AlgebraicGeometry.IsReduced Y.scheme.left ∧
      IsClosedImmersion j.scheme.left ∧ Set.range j.scheme.left = Set.range i := by
  let T := Over.mk (i ≫ X.scheme.hom)
  let v : T ⟶ X.scheme := Over.homMk i rfl
  let Y := (toOver R).objPreimage T
  let e : Y.scheme ≅ T := (toOver R).objObjPreimageIso T
  let j : Y ⟶ X := (toOver R).preimage (e.hom ≫ v)
  let f : Y.scheme.left ⟶ W := e.hom.left
  have : IsIso f := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
  have hj : j.scheme.left = f ≫ i :=
    congrArg Over.Hom.left ((toOver R).map_preimage _)
  refine ⟨Y,j,isReduced_of_isOpenImmersion f,?_⟩
  rw [hj]
  exact ⟨inferInstance, f.surjective.range_comp i⟩

open Scheme.IdealSheafData in
lemma exists_reduced_closed (s : Set X.scheme.left) (hs : IsClosed s) :
    ∃ (Y : Sch R) (j : Y ⟶ X), AlgebraicGeometry.IsReduced Y.scheme.left ∧
      IsClosedImmersion j.scheme.left ∧ Set.range j.scheme.left = s := by
  have := reduced_vanishing ⟨s,hs⟩
  have h := closed_sub_of_scheme (vanishingIdeal ⟨s,hs⟩).subschemeι
  rw [range_subschemeι] at h
  exact h


lemma lift_closed_scheme {A B C : Scheme.{0}} (i : B ⟶ C) [IsClosedImmersion i]
    (f : A ⟶ C) [AlgebraicGeometry.IsReduced A]
    (h : Set.range f ⊆ Set.range i) : ∃ g, g ≫ i = f := by
  have : Surjective (pullback.snd i f) := ⟨fun a ↦ by
    obtain ⟨b,hb⟩ := h (Set.mem_range_self a)
    obtain ⟨_, -, ha⟩ := Scheme.Pullback.exists_preimage_pullback _ _ hb
    exact ⟨_,ha⟩⟩
  have := isIso_of_isClosedImmersion_of_surjective (pullback.snd i f)
  exact ⟨inv (pullback.snd i f) ≫ pullback.fst i f, by
    rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]⟩

lemma lift_closed (i : Y ⟶ Z) [IsClosedImmersion i.scheme.left]
    (u : X ⟶ Z) [AlgebraicGeometry.IsReduced X.scheme.left]
    (h : Set.range u.scheme.left ⊆ Set.range i.scheme.left) :
    ∃ v : X ⟶ Y, v ≫ i = u := by
  obtain ⟨g,hg⟩ := lift_closed_scheme _ _ h
  let v : X.scheme ⟶ Y.scheme := Over.homMk g
    (by rw [← Over.w i.scheme, ← Category.assoc, hg, Over.w])
  refine ⟨(toOver R).preimage v, (toOver R).map_injective ?_⟩
  rw [Functor.map_comp, Functor.map_preimage]
  ext1
  exact hg


lemma range_app_closed (i : Y ⟶ Z) [IsClosedImmersion i.scheme.left]
    {f : R →+* S} [_root_.IsReduced S] (x : Z.pt f) :
    x ∈ Set.range (i.app f) ↔ Set.range (Z.probe x) ⊆ Set.range i.scheme.left := by
  rw [i.mem_range_app]
  refine ⟨?_, lift_closed_scheme _ _⟩
  rintro ⟨p,h⟩
  rw [← h]
  exact Set.range_comp_subset_range p i.scheme.left

lemma range_app_field (i : Y ⟶ Z) [IsClosedImmersion i.scheme.left]
    {f : R →+* K} (x : Z.pt f) :
    x ∈ Set.range (i.app f) ↔ Z.support x ∈ Set.range i.scheme.left := by
  rw [range_app_closed]
  refine ⟨fun h ↦ h ⟨_, rfl⟩, fun h ↦ ?_⟩
  rintro _ ⟨z,rfl⟩
  rw [Subsingleton.elim z (IsLocalRing.closedPoint K)]
  exact h

lemma lift_closed_ac [IsAlgClosed K] {X Y Z : Sch K}
    (i : Y ⟶ Z) [IsClosedImmersion i.scheme.left]
    (u : X ⟶ Z) [LocallyOfFiniteType X.scheme.hom] [AlgebraicGeometry.IsReduced X.scheme.left]
    (h : ∀ x : X.pts K, u.onPts K x ∈ Set.range (i.onPts K)) :
    ∃ v : X ⟶ Y, v ≫ i = u := by
  apply lift_closed
  rw [Set.range_subset_iff]
  intro p
  have hp := dense_support (X := X) p
  refine closure_minimal ?_ (i.scheme.left.isClosedEmbedding.isClosed_range.preimage
    u.scheme.left.continuous) hp
  rintro _ ⟨x,rfl⟩
  rw [Set.mem_preimage, ← support_app]
  exact (range_app_field i _).mp (h x)

end Sch


section Perfect

variable [PerfectField K]

lemma geomReduced_perfect {X : Scheme.{0}} (f : X ⟶ Spec (.of K))
    [LocallyOfFiniteType f] [AlgebraicGeometry.IsReduced X] :
    GeometricallyReduced f := by
  have := LocallyOfFiniteType.isLocallyNoetherian f
  let U := f.smoothLocus
  have : Smooth (U.ι ≫ f) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique fun x _ ↦ x.prop
  have h := SmoothIntegral.geomReduced (U.ι ≫ f)
  have : IsDominant U.ι := by
    constructor
    change Dense (Set.range _)
    rw [U.range_ι]
    exact f.dense_smoothLocus_of_perfectField
  have := IsSchemeTheoreticallyDominant.of_isDominant U.ι
  constructor
  intro L _ y W p q he
  have : Flat p := MorphismProperty.of_isPullback he.flip inferInstance
  have : AlgebraicGeometry.IsReduced (pullback U.ι p) :=
    GeometricallyReduced.geometrically_isReduced _ _ _
      ((IsPullback.of_hasPullback U.ι p).paste_vert he)
  exact IsSchemeTheoreticallyDominant.isReduced (pullback.snd U.ι p)


lemma Sch.reduced_prod (X Y : Sch K) [LocallyOfFiniteType X.scheme.hom]
    [LocallyOfFiniteType Y.scheme.hom] [AlgebraicGeometry.IsReduced X.scheme.left]
    [AlgebraicGeometry.IsReduced Y.scheme.left] :
    AlgebraicGeometry.IsReduced (X.prod Y).scheme.left := by
  have : GeometricallyReduced (prodFst X Y).scheme.left :=
    prodFst_prop _ (geomReduced_perfect Y.scheme.hom)
  have : Flat (prodFst X Y).scheme.left := prodFst_prop _ inferInstance
  have := LocallyOfFiniteType.isLocallyNoetherian X.scheme.hom
  exact GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian (prodFst X Y).scheme.left

namespace GS

variable (G : GS K) [G.LocallyFiniteType]

lemma isSmooth_perfect [AlgebraicGeometry.IsReduced G.scheme.left] : G.IsSmooth :=
  have := geomReduced_perfect G.scheme.hom
  G.isSmooth_of_geomReduced


private lemma subgroup_aux (s : Set G.scheme.left) (hs : IsClosed s)
    (hz : G.space.support (0 : G.pts K) ∈ s)
    (hsub : ∀ {Y : Sch K} (i : Y ⟶ G.space)
      [IsClosedImmersion i.scheme.left]
      [AlgebraicGeometry.IsReduced (Y.prod Y).scheme.left]
      [LocallyOfFiniteType (Y.prod Y).scheme.hom],
      Set.range i.scheme.left = s → ∃ d, d ≫ i = Sch.cross i i ≫ G.diffHom) :
    ∃ (H : GS K) (i : H ⟶ G), H.IsSmooth ∧ IsClosedImmersion i.scheme.left ∧
      Set.range i.scheme.left = s := by
  obtain ⟨Y,i,_,_,rfl⟩ := Sch.exists_reduced_closed s hs
  obtain ⟨z,-⟩ := (Sch.range_app_field i _).mpr hz
  have : Mono i := (Sch.mono_scheme_iff _).mp inferInstance
  have : LocallyOfFiniteType Y.scheme.hom := by rw [← Over.w i.scheme]; infer_instance
  have : LocallyOfFiniteType (Y.prod Y).scheme.hom := by
    have : LocallyOfFiniteType (Sch.prodFst Y Y).scheme.left := Sch.prodFst_prop _ inferInstance
    rw [← Over.w (Sch.prodFst Y Y).scheme]
    infer_instance
  have := Y.reduced_prod Y
  obtain ⟨d,hd⟩ := hsub i rfl
  obtain ⟨H,j,e⟩ := of_subgroup_diff i ⟨z⟩ d hd
  cases e
  have : H.LocallyFiniteType := ⟨H.model, inferInstanceAs (LocallyOfFiniteType H.scheme.hom)⟩
  exact ⟨H,j,H.isSmooth_perfect,inferInstance,rfl⟩


lemma exists_reduction :
    ∃ (H : GS K) (i : H ⟶ G), H.IsSmooth ∧ IsClosedImmersion i.scheme.left ∧
      Surjective i.scheme.left := by
  obtain ⟨H,i,hs,hi,h⟩ := subgroup_aux G Set.univ isClosed_univ (Set.mem_univ _)
    (fun i _ _ _ h ↦ Sch.lift_closed _ _ (h.symm ▸ Set.subset_univ _))
  exact ⟨_,i,hs,hi,⟨Set.range_eq_univ.mp h⟩⟩

end GS

end Perfect

namespace GS

variable [IsAlgClosed K] (G : GS K) [G.LocallyFiniteType]

lemma exists_subgroup_ac (s : Set G.scheme.left) (hs : IsClosed s)
    (hz : G.space.support (0 : G.pts K) ∈ s)
    (hsub : ∀ x y : G.pts K, G.space.support x ∈ s → G.space.support y ∈ s →
      G.space.support (x - y) ∈ s) :
    ∃ (H : GS K) (i : H ⟶ G), H.IsSmooth ∧ IsClosedImmersion i.scheme.left ∧
      Set.range i.scheme.left = s := by
  refine subgroup_aux G s hs hz ?_
  rintro Y i _ _ _ rfl
  apply Sch.lift_closed_ac
  intro x
  exact (Sch.range_app_field i _).mpr (hsub (i.onPts K x.1) (i.onPts K x.2)
    ((Sch.range_app_field i _).mp ⟨x.1,rfl⟩) ((Sch.range_app_field i _).mp ⟨x.2,rfl⟩))


lemma exists_closure_ac (P : AddSubgroup (G.pts K)) :
    ∃ (H : GS K) (i : H ⟶ G), H.IsSmooth ∧ IsClosedImmersion i.scheme.left ∧
      Set.range i.scheme.left = closure (G.space.support '' (P : Set (G.pts K))) := by
  let s := closure (G.space.support '' (P : Set (G.pts K)))
  have hs : IsClosed s := isClosed_closure
  have h {x : G.pts K} (hx : x ∈ P) : G.space.support x ∈ s :=
    subset_closure ⟨_,hx,rfl⟩
  apply G.exists_subgroup_ac s hs (h P.zero_mem)
  have aux (z x : G.pts K) (hx : G.space.support x ∈ s)
      (H : ∀ y ∈ P, G.space.support (y+z) ∈ s) : G.space.support (x+z) ∈ s := by
    rw [← G.translate_scheme]
    refine closure_minimal ?_ (hs.preimage (G.translate z).scheme.left.continuous) hx
    rintro _ ⟨y,hy,rfl⟩
    rw [Set.mem_preimage, G.translate_scheme]
    exact H y hy
  intro x y hx hy
  have hy' : G.space.support (-y) ∈ s := by
    let n := (-(𝟙 G) : G ⟶ G).space
    change G.space.support (n.app _ y) ∈ s
    rw [Sch.support_app]
    refine closure_minimal ?_ (hs.preimage n.scheme.left.continuous) hy
    rintro _ ⟨z,hz,rfl⟩
    rw [Set.mem_preimage, ← Sch.support_app]
    exact h (P.neg_mem hz)
  rw [sub_eq_add_neg]
  refine aux _ _ hx (fun z hz ↦ ?_)
  rw [add_comm]
  exact aux _ _ hy' (fun w hw ↦ h (P.add_mem hw hz))

end GS

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
