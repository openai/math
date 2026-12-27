module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Marker
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalLift

/-!
Recognition of restriction of scalars on smooth tests, using marked atlases,
for restriction along a finite free extension.

Suppose the restriction of X (smooth) is represented by Y (smooth) on
smooth tests. We want this on all tests. The restriction of a finite disjoint
union U of affine opens of X is smooth affine, so maps into Y. Moreover
the fibred product of Y with this restriction over the would-be restriction
of X is smooth: it is open in Y times the restriction of a finite constant
scheme of markers. Thus points with a marker lifting to U have a unique
lift to Y. Now localize to this situation by adding a marker and shrinking
(an fpqc cover).
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry

namespace BSD.Common.Sch

open Weil

variable {R A S T : Type} [CommRing R] [CommRing A] [Algebra R A]
    [CommRing S] [CommRing T] {Y Z : Sch R} {X : Sch A}

local notation "η" => algebraMap R A

variable [Module.Free R A] [Module.Finite R A]

namespace Recognition

variable {I : Type} [Finite I] (P : I → X.OpenSub)

local instance flag_hasRes : (flag A I).HasRes R :=
  affine_hasRes _

private abbrev L (R A : Type) [CommRing R] [CommRing A] [Algebra R A]
    [Module.Free R A] [Module.Finite R A] (I : Type) [Finite I] :=
  (flag A I).res R

private def pairs (v : Z.bc η ⟶ X) :
    (Z.prod (L R A I)).bc η ⟶ X.prod (flag A I) :=
  prodLift ((prodFst _ _).bc η ≫ v) ((prodSnd _ _).bc η ≫ (flag A I).resEval R)

private abbrev locus (v : Z.bc η ⟶ X) : (Z.prod (L R A I)).OpenSub :=
  (flagged P).resLocus (pairs v)

private lemma pairs_app (v : Z.bc η ⟶ X) {f : R →+* S} (z : (Z.prod (L R A I)).pt f) :
    resApp (pairs v) z = (resApp v z.1, z.2) :=
  Prod.ext (resApp_comp ..) ((resApp_comp ((flag A I).resEval R) (prodSnd _ _) z).trans (resApp_eval _))

private lemma locus_contains (v : Z.bc η ⟶ X) {f : R →+* S} (z : (Z.prod (L R A I)).pt f) :
    (locus P v).contains z ↔ (flagged P).contains (resApp v z.1, z.2) := by
  rw [locus, OpenSub.resLocus_contains, pairs_app]

private abbrev baseMap (v : Z.bc η ⟶ X) : (locus P v).obj ⟶ Z :=
  (locus P v).ι ≫ prodFst _ _

private instance (v : Z.bc η ⟶ X) : Smooth (baseMap P v).scheme.left := by
  have : Smooth (prodFst Z (L R A I)).scheme.left :=
    prodFst_prop _ ((affine_res_props _).2.2 inferInstance)
  rw [baseMap, scheme_comp, Over.comp_left]
  infer_instance

private lemma cover (v : Z.bc η ⟶ X)
    (hc : ∀ x ∈ Set.range v.scheme.left, ∃ i, x ∈ (P i).opens) :
    FpqcEpi (baseMap P v) := by
  have h : Surjective (baseMap P v).scheme.left := by
    constructor
    intro x
    obtain ⟨K,_,f,z,rfl⟩ := exists_support_field x
    obtain ⟨y,hy⟩ := flagged_lift P (resApp v z) (by
      rintro _ ⟨t,rfl⟩
      rw [resApp, probe_app]
      exact hc _ ⟨_,rfl⟩)
    let d : (locus P v).obj.pt f := ⟨(z,y), (locus_contains ..).mpr hy⟩
    exact ⟨_,(support_app (baseMap P v) d).symm⟩
  exact @fpqcEpi_smooth _ _ _ _ (baseMap P v) h inferInstance

section

variable [(flagged P).obj.HasRes R]

private lemma via_locus (v : Z.bc η ⟶ X) :
    ∃ t : (locus P v).obj ⟶ (flagged P).obj.res R,
      ∀ {S} [CommRing S] {f : R →+* S} (d : (locus P v).obj.pt f),
        (t.app _ d).val = (resApp v d.val.1, d.val.2) :=
  ⟨resLift ((flagged P).resLocusMap (pairs v)),
    fun d => ((flagged P).resLocusMap_resApp _ d).trans (pairs_app ..)⟩

variable [Smooth Y.scheme.hom] {u : Y.bc (algebraMap R A) ⟶ X}

private lemma inverse
    [Smooth ((flagged P).obj.res R).scheme.hom]
    (h : ∀ T : Sch R, Smooth T.scheme.hom →
      Function.Bijective (fun a : T ⟶ Y => a.bc η ≫ u)) :
    ∃ g : (flagged P).obj.res R ⟶ Y, ∀ {S} [CommRing S] {f : R →+* S}
      (z : ((flagged P).obj.res R).pt f) (y : Y.pt f),
      resApp u y = z.val.1 ↔ y = g.app _ z := by
  obtain ⟨g,hg⟩ := (h _ inferInstance).surjective
    ((flagged P).obj.resEval R ≫ (flagged P).ι ≫ prodFst _ _)

  have hg' {S} [CommRing S] (f : R →+* S) (z) : resApp u (g.app f z) = z.val.1 := by
    rw [← resApp_comp]
    change g.bc η ≫ u = _ at hg
    rw [hg]
    exact congrArg Prod.fst (congrArg Subtype.val (resApp_eval z))
  obtain ⟨t,ht⟩ := via_locus P u
  have hm : Smooth (locus P u).obj.scheme.hom := by
    rw [← Over.w (baseMap P u).scheme]; infer_instance
  have e : baseMap P u = t ≫ g := by
    apply (h _ hm).injective
    apply hom_ext_res
    intro S _ f d
    rw [resApp_comp, resApp_comp]
    change _ = resApp u (g.app _ (t.app _ d))
    rw [hg',ht]
    rfl
  refine ⟨g, ?_⟩
  intro S _ f z y
  refine ⟨fun hy => ?_, fun h' => by rw [h', hg']⟩
  let d : (locus P u).obj.pt f :=
    ⟨(y,z.val.2), (locus_contains ..).mpr (by
      change (flagged P).contains (resApp u y, z.val.2)
      rw [hy]
      exact z.property)⟩
  have hd : t.app f d = z :=
    Subtype.ext ((ht d).trans (Prod.ext hy rfl))
  exact (show y = g.app f (t.app f d) from congr($(e).app _ d)).trans (congrArg _ hd)

end

variable [Smooth Y.scheme.hom] [Smooth X.scheme.hom] {u : Y.bc (algebraMap R A) ⟶ X}

private lemma exists_unique [Z.Aff]
    (h : ∀ T : Sch R, Smooth T.scheme.hom →
      Function.Bijective (fun a : T ⟶ Y => a.bc η ≫ u))
    (v : Z.bc η ⟶ X) :
    ∃! w : Z ⟶ Y, w.bc η ≫ u = v := by
  have := Aff.scheme (Z.bc η)
  obtain ⟨I,_,P,ha,hc⟩ := finite_affine_family (X := X)
    (isCompact_range v.scheme.left.continuous)
  have := flagged_aff P ha
  have : (flagged P).obj.HasRes R := affine_hasRes _
  have : Smooth ((flagged P).obj.res R).scheme.hom :=
    (affine_res_props _).2.2 inferInstance
  obtain ⟨g,hg⟩ := inverse P h
  obtain ⟨t,ht⟩ := via_locus P v
  let p := baseMap P v
  let s := t ≫ g
  have hp : FpqcEpi p := cover P v hc
  have hs {S} [CommRing S] (f : R →+* S) (d y) :
      resApp u y = resApp v (p.app f d) ↔ y = s.app f d := by
    have a := hg (t.app f d) y
    rw [ht] at a
    exact a
  obtain ⟨w,hw⟩ := FpqcEpi.desc hp s (by
    intro S _ f d d' hd
    rw [← hs, ← hd]
    exact (hs ..).mpr rfl)
  refine ⟨w, ?_, ?_⟩
  · have := FpqcEpi.epi (FpqcEpi.bc hp η)
    apply (cancel_epi (p.bc η)).mp
    apply hom_ext_res
    intro S _ f d
    rw [resApp_comp, resApp_comp, resApp_comp]
    exact (hs ..).mpr (congr($(hw).app f d))
  · intro w' hw'
    change w'.bc η ≫ u = v at hw'
    have := FpqcEpi.epi hp
    rw [← cancel_epi p, hw]
    ext S _ f d
    refine (hs ..).mp ?_
    change resApp u (w'.app _ _) = _
    rw [← resApp_comp, hw']

section
omit [Module.Free R A] [Module.Finite R A] [Smooth Y.scheme.hom] [Smooth X.scheme.hom]

private lemma resApp_ofPt {f : R →+* S} (u : Y.bc η ⟶ X) (y : Y.pt f) :
    resApp ((Y.ofPt y).bc η ≫ u) (specId f) = resApp u y := by
  rw [resApp_comp]
  exact congrArg _ (Y.map_id y)

private lemma spec_ext {f : R →+* S} {v w : (spec f).bc η ⟶ X}
    (h : resApp v (specId f) = resApp w (specId f)) : v = w := by
  apply hom_ext_res
  rintro T _ g ⟨i,hi⟩
  change resApp v ((spec f).map i hi (specId f)) = resApp w ((spec f).map i hi (specId f))
  rw [resApp_map, resApp_map, h]

end

public lemma resBijective
    (h : ∀ T : Sch R, Smooth T.scheme.hom →
      Function.Bijective (fun a : T ⟶ Y => a.bc η ≫ u)) :
    ResBijective u := by
  intro S _ f
  rw [Function.bijective_iff_existsUnique]
  intro x
  obtain ⟨v,hv⟩ := exists_resApp_spec x
  obtain ⟨w,hw,hw'⟩ := exists_unique h v
  change w.bc η ≫ u = v at hw
  refine ⟨w.app f (specId f), ?_, ?_⟩
  · change resApp u _ = _
    rw [← resApp_comp, hw, hv]
  · intro y hy
    have : Y.ofPt y = w := hw' _ (spec_ext (by rw [resApp_ofPt, hv]; exact hy))
    rw [← this]
    exact (Y.map_id y).symm

end Recognition

end BSD.Common.Sch

end OAI.NumberTheory.BirchSwinnertonDyer
