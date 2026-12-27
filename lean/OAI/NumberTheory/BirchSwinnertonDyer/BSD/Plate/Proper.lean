module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeometryQP
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TranslateFlat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Image
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Connected
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProductTopology
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProperTopology

/-!
# Detecting properness on complex points
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common AlgebraicGeometry CategoryTheory Limits

namespace BSD.Plate

open scoped Analytic

namespace GeoOps

open Sch

variable {X Y : Sch ℂ}


lemma connected_open [LocallyOfFiniteType X.scheme.hom] [ConnectedSpace X.scheme.left]
    {s : Set X.scheme.left} (hs : IsOpen s) (ne : s.Nonempty)
    (h : IsClosed ((X.support : X.pt (.id ℂ) → _) ⁻¹' s)) : s = Set.univ := by
  have := X.connected_complex
  have eq := IsClopen.eq_univ ⟨h,hs.preimage (X.continuous_support _)⟩
    (DenseRange.exists_mem_open (f := X.support) dense_support hs ne)
  refine Set.eq_univ_of_forall fun p => ?_
  obtain ⟨x,hx⟩ := X.exists_support_specializes p
  exact hx.mem_open hs (eq.ge (Set.mem_univ x))

lemma stable_closed [LocallyOfFiniteType X.scheme.hom]
    {s : Set X.scheme.left} (hs : IsLocallyClosed s)
    (h : IsClosed ((X.support : X.pt (.id ℂ) → _) ⁻¹' s)) :
    StableUnderSpecialization s := by
  intro p q hpq hp
  obtain ⟨Y,j,_,_,r⟩ := exists_reduced_closed (closure {p}) isClosed_closure
  obtain ⟨z,hz⟩ : p ∈ Set.range j.scheme.left := by rw [r]; exact subset_closure rfl
  have : ConnectedSpace Y.scheme.left := by
    refine connectedSpace_iff_univ.mpr ⟨⟨z,trivial⟩,?_⟩
    rw [← j.scheme.left.isClosedEmbedding.isInducing.isPreconnected_image,
      Set.image_univ, r]
    exact isPreconnected_singleton.closure
  have : LocallyOfFiniteType Y.scheme.hom := by rw [← Over.w j.scheme]; infer_instance
  obtain ⟨y,rfl⟩ : q ∈ Set.range j.scheme.left := by rw [r]; exact hpq.mem_closure
  suffices j.scheme.left ⁻¹' s = Set.univ from this.ge (Set.mem_univ y)
  apply connected_open
  · obtain ⟨u,v,hu,hv,rfl⟩ := hs
    have le : Set.range j.scheme.left ⊆ v := by
      rw [r]
      exact closure_minimal (Set.singleton_subset_iff.mpr hp.2) hv
    rw [Set.preimage_inter, Set.preimage_eq_univ_iff.mpr le, Set.inter_univ]
    exact hu.preimage j.scheme.left.continuous
  · exact ⟨z,by rwa [Set.mem_preimage,hz]⟩
  · convert h.preimage (j.continuous_app (.id ℂ)) using 1
    ext x; simp only [Set.mem_preimage, support_app]


lemma immersion_closed (i : X ⟶ Y) [IsImmersion i.scheme.left]
    [QuasiCompact i.scheme.left] [LocallyOfFiniteType Y.scheme.hom]
    (h : IsClosed (Set.range (i.app (.id ℂ)))) :
    IsClosedImmersion i.scheme.left := by
  let f := i.scheme.left
  have c : IsClosedMap f := by
    refine (AlgebraicGeometry.isClosedMap_iff_specializingMap f).mpr
      (f.isEmbedding.isInducing.specializingMap (stable_closed f.isLocallyClosed_range ?_))
    convert h using 1
    exact Set.ext fun y => (range_app_ac i y).symm
  exact ⟨⟨f.isEmbedding,c.isClosed_range⟩⟩

end GeoOps


namespace QP

lemma proper_of_complex {X Y : QP ℂ} (f : X ⟶ Y) (h : IsProperMap (f.hom.app (.id ℂ))) :
    IsProper f.hom.scheme.left := by
  obtain ⟨I,_,i,hi⟩ := X.exists_immersion
  let j := prodLift i f
  let q := prodSnd (ps ℂ I) Y
  change IsImmersion (j ≫ prodFst _ _).hom.scheme.left at hi
  rw [comp_hom, Sch.scheme_comp, Over.comp_left] at hi
  have := IsImmersion.of_comp j.hom.scheme.left (prodFst _ _).hom.scheme.left
  have := ((ps ℂ I).prod Y).space.t2Space_pt (.id ℂ)
  have := GeoOps.immersion_closed j.hom (isProperMap_of_comp_of_t2
    (j.hom.continuous_app _) (q.hom.continuous_app _) h).isClosed_range
  have : IsProper q.hom.scheme.left := prop_prodSnd @IsProper (ps_proj _ _)
  change IsProper (j ≫ q).hom.scheme.left
  rw [comp_hom, Sch.scheme_comp, Over.comp_left]
  infer_instance

variable {k : Type} [Field k] {X Y : QP k}

theorem proper_iff (f : X ⟶ Y) (v : k →+* ℂ) :
    IsProper f.hom.scheme.left ↔ IsProperMap (f.hom.app v) :=
  ⟨fun _ => f.hom.isProperMap_app v, fun h =>
    Sch.descend_left @IsProper (ff_field v) _ (proper_of_complex (f.bc v) h)⟩

theorem proj_iff_compact (X : QP k) (v : k →+* ℂ) :
    X.Proj ↔ CompactSpace (X.space.pt v) := by
  constructor
  · exact fun _ => X.space.compactSpace_pt_of_universallyClosed v
  · intro h
    have := (trivial k).space.t2Space_pt v
    have := (proper_iff X.toTrivial v).mpr (X.toTrivial.hom.continuous_app v).isProperMap
    exact (trivial_proj k).of_proper X.toTrivial

end QP
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
