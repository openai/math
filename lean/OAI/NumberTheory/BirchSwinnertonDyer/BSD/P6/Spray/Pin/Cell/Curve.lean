module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Proper
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoDimension
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DimImpl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothIntegral
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.GenericSmooth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.UniformComponents

/-!
# Cofinite opens on connected curves
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common AlgebraicGeometry CategoryTheory Limits

namespace BSD.P6.Spray.Pin

open BSD.Plate Filter Topology
open scoped Analytic

variable {k : Type} [Field k] {X Y Z B : QP k} {v : k →+* ℂ}

namespace Cell
open AlgebraicGeometry Sch QP


lemma integral (B : QP ℂ) (h : ConnectedSpace (B.space.pt (.id ℂ))) :
    AlgebraicGeometry.IsIntegral B.space.scheme.left := by
  have : ConnectedSpace B.space.scheme.left := by
    rw [connectedSpace_iff_univ, ← dense_iff_closure_eq.mp dense_support]
    exact (isConnected_range (B.space.continuous_support _)).closure
  exact SmoothIntegral.integral B.space.scheme.hom

lemma finite_closed (h : B.Dim 1) [IrreducibleSpace B.space.scheme.left]
    {s : Set B.space.scheme.left} (hs : IsClosed s) (ne : s ≠ Set.univ) : s.Finite := by
  obtain ⟨A,i,_,_,rfl⟩ := exists_reduced_closed s hs
  have : LocallyOfFiniteType A.scheme.hom := by rw [← Over.w i.scheme]; infer_instance
  have : QuasiCompact A.scheme.hom := by rw [← Over.w i.scheme]; infer_instance
  cases isEmpty_or_nonempty A.scheme.left
  · exact Set.finite_range _
  have lt := Dimension.lt_of_not_dom i.scheme.left
    (fun _ => ne ((hs.closure_eq).symm.trans i.scheme.left.denseRange.closure_range))
    (n := 1) (by rw [B.space.tdim_eq, B.space.dim_eq 1])
  rw [A.tdim_eq, Nat.cast_lt] at lt
  have := A.dim_zero_iff.mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ lt))
  obtain ⟨p⟩ := ‹Nonempty A.scheme.left›
  have : Finite A.scheme.left := Set.finite_univ_iff.mp
    ((A.scheme.hom.finite_preimage_singleton (A.scheme.hom p)).subset
      (fun _ _ => Subsingleton.elim ..))
  exact Set.finite_range _


lemma infinite_pts [IsAlgClosed k] (h : B.Dim 1) [Nonempty B.space.scheme.left] :
    Infinite (B.space.pt (.id k)) := by
  refine ⟨fun _ => ?_⟩
  let s := Set.range (B.space.support : B.space.pt (.id k) → _)
  have fin : s.Finite := Set.finite_range _
  have cls (x) (hx : x ∈ s) : IsClosed {x} :=
    (range_support (X := B.space) ▸ hx : x ∈ closedPoints _)
  have eq : s = Set.univ := by
    have cs : IsClosed s := by
      simpa using fin.isClosed_biUnion cls
    rw [← cs.closure_eq]
    exact dense_iff_closure_eq.mp dense_support
  have : T1Space B.space.scheme.left := ⟨fun x => cls x (eq.ge (Set.mem_univ _))⟩
  have : Finite B.space.scheme.left := Set.finite_univ_iff.mp (eq ▸ fin)
  have : LocallyQuasiFinite B.space.scheme.hom :=
    locallyQuasiFinite_iff_isDiscrete_preimage_singleton.mpr
      (fun _ => isDiscrete_iff_discreteTopology.mpr inferInstance)
  exact Nat.zero_ne_one ((B.space.dim_zero_iff.mpr
    (IsFinite.of_locallyQuasiFinite _)).symm.trans (B.space.dim_eq 1))

lemma infinite_pt (h : B.Dim 1) (ne : Nonempty (B.space.pt v)) :
    Infinite (B.space.pt v) := by
  have : Nonempty (B.bc v).space.scheme.left :=
    ⟨(B.bc v).space.support (f := .id ℂ) ne.some⟩
  exact infinite_pts (h.bc v)


lemma connected_open (j : X ⟶ B) [IsOpenImmersion j.hom.scheme.left]
    (h : ConnectedSpace (B.space.pt v)) (ne : Nonempty (X.space.pt v)) :
    ConnectedSpace (X.space.pt v) := by
  have := integral (B.bc v) h
  have : Nonempty (X.bc v).space.scheme.left :=
    ⟨(X.bc v).space.support (f := .id ℂ) ne.some⟩
  have := j.prop_bc @IsOpenImmersion inferInstance v
  have := isIntegral_of_isOpenImmersion (j.bc v).hom.scheme.left
  exact connected_complex (X.bc v).space


lemma finite_critical [CharZero k] [IsAlgClosed k] [AlgebraicGeometry.IsIntegral B.space.scheme.left]
    (f : Y ⟶ B) (hy : Y.Dim 1) (hb : B.Dim 1) :
    ∀ᶠ b : B.space.pt (.id k) in cofinite, ∀ x : Y.space.pt (.id k),
      f.hom.app _ x = b → Function.Bijective (f.hom.tangent x) := by
  obtain ⟨W,hw,h⟩ := f.hom.exists_open_good f.hom.tangentLocus.opens (by
    intro _ _ _ x hx
    rw [← OpenSub.contains_local, NatHom.tangentLocus_contains]
    have := Y.space.tangent_finite_local x
    have := B.space.tangent_finite_local (f.hom.app _ x)
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      ((Y.space.finrank_tangent 1 _).trans (B.space.finrank_tangent 1 _).symm)).mpr hx,hx⟩)
  have ev : ∀ᶠ b : B.space.pt (.id k) in cofinite, B.space.support b ∈ W :=
    (finite_closed hb W.isOpen.isClosed_compl (fun e => e.ge (Set.mem_univ _) hw)).preimage
      support_injective.injOn
  filter_upwards [ev]
  rintro _ hb x rfl
  rw [← NatHom.tangentLocus_contains, OpenSub.contains_local]
  rw [support_app] at hb
  exact h hb


lemma closed_range_complex {A C : Sch ℂ} [LocallyOfFiniteType A.scheme.hom]
    [LocallyOfFiniteType C.scheme.hom] (f : A ⟶ C)
    (h : (Set.range (f.app (.id ℂ))).Finite) :
    IsClosed (Set.range f.scheme.left) := by
  let s := C.support '' Set.range (f.app (.id ℂ))
  have hs : IsClosed s := by
    rw [show s = _ from Set.image_eq_iUnion ..]
    exact h.isClosed_biUnion fun y _ =>
      (range_support (X := C)).le (Set.mem_range_self y)
  have e : s = Set.range f.scheme.left := by
    apply Set.Subset.antisymm
    · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨_,(support_app f x).symm⟩
    · rintro _ ⟨p,rfl⟩
      apply closure_minimal _ (hs.preimage f.scheme.left.continuous) (dense_support p)
      rintro _ ⟨x,rfl⟩
      exact ⟨_,Set.mem_range_self x,support_app f x⟩
  exact e ▸ hs

lemma closed_range {A : Sch k} [LocallyOfFiniteType A.scheme.hom]
    (f : A ⟶ B.space) (h : (Set.range (f.app v)).Finite) :
    IsClosed (Set.range f.scheme.left) := by
  obtain ⟨⟨_,_⟩,_⟩ := B.space.fpqc_bcProj (ff_field v)
  apply (Flat.isQuotientMap_of_surjective (B.space.bcProj v)).isClosed_preimage.mp
  rw [← Set.image_univ, ← Scheme.image_preimage_eq_of_isPullback (isPullback_bcProj f v).flip,
    Set.preimage_univ, Set.image_univ]
  have : LocallyOfFiniteType (A.bc v).scheme.hom :=
    MorphismProperty.of_isPullback (A.isPullback_bc v) inferInstance
  have : LocallyOfFiniteType (B.space.bc v).scheme.hom :=
    MorphismProperty.of_isPullback (B.space.isPullback_bc v) inferInstance
  exact closed_range_complex (f.bc v) h


lemma finite_fiber (f : Y ⟶ B) [LocallyQuasiFinite f.hom.scheme.left] (b : B.space.pt v) :
    (f.hom.app v ⁻¹' {b}).Finite :=
  finite_fiber_pt f.hom ⟨inferInstance,inferInstance,inferInstance⟩
    ⟨inferInstance,inferInstance,inferInstance⟩ v b

end Cell
end BSD.P6.Spray.Pin

end OAI.NumberTheory.BirchSwinnertonDyer
