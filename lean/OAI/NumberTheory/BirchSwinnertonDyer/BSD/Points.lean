module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Pt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalLift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothIntegral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Connected
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProperTopology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Dimension
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.ToScene
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.SceneOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Orientation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Orientation.Trace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Pair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Triangle

/-!
# Removing finitely many points from a Riemann surface
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Plate.Scene

open Function Set _root_.Topology Topology Sing

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {j : Y → X}

private theorem surface_dim (C : Scene X)
    (hc : ∀ x, C.cdim x = 1) (x) : C.dim x = 2 := by
  rw [← C.two_cdim, hc]

private theorem les (hj : IsOpenEmbedding j)
    (M : Type) [AddCommGroup M] :
    DG.LES (bRelOut hj.continuous M) (bPull hj.continuous M) (bRelIn hj.continuous M) :=
  (pull hj.continuous M).fiber_les

private theorem injective_point (C : Scene X) (hc : ∀ x, C.cdim x = 1)
    (hj : IsOpenEmbedding j) (x : X) (hx : range j = {x}ᶜ)
    (M : Type) [AddCommGroup M] :
    Injective ((bPull hj.continuous M).slice 1) := by
  have sing (y : RelBetti hj.continuous M) : (RelBetti hj.continuous M).Deg 2 y := by
    obtain ⟨z,rfl⟩ := (kRel_qi_open hj hx M).surjective y
    obtain ⟨m,rfl⟩ := (C.orientation.point_bijective x M).surjective z
    apply DG.Hom.deg₀
    simpa only [surface_dim C hc, Nat.cast_ofNat] using C.orientation.deg_point x m
  apply DG.injective_sliceMap_of_exact (les hj M).middle
  intro y hy
  exact (sing y).eq.symm.trans (hy.eq_zero (by decide))

public theorem bijective_H_one_of_remove_point [CompactSpace X] (C : Scene X)
    (hc : ∀ x, C.cdim x = 1)
    (hj : IsOpenEmbedding j) (x : X) (hx : range j = {x}ᶜ)
    (M : Type) [AddCommGroup M] :
    Bijective ((bPull hj.continuous M).slice 1) := by
  refine ⟨injective_point C hc hj x hx M, (DG.Hom.surjective_iff_slice _).mp ?_ _⟩
  intro y
  apply ((les hj M).right y).mp
  have inj : Injective (bRelOut hj.continuous M) := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨z,rfl⟩ := (kRel_qi_open hj hx M).surjective z
    obtain ⟨m,rfl⟩ := (C.orientation.point_bijective x M).surjective z
    have hp : Filter.principal (range j) ≤ outside {x} := Filter.principal_mono.mpr hx.subset
    have he := (bRelOut_kRel hj.continuous hp (C.orientation.point x m)).symm.trans hz
    have e := C.orientation.classic_point (surface_dim C hc) x m
    rw [he, map_zero] at e
    rw [← e, map_zero, map_zero]
  apply inj
  rw [map_zero]
  exact (les hj M).left.apply_apply_eq_zero _

public theorem injective_H_one_of_finite_complement (C : Scene X)
    (hc : ∀ x, C.cdim x = 1)
    (hj : IsOpenEmbedding j) (hs : (range j)ᶜ.Finite)
    (M : Type) [AddCommGroup M] :
    Injective ((bPull hj.continuous M).slice 1) := by
  have := C.t2
  obtain ⟨s,hs,eq⟩ : ∃ s : Set X, s.Finite ∧ range j = sᶜ :=
    ⟨_,hs,(compl_compl _).symm⟩
  clear ‹(range j)ᶜ.Finite›
  induction s, hs using Set.Finite.induction_on generalizing Y with
  | empty =>
    apply (DG.Hom.injective_iff_slice _).mp
    have surj := Set.range_eq_univ.mp (eq.trans compl_empty)
    obtain ⟨g,hg⟩ := surj.hasRightInverse
    have cg : Continuous g := hj.isInducing.continuous_iff.mpr
      (by rw [show j ∘ g = id from funext hg]; exact continuous_id)
    refine LeftInverse.injective (g := bPull cg M) fun z => ?_
    rw [bPull_bPull, bPull_congr (hj.continuous.comp cg) continuous_id M hg, bPull_id]; rfl
  | @insert x s hx hfin ih =>
    let U : TopologicalSpace.Opens X := ⟨sᶜ, hfin.isClosed.isOpen_compl⟩
    let u : U := ⟨x,hx⟩
    let f : Y → U := fun y => ⟨j y, fun hy =>
      (eq.subset (mem_range_self y)) (Set.mem_insert_of_mem _ hy)⟩
    have he := U.isOpen.isOpenEmbedding_subtypeVal
    have hf : IsOpenEmbedding f := he.of_comp f hj
    have ef : range f = {u}ᶜ := by
      ext v
      constructor
      · rintro ⟨y,rfl⟩ e
        exact (eq.subset (mem_range_self y)) (.inl (congrArg Subtype.val e))
      · intro e
        obtain ⟨y,hy⟩ := eq.symm.subset (show (v:X) ∉ insert x s from
          fun h => e (Subtype.ext (h.resolve_right v.property)))
        exact ⟨y,Subtype.ext hy⟩
    change Injective ((bPull (he.continuous.comp hf.continuous) M).slice 1)
    rw [bPull_comp]
    exact (injective_point (C.cut U) (fun _ => hc _) hf u ef M).comp
      (ih he (by exact Subtype.range_coe))

end BSD.Plate.Scene

open CategoryTheory Limits AlgebraicGeometry

namespace BSD
open Plate Common
open scoped Common.Analytic

variable {K : Type} [Field K]

/-! First application: the canonical puncture. -/

public theorem Common.EC.SapProof.pull_bijective (E : EC K) (a : K →+* ℂ)
    (M : Type) [AddCommGroup M] :
    Function.Bijective ((Sing.bPull (E.sap.ι.pt a).hom.continuous M).slice 1) := by
  have := E.qp_proj
  have := E.qp.space.compactSpace_pt_of_universallyClosed a
  exact (E.qp.scene a).bijective_H_one_of_remove_point E.qp_dim.cdim
    (E.sap.ι.hom.isOpenEmbedding_app a) (0 : E.pt a) (E.sap_range a) M

namespace Plate.QP.OpenCurveProof

/-! Second application: dense opens of arbitrary smooth curves.

Here's the elementary finite-complement lemma. -/

open Set Order TopologicalSpace

private theorem specialize_to (X : QP K) {U : Set X.space.scheme.left}
    (hU : IsOpen U) (d : Dense U)
    (x : X.space.scheme.left) : ∃ y ∈ U, y ⤳ x := by
  obtain ⟨A,_,i,_,⟨p,rfl⟩,ha,-⟩ := SmoothIntegral.normalChart X.space.scheme.hom x
  have : AlgebraicGeometry.IsIntegral (Spec (.of A)) := (affine_isIntegral_iff _).mpr ha
  obtain ⟨_,⟨y,rfl⟩,hy⟩ := mem_closure_iff.mp (d (i p)) (range i)
    i.isOpenEmbedding.isOpen_range (mem_range_self _)
  exact ⟨_, ((genericPoint_specializes y).map i.continuous).mem_open hU hy,
    (genericPoint_specializes p).map i.continuous⟩

private theorem finite_complement {X : QP K} (hx : X.Dim 1)
    {U : Set X.space.scheme.left} (hU : IsOpen U) (d : Dense U) : Uᶜ.Finite := by
  have := LocallyOfFiniteType.isLocallyNoetherian X.space.scheme.hom
  have : AlgebraicGeometry.IsNoetherian X.space.scheme.left := ⟨⟩
  obtain ⟨T,ht,hc,hi,e⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible
    hU.isClosed_compl
  rw [e]
  apply ht.sUnion
  intro s hs
  let p := (hi s hs).genericPoint
  have hp : closure {p} = s := (hi s hs).isGenericPoint_genericPoint (hc s hs)
  have hp' : p ∉ U := e.symm.subset ⟨s,hs,hp.subset (subset_closure rfl)⟩
  obtain ⟨y,hy,sp⟩ := specialize_to X hU d p
  have hpy : p < y := ⟨sp,fun h => hp' ((sp.antisymm h).eq ▸ hy)⟩
  have bound (z : X.space.scheme.left) : coheight z ≤ 1 := X.space.coheight_le_smooth 1 z
  have fin (z : X.space.scheme.left) : coheight z < ⊤ := (bound z).trans_lt (by decide)
  refine (Set.finite_singleton p).subset fun x hx => ?_
  have hxp : p ⤳ x := specializes_iff_mem_closure.mpr (hp.symm.subset hx)
  change x = p
  by_contra h
  exact (bound x).not_gt (lt_of_le_of_lt
    (Order.one_le_iff_ne_zero.mpr (bot_le.trans_lt (coheight_strictAnti hpy (fin _))).ne')
    (coheight_strictAnti (show x < p from ⟨hxp,fun le => h (hxp.antisymm le).eq.symm⟩) (fin _)))

variable {X Y : QP K} (j : Y ⟶ X) [IsOpenImmersion j.hom.scheme.left]
  (a : K →+* ℂ)

omit [IsOpenImmersion j.hom.scheme.left] in
private theorem dom_bc [IsDominant j.hom.scheme.left] :
    IsDominant (j.bc a).hom.scheme.left := by
  have := SmoothIntegral.reduced X.space.scheme.hom
  have := IsSchemeTheoreticallyDominant.of_isDominant j.hom.scheme.left
  have : Flat (spMap a) := by infer_instance
  have := MorphismProperty.of_isPullback (X.space.isPullback_bc a).flip this
  have := IsSchemeTheoreticallyDominant.of_isPullback
    (Sch.isPullback_bcProj j.hom a).flip
  change IsSchemeTheoreticallyDominant (j.bc a).hom.scheme.left at this
  infer_instance

private theorem preirr [PreconnectedSpace (X.space.pt a)] :
    PreirreducibleSpace (X.bc a).space.scheme.left := by
  have : PreconnectedSpace ((X.bc a).space.pt (.id ℂ)) :=
    ‹PreconnectedSpace (X.space.pt a)›
  have : PreconnectedSpace (X.bc a).space.scheme.left :=
    DenseRange.preconnectedSpace Sch.dense_support ((X.bc a).space.continuous_support (.id ℂ))
  exact SmoothIntegral.irr (X.bc a).space.scheme.hom

public theorem dominant_of_preconnected_pt
    [PreconnectedSpace (X.space.pt a)] [Nonempty (Y.space.pt a)] :
    IsDominant j.hom.scheme.left := by
  have := j.prop_bc (@IsOpenImmersion) inferInstance a
  have := preirr (X:=X) a
  have : Nonempty (Y.bc a).space.scheme.left :=
    ⟨(Y.bc a).space.support (f := .id ℂ) (Classical.ofNonempty : Y.space.pt a)⟩
  have h : IsDominant (j.bc a).hom.scheme.left :=
    ⟨(j.bc a).hom.scheme.left.isOpenEmbedding.isOpen_range.dense (range_nonempty _)⟩
  change IsDominant (j.hom.bc a).scheme.left at h
  have : Surjective (spMap a) := ⟨fun _ => ⟨Classical.ofNonempty,Subsingleton.elim ..⟩⟩
  have := MorphismProperty.of_isPullback (X.space.isPullback_bc a).flip this
  have : IsDominant (Y.space.bcProj a ≫ j.hom.scheme.left) := by
    rw [← Sch.bcProj_naturality]
    infer_instance
  exact IsDominant.of_comp (Y.space.bcProj a) _

include j

public theorem preconnected_pt_of_open [PreconnectedSpace (X.space.pt a)] :
    PreconnectedSpace (Y.space.pt a) := by
  have := j.prop_bc (@IsOpenImmersion) inferInstance a
  have := preirr (X:=X) a
  have := (j.bc a).hom.scheme.left.isOpenEmbedding.preirreducibleSpace
  rcases isEmpty_or_nonempty (Y.space.pt a) with h|h
  · infer_instance
  have : Nonempty (Y.bc a).space.scheme.left :=
    ⟨(Y.bc a).space.support (f := .id ℂ) (Classical.ofNonempty : Y.space.pt a)⟩
  have : IrreducibleSpace (Y.bc a).space.scheme.left := ⟨inferInstance⟩
  exact (Y.bc a).space.connected_complex.toPreconnectedSpace

variable [IsDominant j.hom.scheme.left]

public theorem connected_pt_of_dense_open [ConnectedSpace (X.space.pt a)] :
    ConnectedSpace (Y.space.pt a) := by
  have := j.prop_bc (@IsOpenImmersion) inferInstance a
  have := preirr (X:=X) a
  have := (j.bc a).hom.scheme.left.isOpenEmbedding.preirreducibleSpace
  have : Nonempty (X.bc a).space.scheme.left :=
    ⟨(X.bc a).space.support (f := .id ℂ) (Classical.ofNonempty : X.space.pt a)⟩
  obtain ⟨y⟩ := (dom_bc j a).denseRange.nonempty
  have : IrreducibleSpace (Y.bc a).space.scheme.left := ⟨⟨y⟩⟩
  exact (Y.bc a).space.connected_complex

public theorem finite_compl_range_pt (hx : X.Dim 1) :
    (range (j.hom.app a))ᶜ.Finite := by
  have := j.prop_bc (@IsOpenImmersion) inferInstance a
  have h := finite_complement (hx.bc a)
    (j.bc a).hom.scheme.left.isOpenEmbedding.isOpen_range (dom_bc j a).denseRange
  exact (h.preimage Sch.support_injective.injOn).subset (fun y =>
    ((j.bc a).hom.range_app_local (f := .id ℂ) y).not.mp)

public theorem injective_H_one_of_dense_open (hx : X.Dim 1) (M : Type) [AddCommGroup M] :
    Function.Injective ((Sing.bPull (j.pt a).hom.continuous M).slice 1) :=
  (X.scene a).injective_H_one_of_finite_complement hx.cdim
    (j.hom.isOpenEmbedding_app a) (finite_compl_range_pt j a hx) M

end Plate.QP.OpenCurveProof
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
