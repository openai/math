module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FinOrder
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Component

/-!
# Smooth reduced identity component
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]


variable {K L : Type} [Field K] [Field L]

namespace GS

variable {G H X : GS K}

/-- Smooth reduced identity component. -/
structure ReducedComponent (i : H ⟶ G) : Prop where
  smooth : H.IsSmooth
  closed : IsClosedImmersion i.scheme.left
  range : Set.range i.scheme.left = connectedComponent G.origin

variable (G) [G.LocallyFiniteType]

lemma component_ι_range :
    Set.range G.component.ι.scheme.left = connectedComponent G.origin :=
  G.originComp.range_ι.trans G.originComp_set

lemma component_closed : IsClosedImmersion G.component.ι.scheme.left :=
  ⟨⟨G.component.ι.scheme.left.isOpenEmbedding.isEmbedding, by
    rw [component_ι_range]; exact isClosed_connectedComponent⟩⟩

lemma exists_reducedComponent [PerfectField K] :
    ∃ (H : GS K) (i : H ⟶ G), ReducedComponent i := by
  obtain ⟨H,i,hs,_,_⟩ := G.component.obj.exists_reduction
  have := G.component_closed
  refine ⟨H, i ≫ G.component.ι, hs, ?_, ?_⟩
  · rw [scheme_comp, Over.comp_left]
    infer_instance
  · rw [scheme_comp, Over.comp_left]
    exact (i.scheme.left.surjective.range_comp _).trans G.component_ι_range

variable {G}

namespace ReducedComponent

variable {i : H ⟶ G} (h : ReducedComponent i)
include h

omit [G.LocallyFiniteType] in
lemma geomConnected : H.GeomConnected := by
  have := h.closed
  have : PreconnectedSpace H.space.scheme.left := by
    rw [preconnectedSpace_iff_univ,
      ← i.scheme.left.isClosedEmbedding.isInducing.isPreconnected_image, Set.image_univ,
      h.range]
    exact isPreconnected_connectedComponent
  exact ⟨H.model, H.space.geomConnected_of_rat (0 : H.pts K)⟩

omit [G.LocallyFiniteType] in
lemma finiteType [G.FiniteType] : H.FiniteType :=
  have := h.closed
  FiniteType.of_closed i

omit [G.LocallyFiniteType] in
lemma mono : Mono i :=
  have := h.closed
  (mono_scheme_iff i).mp inferInstance


lemma bc (a : K →+* L) : ReducedComponent (i.bc a) := by
  have := h.smooth
  refine ⟨inferInstance, prop_bc _ _ h.closed a, ?_⟩
  have e := Scheme.image_preimage_eq_of_isPullback (Sch.isPullback_bcProj i.space a).flip Set.univ
  rw [Set.preimage_univ, Set.image_univ, Set.image_univ] at e
  rw [← originComp_set, ← originComp_bc, Sch.OpenSub.opens_bc]
  exact e.trans (congrArg _ (h.range.trans G.originComp_set.symm))

lemma range_app {a : K →+* S} [_root_.IsReduced S] (x : G.pt a) :
    x ∈ Set.range (i.app a) ↔ G.originComp.contains x := by
  have := h.closed
  refine (Sch.range_app_closed i.space x).trans ?_
  rw [Sch.OpenSub.contains_iff, originComp_set, ← h.range]

omit [G.LocallyFiniteType] in
lemma finite_quotient [G.FiniteType] (a : K →+* L) :
    Finite (G.pt a ⧸ (i.app a).range) :=
  G.finite_quotient_component a _ (fun x hx ↦ (h.range_app x).mpr hx)


omit [G.LocallyFiniteType] in
lemma lift (u : X ⟶ G)
    [AlgebraicGeometry.IsReduced X.scheme.left] [X.GeomConnected] :
    ∃ v, v ≫ i = u := by
  have := h.mono
  have := h.closed
  obtain ⟨w,e⟩ := Sch.lift_closed i.space u.space (by
    rw [h.range]
    have := GeometricallyConnected.connectedSpace_of_subsingleton X.scheme.hom
    refine (isPreconnected_range u.scheme.left.continuous).subset_connectedComponent ?_
    exact ⟨X.origin,(Sch.support_app u.space _).symm.trans (congrArg _ (map_zero (u.app _)))⟩)
  obtain ⟨v,-,hv⟩ := lift_space_mono u i w e
  exact ⟨v,hv⟩

omit [G.LocallyFiniteType] in
lemma iso {Y : GS K} {j : Y ⟶ G} (h' : ReducedComponent j) :
    ∃ e : H ≅ Y, e.hom ≫ j = i := by
  have := h.smooth
  have := h.geomConnected
  have := h'.smooth
  have := h'.geomConnected
  have := H.integral_of_smooth_conn
  have := Y.integral_of_smooth_conn
  obtain ⟨p,hp⟩ := h'.lift i
  obtain ⟨q,hq⟩ := h.lift j
  have := h.mono
  have := h'.mono
  exact ⟨⟨p,q,(cancel_mono i).mp (by simp [hp,hq]),
    (cancel_mono j).mp (by simp [hp,hq])⟩,hp⟩

omit [G.LocallyFiniteType] in
lemma pt_finite_iff [G.FiniteType] (a : K →+* L) :
    Finite (G.pt a) ↔ Finite (H.pt a) := by
  refine ⟨fun _ ↦ Finite.of_injective _ ((mono_iff_app _).mp h.mono a), fun _ ↦ ?_⟩
  have := h.finite_quotient a
  have : Finite (i.app a).range := (Set.finite_range (i.app a)).to_subtype
  exact Finite.of_equiv _ (AddSubgroup.addGroupEquivQuotientProdAddSubgroup
    (s := (i.app a).range)).symm


omit [G.LocallyFiniteType] in
lemma finiteFree_iff [G.FiniteType] : G.FiniteFree ↔ H.FiniteFree :=
  have := h.smooth
  ((G.finiteFree_iff_pt_finite _).trans (h.pt_finite_iff
    (algebraMap K (AlgebraicClosure K)))).trans (H.finiteFree_iff_pt_finite _).symm

end ReducedComponent

omit [G.LocallyFiniteType] in
lemma finiteFree_of_zero_id [G.FiniteType] (h : 𝟙 G = 0) : G.FiniteFree := by
  let a := algebraMap K (AlgebraicClosure K)
  apply (G.finiteFree_iff_pt_finite a).mpr
  have e (x : G.pt a) : x = 0 := congr($(h).app a x)
  have : Subsingleton (G.pt a) := ⟨fun x y ↦ (e x).trans (e y).symm⟩
  infer_instance

omit [G.LocallyFiniteType] in
lemma finiteFree_iff_isZero [G.FiniteType] [G.IsSmooth] [G.GeomConnected] :
    G.FiniteFree ↔ IsZero G := by
  rw [IsZero.iff_id_eq_zero]
  refine ⟨fun h ↦ ?_,finiteFree_of_zero_id⟩
  have h' : (0 : G ⟶ G).IsFiniteIsogeny := .of_ker inferInstance le_rfl
  have := h'.exact.epi
  exact (cancel_epi (0 : G ⟶ G)).mp (by simp)

omit [G.LocallyFiniteType] in
lemma ReducedComponent.finiteFree_iff_zero [G.FiniteType] {i : H ⟶ G} (h : ReducedComponent i) :
    G.FiniteFree ↔ i = 0 := by
  have := h.mono
  have := h.smooth
  have := h.finiteType
  have := h.geomConnected
  rw [h.finiteFree_iff, finiteFree_iff_isZero, IsZero.iff_id_eq_zero]

  simpa using (cancel_mono i (g := 𝟙 H) (h := 0)).symm

omit [G.LocallyFiniteType] in
lemma finiteFree_of_no_subgroup [PerfectField K] [G.FiniteType]
    (h : ∀ (X : GS K) [X.IsSmooth] [X.GeomConnected] [X.FiniteType] (i : X ⟶ G),
      IsClosedImmersion i.scheme.left → i = 0) :
    G.FiniteFree := by
  obtain ⟨X,i,hi⟩ := G.exists_reducedComponent
  have := hi.smooth
  have := hi.geomConnected
  have := hi.finiteType
  exact hi.finiteFree_iff_zero.mpr (h X i hi.closed)

omit [G.LocallyFiniteType] in
lemma finiteFree_ker_of_no_subgroup [PerfectField K] [G.FiniteType] (u : G ⟶ H)
    (h : ∀ (X : GS K) [X.IsSmooth] [X.GeomConnected] [X.FiniteType] (i : X ⟶ G),
      IsClosedImmersion i.scheme.left → i ≫ u = 0 → i = 0) :
    (ker u).FiniteFree := by
  have := ker_ft u
  have := H.separated_field
  have := isClosedImmersion_kerι u
  apply finiteFree_of_no_subgroup
  intro X _ _ _ i hi
  apply (cancel_mono (kerι u)).mp
  rw [zero_comp]
  exact h X _ (by rw [scheme_comp, Over.comp_left]; infer_instance) (by simp)


omit [G.LocallyFiniteType] in
lemma exists_connected_closure [IsAlgClosed K] [G.FiniteType]
    (P : AddSubgroup (G.pts K)) :
    ∃ (X : GS K) (i : X ⟶ G), X.IsSmooth ∧ X.GeomConnected ∧ X.FiniteType ∧
      IsClosedImmersion i.scheme.left ∧
      Set.range i.scheme.left ⊆ closure (G.space.support '' (P : Set (G.pts K))) ∧
      (Infinite P → 0 < X.dim) ∧
      ∃ n : ℕ, 0 < n ∧ ∀ x ∈ P, n • x ∈ Set.range (i.onPts K) := by
  obtain ⟨Y,j,_,_,hj⟩ := G.exists_closure_ac P
  have := FiniteType.of_closed j
  obtain ⟨X,u,hu⟩ := Y.exists_reducedComponent
  have := hu.closed
  have := hu.finite_quotient (algebraMap K K)
  let D := (u.onPts K).range
  let n := Nat.card (Y.pts K ⧸ D)
  have sub : (P : Set (G.pts K)) ⊆ Set.range (j.onPts K) := fun x hx ↦
    (Sch.range_app_field j.space x).mpr (hj.symm ▸ subset_closure ⟨x,hx,rfl⟩)
  refine ⟨X,u ≫ j,hu.smooth,hu.geomConnected,hu.finiteType, ?_, ?_, ?_, n, Nat.card_pos, ?_⟩
  · rw [scheme_comp, Over.comp_left]
    infer_instance
  · rw [scheme_comp, Over.comp_left, ← hj]
    exact Set.range_comp_subset_range u.scheme.left j.scheme.left
  · intro hP
    refine Nat.pos_of_ne_zero fun e ↦ ?_
    have := hu.finiteType
    have := hu.finiteFree_iff.mpr ((finiteFree_iff_finite X).mpr
      (X.space.dim_zero_iff.mp e))
    have : Finite (Y.pts K) := Y.pt_finite _
    exact hP.not_finite ((Set.finite_range _).subset sub).to_subtype
  intro x hx
  obtain ⟨y,rfl⟩ := sub hx

  have : n • y ∈ D := (QuotientAddGroup.eq_zero_iff _).mp (by
    rw [← QuotientAddGroup.mk'_apply, map_nsmul]
    exact card_nsmul_eq_zero')
  obtain ⟨z,hz⟩ := this
  exact ⟨z,(congrArg (j.onPts K) hz).trans (map_nsmul _ _ _)⟩

end GS
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
