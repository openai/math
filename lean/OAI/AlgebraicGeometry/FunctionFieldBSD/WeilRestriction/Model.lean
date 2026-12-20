module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRestriction.Patches
import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRestriction.Affine

/-! The representing scheme of the functor of probes. -/

open _root_.AlgebraicGeometry CategoryTheory Limits

namespace AlgebraicGeometry

universe u
variable {R X Z : Scheme.{u}} {j : X ⟶ Z} {t : Z ⟶ R}

lemma diag_chunk [IsOpenImmersion j] [IsSeparated (j ≫ t)]
    (z : ↥(pullback t t)) (hz : pullback.fst t t z ∈ Set.range j)
    (hz' : pullback.snd t t z ∈ Set.range j) :
    ∃ U : (pullback t t).Opens, z ∈ U ∧ IsClosedImmersion (pullback.diagonal t ∣_ U) := by
  let i := pullback.map (j ≫ t) (j ≫ t) t t j j (𝟙 _) (by simp) (by simp)
  have : IsOpenImmersion i := by unfold i; infer_instance
  refine ⟨i.opensRange, ?_, ?_⟩
  · change z ∈ Set.range i
    rw [show i = _ from rfl, Scheme.Pullback.range_map]
    exact ⟨hz,hz'⟩
  have pb : IsPullback j (pullback.diagonal (j ≫ t)) (pullback.diagonal t) i := by
    refine (IsOpenImmersion.isPullback _ _ _ _ ?_ ?_).flip
    · apply pullback.hom_ext <;> simp [i,pullback.map,pullback.lift_fst,pullback.lift_snd]
    · ext x
      change pullback.diagonal t x ∈ Set.range i ↔ x ∈ Set.range j
      rw [show i = _ from rfl, Scheme.Pullback.range_map]
      simp [← Scheme.Hom.comp_apply]
  rw [MorphismProperty.arrow_mk_iso_iff (P := @IsClosedImmersion)
      (morphismRestrictOpensRange _ i)]
  rw [← MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion)
    pb.isoPullback.hom, pb.isoPullback_hom_snd]
  infer_instance


public lemma IsSeparated.of_pairwise_affine (t : Z ⟶ R)
    (h : ∀ x y, t x = t y → ∃ U : Z.Opens, IsAffineOpen U ∧ x ∈ U ∧ y ∈ U) :
    IsSeparated t := by
  constructor
  refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
    (P := @IsClosedImmersion) fun z => ?_
  obtain ⟨U,hU,a,b⟩ := h (pullback.fst t t z) (pullback.snd t t z)
    (by rw [← Scheme.Hom.comp_apply, pullback.condition]; rfl)
  have : IsAffine U := hU
  exact diag_chunk (j := U.ι) z ⟨⟨_,a⟩,rfl⟩ ⟨⟨_,b⟩,rfl⟩

end AlgebraicGeometry

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Res

open Opposite

variable {X Y Z : Scheme.{0}}

@[expose] public def Probe.Universal {f : Y ⟶ X} {p : Z ⟶ Y} {T : Scheme.{0}}
    (x : Probe f p T) : Prop :=
  ∀ {U : Scheme.{0}} (y : Probe f p U), ∃! a : U ⟶ T, x.pull a = y

public theorem exists_scheme [AlgebraicGeometry.IsNoetherian X] (f : Y ⟶ X) (p : Z ⟶ Y)
    [IsFinite f] [Flat f] [IsQuasiProjective p] [LocallyOfFiniteType p] [QuasiCompact p] :
    ∃ (T : Scheme.{0}) (x : Probe f p T), x.Universal ∧
      IsSeparated x.t ∧ LocallyOfFiniteType x.t ∧ QuasiCompact x.t := by
  obtain ⟨s, hs⟩ := finite_patches f p
  let W (i : s) := window f p i.val.V i.val.W
  have charts (i : s) := affine_chart f p i.val.base_aff i.val.aff i.val.sub
  have cover {T} (x : Probe f p T) (t : T) : ∃ i, t ∈ (W i).locus x := by
    obtain ⟨i, hi, h, -⟩ := hs x t t rfl
    exact ⟨⟨i,hi⟩,h⟩
  obtain ⟨T, (x : Probe f p T), hx⟩ :=
    OpenAtlas.exists_model W (isSheaf f p) cover fun i => by
      obtain ⟨_, _, -, -, h⟩ := charts i
      exact ⟨_, _, h⟩
  let U (i : s) := (W i).locus x
  have spec (i) : IsAffineOpen (U i) ∧ LocallyOfFiniteType ((U i).ι ≫ x.t) := by
    obtain ⟨_, y, _, _, h⟩ := charts i
    obtain ⟨e, he⟩ := hx.iso h
    refine ⟨IsAffine.of_isIso e.hom, ?_⟩
    have hc : e.hom ≫ y.t = (U i).ι ≫ x.t := congrArg Probe.t he
    rw [← hc]
    infer_instance
  refine ⟨T, x, hx, ?_, ?_, ?_⟩
  · apply IsSeparated.of_pairwise_affine
    intro t t' e
    obtain ⟨i,hi,h⟩ := hs x t t' e
    exact ⟨_, (spec ⟨i,hi⟩).1, h⟩
  · have : IsZariskiLocalAtSource @LocallyOfFiniteType.{0} :=
      HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.FiniteType)
    exact (IsZariskiLocalAtSource.iff_of_openCover (P := @LocallyOfFiniteType)
      (T.openCoverOfIsOpenCover U (top_unique fun t _ =>
        TopologicalSpace.Opens.mem_iSup.mpr (cover x t)))).mpr fun i => (spec i).2
  · rw [quasiCompact_iff_compactSpace]
    have h : ⋃ i, (U i : Set T) = Set.univ :=
      Set.eq_univ_of_forall fun t => Set.mem_iUnion.mpr (cover x t)
    constructor
    rw [← h]
    exact isCompact_iUnion fun i => (spec i).1.isCompact

end OAI.AlgebraicGeometry.FunctionFieldBSD.Res
