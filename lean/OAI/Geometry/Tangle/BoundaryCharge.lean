import OAI.Geometry.Skein.TangleCategory
import OAI.Geometry.Tangle.OrientedCut

/-!
Product collars determine the signs of boundary points. Cancellation at a regular cut implies
equality of the incoming and outgoing charges.
-/

namespace OAI.Geometry

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Skein
open Skein.FramedFamily Skein.TangleCategory Skein.FramedCurve
open scoped _root_.Manifold ContDiff

namespace Tangle.OrientedCut

variable {Y : Manifold.Collars.OrientedManifold 2}

def boundarySign (Y : Manifold.Collars.OrientedManifold 2) (p : Configuration Y) (x : Y.X) : ℤ :=
  if positiveAt (Y := Y) p x then 1 else -1

lemma frame_bijective (p : Configuration Y) {x} (hx : x ∈ p.sites) : Bijective (p.w x) := by
  rw [FramedPoints.w, dite_eq_left hx]
  exact (p.atSite x hx).bijective

lemma orientationSign_equiv {n : ℕ} {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (o : ModelOrientation E n) (p : ModelOrientation F n) (L : E ≃L[ℝ] F) :
    OrientedIso o p L ↔ map L n o = p :=
  ⟨fun h => h.shift_eq, fun h => ⟨_, rfl, h⟩⟩

lemma orientationSign_boundary (p : Configuration Y) {x} (hx : x ∈ p.sites) :
    orientationSign (Y.orientation.field x) (standardOrientation 2) (p.w x) =
      boundarySign Y p x := by
  rw [FramedPoints.w, dite_eq_left hx]
  unfold boundarySign orientationSign positiveAt
  classical
  refine if_congr ?_ rfl rfl
  erw [orientationSign_equiv, decide_eq_true_eq]
  exact ⟨fun h => ⟨hx, h⟩, fun ⟨_, h⟩ => h⟩

lemma orientationSign_product (p : Configuration Y) {x} (hx : x ∈ p.sites) (t : OpenUnit) :
    orientationSign ((Manifold.Orientation.withOpenInterval Y.orientation).field (x, t))
      modelOrientation
      ((p.atSite x hx).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)).toContinuousLinearMap =
        boundarySign Y p x := by
  rw [← orientationSign_boundary p hx, FramedPoints.w, dite_eq_left hx,
      Manifold.Orientation.withOpenInterval_eq, Manifold.Orientation.rightFirst_val]
  unfold orientationSign modelOrientation
  classical
  refine if_congr ?_ rfl rfl
  erw [orientationSign_equiv, orientationSign_equiv, Manifold.Orientation.RightFirst.natural _ _
      (TangleCategory.Euclidean 2).atlas.dim R.atlas.dim, Manifold.TangentOrientation.map_id]
  exact (Manifold.Orientation.RightFirst.right_injective _ _
      Manifold.Orientation.realBasis.orientation).eq_iff

variable {M : Manifold.Collars.CollaredPiece 2}

abbrev collar (M : Manifold.Collars.CollaredPiece 2) := M.bd.prod openUnitInterval

lemma collar_reverses_orientation (M : Manifold.Collars.CollaredPiece 2) :
    Manifold.Orientation.PreservesOrientation (Manifold.Orientation.withOpenInterval
        M.orientedBoundary.orientation) M.inside.orientation.neg M.body.innerCollar :=
  (Manifold.Orientation.positive_innerCollar M.cell.toRegionOver M.inside.orientation).negR

lemma height_in_collar (M : Manifold.Collars.CollaredPiece 2) (x : (collar M).X) :
    SmoothAt M.inside.toOpenManifold R M.interiorDepth (M.body.innerCollar x) ∧
    (derivAt M.inside.toOpenManifold R M.interiorDepth (M.body.innerCollar x)).comp
      (derivAt (collar M) M.inside.toOpenManifold M.body.innerCollar x) = .snd .. := by
  have h : LocalDiffeoAt (collar M) M.inside.toOpenManifold M.body.innerCollar x :=
    (collar_reverses_orientation M).regular x
  have v : LocalDiffeoAt openUnitInterval R Subtype.val x.2 :=
    Manifold.Orientation.positive_pos_val.regular x.2
  have e : M.interiorDepth ∘ M.body.innerCollar = Subtype.val ∘ Prod.snd :=
    funext fun y => M.interiorDepth_innerCollar ..
  have s : SmoothAt (collar M) R (M.interiorDepth ∘ M.body.innerCollar) x :=
    e.symm ▸ v.smoothAt.comp smoothAt_snd
  have t : SmoothAt M.inside.toOpenManifold R M.interiorDepth (M.body.innerCollar x) := by
    have s' := s
    rw [← h.at_inv] at s'
    exact (s'.comp h.localDiffeoAt_inv.smoothAt).congr (h.right.fun_comp M.interiorDepth)
  refine ⟨t, ?_⟩
  have d : derivAt openUnitInterval R Subtype.val x.2 = .id ℝ ℝ := Orientation.mfderiv_pos x.2
  rw [← t.d_comp h.smoothAt, e, v.smoothAt.d_comp smoothAt_snd, d, d_snd]
  rfl

variable {p : BoundaryPoints M} {a : TangleCategory.Tangle M p} {t : OpenUnit}

def ProductAtHeight (a : TangleCategory.Tangle M p) (t : OpenUnit) : Prop :=
  ∀ x : M.bd.X,
    pullFrame (collar M) M.body.innerCollar a.w (x, t) = pullFrame (collar M) Prod.fst p.w (x, t)

lemma ProductAtHeight.mem_support_iff (b : ProductAtHeight a t) (x) :
    M.body.innerCollar (x, t) ∈ TangleCategory.support a.w ↔ x ∈ p.sites := by
  have h : LocalDiffeoAt (collar M) M.inside.toOpenManifold M.body.innerCollar (x, t) :=
    (collar_reverses_orientation M).regular _
  rw [← h.supp_iff]
  change pullFrame (collar M) M.body.innerCollar a.w (x, t) ≠ 0 ↔ _
  rw [b x, pullFrame_eq, d_fst]
  change (p.w x).comp _ ≠ 0 ↔ x ∈ (p.sites : Set M.bd.X)
  rw [← spot_support]
  constructor
  · intro k e
    rw [e] at k; exact k rfl
  · intro k e
    apply k
    exact ContinuousLinearMap.ext (fun v => DFunLike.congr_fun e (v, 0))

lemma ProductAtHeight.regular_localDegree (b : ProductAtHeight a t) {x} (hx : x ∈ p.sites) :
    Regular a.w M.interiorDepth (M.body.innerCollar (x, t)) ∧
    localDegree M.inside.orientation.neg a.w (M.body.innerCollar (x, t))
      (derivAt M.inside.toOpenManifold R M.interiorDepth (M.body.innerCollar (x, t))) =
        boundarySign M.orientedBoundary p x := by
  let f := derivAt (collar M) M.inside.toOpenManifold M.body.innerCollar (x, t)
  let z := M.body.innerCollar (x, t)
  let L := (a.w z).prod (derivAt M.inside.toOpenManifold R M.interiorDepth z)
  let T := (p.atSite x hx).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  obtain ⟨s, h⟩ := height_in_collar M (x, t)
  have g := b x
  rw [pullFrame_eq, pullFrame_eq, d_fst] at g
  change (a.w z).comp f = (p.w x).comp _ at g
  rw [FramedPoints.w, dite_eq_left hx] at g
  have mat : L.comp f = T.toContinuousLinearMap :=
    ContinuousLinearMap.ext (fun v =>
      Prod.ext (DFunLike.congr_fun g v) (DFunLike.congr_fun h v))
  have e := (collar_reverses_orientation M).pointwise (x, t)
  have loc : LocalDiffeoAt (collar M) M.inside.toOpenManifold M.body.innerCollar (x, t) := e.regular
  refine ⟨⟨s, ?_⟩, ?_⟩
  · refine (loc.bij.of_comp_iff L).mp ?_
    change Bijective (L.comp f)
    rw [mat]; exact T.bijective
  · refine (orientationSign_comp_positive (loc.smoothAt.positive_iff.mp e) L
        modelOrientation).symm.trans ?_
    erw [mat]
    exact orientationSign_product (Y := M.orientedBoundary) p hx t

lemma ProductAtHeight.levelSet_eq (b : ProductAtHeight a t) :
    levelSet a.w M.interiorDepth t = (fun x => M.body.innerCollar (x, t)) '' p.sites := by
  refine Subset.antisymm ?_ ?_
  · rintro z ⟨hz, e⟩
    obtain ⟨x, u, rfl⟩ := M.interiorDepth_low (e.trans_lt t.prop.2)
    rw [M.interiorDepth_innerCollar] at e
    obtain rfl : u = t := Subtype.ext e
    exact ⟨x, (b.mem_support_iff x).mp hz, rfl⟩
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨(b.mem_support_iff x).mpr hx, M.interiorDepth_innerCollar ..⟩

lemma ProductAtHeight.cut (b : ProductAtHeight a t) : Cut a.w M.interiorDepth t where
  regularFrame := regularFrameAt_tangle _
  continuous := M.interiorDepth_continuous
  compact :=
    (M.compact_deep a.relCompact.2 t.prop.1).of_isClosed_subset
      (a.relCompact.1.inter (isClosed_Ici.preimage M.interiorDepth_continuous))
      (fun x hx => ⟨subset_closure (mem_image_of_mem _ hx.1), hx.2⟩)
  regular := by
    rw [b.levelSet_eq]
    rintro _ ⟨x, hx, rfl⟩
    exact (b.regular_localDegree hx).1

end Tangle.OrientedCut
open Tangle.OrientedCut

theorem Skein.TangleCategory.Tangle.boundary_zero {M : Manifold.Collars.CollaredPiece 2}
    {p : BoundaryPoints M} (a : TangleCategory.Tangle M p) :
    charge (Y := M.orientedBoundary) p = 0 := by
  obtain ⟨d, h⟩ := a.collar
  obtain ⟨t, ht⟩ := Manifold.Collars.exists_smaller d.prop.1
  have b : ProductAtHeight a t := fun x => h (x, t) ht
  have f := b.cut.sum_localDegree_eq_zero M.inside.orientation.neg
  have i : Injective (fun x => M.body.innerCollar (x, t)) :=
    fun _ _ h => congrArg Prod.fst (M.innerCollar_embedding.injective h)
  rw [b.levelSet_eq, finsum_mem_image i.injOn, finsum_mem_coe_finset] at f
  exact Eq.trans (Finset.sum_congr rfl (fun _ hx => (b.regular_localDegree hx).2.symm)) f

namespace Tangle.OrientedCut

variable {n : ℕ}

lemma positive_leftCollar :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.openIntervalOrientation
      Manifold.Orientation.bandOrientation ClosedBand.innerLeft :=
  Manifold.Orientation.positive_band_val.of_comp_left Subtype.val_injective
    (Manifold.Orientation.positive_pos_val.comp (Manifold.Orientation.positive_real
          (f := fun x => x - 1) (by fun_prop) (by simp)))

lemma negative_rightCollar :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.openIntervalOrientation
      Manifold.Orientation.bandOrientation.neg ClosedBand.innerRight :=
  Manifold.Orientation.positive_band_val.neg.of_comp_left Subtype.val_injective
    (Manifold.Orientation.positive_pos_val.comp (Manifold.Orientation.negative_real
          (f := fun x => -(x - 1)) (by fun_prop) (by simp)))

lemma positive_boundary {A : OpenManifold n} (Y : Manifold.Collars.OrientedManifold n)
    {u : Orientation.Field A}
    (f : A.X → Y.cylinder.orientedBoundary.X)
    (reg : A.atlas.LocalDiffeo Y.cylinder.orientedBoundary.atlas f)
    (h : Manifold.Orientation.PreservesOrientation (Manifold.Orientation.rightFirst u
          Manifold.Orientation.openIntervalOrientation)
        (Manifold.Orientation.rightFirst Y.orientation Manifold.Orientation.bandOrientation).neg
      (Y.cylinder.body.innerCollar ∘ Prod.map f id)) :
    Manifold.Orientation.PreservesOrientation u Y.cylinder.orientedBoundary.orientation f := by
  have r :
      Manifold.Orientation.PreservesOrientation (Manifold.Orientation.rightFirst
          Y.cylinder.orientedBoundary.orientation Manifold.Orientation.openIntervalOrientation)
      Y.cylinder.inside.orientation.neg Y.cylinder.body.innerCollar := by
    rw [← Manifold.Orientation.withOpenInterval_eq]
    exact (Manifold.Orientation.positive_innerCollar Y.cylinder.cell.toRegionOver
        Y.cylinder.inside.orientation).negR
  have e :
      Y.cylinder.inside.orientation = Manifold.Orientation.rightFirst Y.orientation
        Manifold.Orientation.bandOrientation :=
    Eq.trans (show Y.cylinder.inside.orientation = Manifold.Orientation.withBand Y.orientation from AtlasOrientation.ext rfl) (Manifold.Orientation.withBand_eq _)
  erw [e] at r
  have p := r.of_comp_left Y.cylinder.innerCollar_embedding.injective h
  let t : OpenUnit := ⟨1/2, by norm_num⟩
  exact Manifold.Orientation.positive_of fun x => (p.pointwise (x, t)).of_prod_left
    ((Manifold.Orientation.PreservesOrientation.identity Manifold.Orientation.openIntervalOrientation).pointwise t) (reg x)

end Tangle.OrientedCut

variable {n : ℕ}

theorem Manifold.Collars.negative_cylinder_inl (Y : Manifold.Collars.OrientedManifold n) :
    Manifold.Orientation.PreservesOrientation Y.orientation.neg
      Y.cylinder.orientedBoundary.orientation Sum.inl := by
  apply positive_boundary Y _ (Y.atlas.localDiffeo_inl Y.atlas)
  have e : Y.cylinder.body.innerCollar ∘ Prod.map Sum.inl id = Prod.map id ClosedBand.innerLeft :=
    funext fun x => Y.cylinder.interiorInclusion_embedding.injective (Y.cylinder.body.map_innerCollar (Sum.inl x.1, x.2))
  erw [e, Manifold.Orientation.rightFirst_neg_left]
  exact ((Manifold.Orientation.PreservesOrientation.identity Y.orientation).prod
      positive_leftCollar).neg

theorem Manifold.Collars.positive_cylinder_inr (Y : Manifold.Collars.OrientedManifold n) :
    Manifold.Orientation.PreservesOrientation Y.orientation Y.cylinder.orientedBoundary.orientation
      Sum.inr := by
  apply positive_boundary Y _ (Y.atlas.localDiffeo_inr Y.atlas)
  have e : Y.cylinder.body.innerCollar ∘ Prod.map Sum.inr id = Prod.map id ClosedBand.innerRight :=
    funext fun x => Y.cylinder.interiorInclusion_embedding.injective (Y.cylinder.body.map_innerCollar (Sum.inr x.1, x.2))
  erw [e, ← Manifold.Orientation.rightFirst_neg_right]
  exact (Manifold.Orientation.PreservesOrientation.identity Y.orientation).prod negative_rightCollar

namespace Tangle.OrientedCut

variable {Y : Manifold.Collars.OrientedManifold 2}

lemma boundarySign_neg (p : Configuration Y) {x} (hx : x ∈ p.sites) :
    boundarySign Y.neg p x = -boundarySign Y p x := by
  rw [← orientationSign_boundary (Y := Y.neg) p hx, ← orientationSign_boundary (Y := Y) p hx]
  exact orientationSign_neg Y.atlas.dim _ _ (frame_bijective p hx)

lemma boundarySign_map {Z : Manifold.Collars.OrientedManifold 2} {p : Configuration Y}
    {q : Configuration Z} {f : Y.X → Z.X} {x}
    (h : Manifold.Orientation.PreservesOrientationAt Y.orientation Z.orientation f x)
    (hx : x ∈ p.sites) (hy : f x ∈ q.sites)
    (e : q.atSite (f x) hy = (AtlasOrientation.derivativeEquiv h.regular).symm.trans
        (p.atSite x hx)) :
    boundarySign Z q (f x) = boundarySign Y p x := by
  let c := AtlasOrientation.derivativeEquiv h.regular
  have m : OrientedIso (Y.orientation.field x) (Z.orientation.field (f x)) c :=
    ⟨_, rfl, h.preserves⟩
  have a : (q.w (f x)).comp c.toContinuousLinearMap = p.w x := by
    rw [FramedPoints.w, FramedPoints.w, dite_eq_left hy, dite_eq_left hx, e]
    exact ContinuousLinearMap.ext (fun v => congrArg (p.atSite x hx) (c.symm_apply_apply v))
  rw [← orientationSign_boundary q hy, ← orientationSign_boundary p hx,
      ← orientationSign_comp_positive m, a]

end Tangle.OrientedCut

variable {Y : Manifold.Collars.OrientedManifold 2}

theorem Skein.TangleCategory.charge_ends (p q : Configuration Y) :
    charge (Y := Y.cylinder.orientedBoundary) (p.ends q) = -charge (Y := Y) p +
      charge (Y := Y) q := by
  change ∑ z ∈ p.sites.disjSum q.sites, boundarySign Y.cylinder.orientedBoundary (p.ends q) z =
    -(∑ x ∈ p.sites, boundarySign Y p x) + ∑ x ∈ q.sites, boundarySign Y q x
  erw [Finset.sum_disjSum, ← Finset.sum_neg_distrib]
  refine congrArg₂ (·+·) (Finset.sum_congr rfl (fun x hx => ?_))
    (Finset.sum_congr rfl (fun x hx => ?_))
  · rw [← boundarySign_neg p hx]
    exact boundarySign_map (Y := Y.neg) (p := p)
      (Z := Y.cylinder.orientedBoundary) (q := p.ends q) ((Manifold.Collars.negative_cylinder_inl Y).pointwise x) hx (Finset.inl_mem_disjSum.mpr hx) rfl
  · exact boundarySign_map ((Manifold.Collars.positive_cylinder_inr Y).pointwise x) hx
      (Finset.inr_mem_disjSum.mpr hx) rfl

theorem Skein.TangleCategory.CylinderTangle.charge_eq {p q : Configuration Y}
    (a : CylinderTangle p q) :
    charge (Y := Y) p = charge (Y := Y) q := by
  have h := Tangle.boundary_zero a
  rw [charge_ends] at h
  omega

end

end OAI.Geometry
