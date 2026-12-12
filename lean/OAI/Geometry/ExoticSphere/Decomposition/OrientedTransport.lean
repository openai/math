import OAI.Geometry.ExoticSphere.Decomposition.CorridorTransport
import OAI.Geometry.ExoticSphere.Decomposition.FilledPrisms

/-!
On a sufficiently narrow corridor the page transport varies continuously and preserves the required
interior orientations.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

namespace Decomposition.Western.Transport
open Decomposition
open Manifold.Gluing Manifold.Cutting
open Set Function Filter _root_.Topology
open Incidence _root_.OAI.Geometry.ExoticSphere.Lattice Manifold.TorusGluing
open Lattice.AttachingRegions
open Manifold.Surface Manifold.TangentOrientation
open Sum (inl inr)
open Manifold.Surface.RiemannSphere Lattice.DoubleCover Lattice.Pants Lattice.CollarWidth
open scoped _root_.Manifold ContDiff

lemma norm_lower_of_mem_infinityChart (z) (t : openDisk chartRadius) (e : ofComplex z =
      infinityDisk.infinityChart.map t) :
    7 ≤ ‖z‖ := by
  let y := (infinityDisk.planeChart 0).map t
  change ofComplex z = ofReciprocal y at e
  have n : y ≠ 0 := by
    intro h; rw [h, ofReciprocal_zero] at e; exact ofComplex_ne_infty z e
  have k := (infinityDisk.mem_range_planeChart 0 y).mp (mem_range_self t)
  rw [sub_zero] at k
  change ‖y‖ < 1/16 * (3/2) at k
  rw [isOpenEmbedding_ofComplex.injective (e.trans (ofReciprocal_eq_ofComplex_inv y n)), norm_inv,
    ← one_div, le_div_iff₀ (norm_pos_iff.mpr n)]
  linarith

variable {v w : PageParameter} {p q : BasePants} {f : ℂ → ℂ}

lemma MovesHoles.mark_low (h : MovesHoles w v f) (i) (z) (t : openDisk chartRadius)
    (e : ofComplex z = (punctureDisk.affineChart (centers w i)).map t) :
    ofComplex (f z) = (punctureDisk.affineChart (centers v i)).map t := by
  change ofComplex z = ofComplex (centers w i + epsilon • t.val) at e
  rw [isOpenEmbedding_ofComplex.injective e, h.bump]
  · rfl
  have k := mem_openDisk.mp t.prop
  rw [norm_smul, Real.norm_of_nonneg (by norm_num [epsilon])]
  unfold chartRadius at k
  unfold epsilon
  linarith

lemma MovesHoles.mark_fwd (h : MovesHoles w v f) (z i) (t : openDisk chartRadius)
    (e : ofComplex z = ((slice w).chart i).map t) :
    ofComplex (f z) = ((slice v).chart i).map t := by
  fin_cases i
  · exact h.mark_low 0 z t e
  · exact h.mark_low 1 z t e
  · exact h.mark_low 2 z t e
  rw [h.fixed z (norm_lower_of_mem_infinityChart z t e)]
  exact e

lemma MovesHoles.mark (h : MovesHoles w v f) (z i) (t : openDisk chartRadius) :
    ofComplex (f z) = ((slice v).chart i).map t ↔ ofComplex z = ((slice w).chart i).map t := by
  refine ⟨fun e => ?_, h.mark_fwd _ _ _⟩
  have r := h.inverse.mark_fwd _ _ _ e
  rwa [leftInverse_invFun h.bij.1 z] at r

lemma MovesHoles.mem_hole_iff (h : MovesHoles w v f) (z i) :
    ofComplex (f z) ∈ ((slice v).chart i).openImage ↔ ofComplex z ∈
      ((slice w).chart i).openImage := by
  constructor
  · rintro ⟨t, ht, e⟩
    exact ⟨t, ht, ((h.mark ..).mp e.symm).symm⟩
  · rintro ⟨t, ht, e⟩
    exact ⟨t, ht, ((h.mark ..).mpr e.symm).symm⟩

lemma MovesHoles.region (h : MovesHoles w v f) (z) :
    ofComplex (f z) ∈ (slice v).complement ↔ ofComplex z ∈ (slice w).complement := by
  rw [DiskFamily.complement, DiskFamily.complement, mem_compl_iff, mem_compl_iff, mem_iUnion,
      mem_iUnion]
  exact not_congr (exists_congr (h.mem_hole_iff _))

/-- Page region over base point. -/
def inFiber (p : BasePants) (z : ℂ) := (p, ofComplex z) ∈ diskFamily.exterior

lemma leaf_inFiber (w) (x) : inFiber (project w) (pageCoords w x) :=
  (in_slice ..).mp ((pageCoords_land ..).symm ▸ x.prop)

lemma inFiber_leaf (w z) (h : inFiber (project w) z) :
    z ∈ range (pageCoords w) :=
  ⟨⟨ofComplex z, (in_slice ..).mpr h⟩, affineCoord_ofComplex z⟩

lemma TransportsPage.carries (h : TransportsPage p q f) (z) :
    inFiber q (f z) ↔ inFiber p z := by
  obtain ⟨_, _, rfl, rfl, k⟩ := h
  exact (in_slice ..).symm.trans ((k.region z).trans (in_slice ..))

namespace MovesHoles

def move (h : MovesHoles w v f) (x : (slice w).complement) : (slice v).complement :=
  ⟨ofComplex (f (pageCoords w x)), (h.region _).mpr ((pageCoords_land ..).symm ▸ x.prop)⟩

lemma move_read (h : MovesHoles w v f) (x) :
    pageCoords v (h.move x) = f (pageCoords w x) := affineCoord_ofComplex _

lemma move_con (h : MovesHoles w v f) : Continuous h.move :=
  (isOpenEmbedding_ofComplex.continuous.comp
      ((IsLocalDiffeomorph.contMDiff h.pos.regular).continuous.comp
    (pageCoords_emb w).continuous)).subtype_mk _

def point (h : MovesHoles w v f) : (pageOf w).X ≃ₜ (pageOf v).X where
  toFun := h.move
  invFun := h.inverse.move
  left_inv x := by
    apply (pageCoords_emb w).injective
    rw [move_read, move_read, leftInverse_invFun h.bij.1 _]
  right_inv x := by
    apply (pageCoords_emb v).injective
    rw [move_read, move_read, rightInverse_invFun h.bij.2 _]
  continuous_toFun := h.move_con
  continuous_invFun := h.inverse.move_con

lemma point_cuff (h : MovesHoles w v f) (x t) :
    h.point ((pageOf w).body.collar.map (x, t)) =
      (pageOf v).body.collar.map (x, t) :=
  Subtype.ext (h.mark_fwd _ x.1 _ (pageCoords_land ..))

lemma safe (h : MovesHoles w v f) (x) :
    h.point ((pageOf w).body.inner.f x) ∈ range (pageOf v).body.inner.f := by
  rw [(pageOf v).body.mem_inner_iff]
  rintro ⟨y, e⟩
  exact (pageOf w).body.inner_not_boundary x ⟨y, h.point.injective ((h.point_cuff y 0).trans e)⟩

def fiber (h : MovesHoles w v f) :=
  (pageOf v).body.inner.pull _ h.safe

lemma fiber_read (h : MovesHoles w v f) (x) :
    (pageOf v).body.inner.f (h.fiber x) =
      h.point ((pageOf w).body.inner.f x) :=
  (pageOf v).body.inner.map_pull _ _

lemma fiber_inside (h : MovesHoles w v f) :
    pageInteriorCoords v ∘ h.fiber = f ∘ pageInteriorCoords w :=
  funext fun x =>
    (congrArg _ (h.fiber_read x)).trans (h.move_read _)

def pageEquiv (h : MovesHoles w v f) : PageEquiv w v where
  point := h.point
  fiber := h.fiber
  read := h.fiber_read
  cuff := h.point_cuff
  pos := by
    apply (page_positive v).of_comp_left ((pageCoords_emb v).injective.comp
      (pageOf v).body.inner.open_emb.injective)
    rw [fiber_inside]
    exact (page_positive w).comp h.pos

end MovesHoles

end Decomposition.Western.Transport

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

namespace Decomposition.Western.Transport
open Decomposition
open Manifold.Gluing Manifold.Cutting
open Set Function Filter _root_.Topology
open Incidence _root_.OAI.Geometry.ExoticSphere.Lattice Manifold.TorusGluing
open Lattice.AttachingRegions
open Manifold.Surface Manifold.TangentOrientation
open Sum (inl inr)
open Manifold.Surface.RiemannSphere Lattice.DoubleCover Lattice.Pants Lattice.CollarWidth
open scoped _root_.Manifold ContDiff

open PlanarSection

def ValidWidth (R : CorridorWidth) :=
  ∀ c (v : Band), |v.val| ≤ R.radius → TransportAt c v

namespace ValidWidth
variable {R : CorridorWidth} (h : ValidWidth R)

include h in
lemma transportAt (c) (v : R.strip) : TransportAt c (R.height v) :=
  h c _ (abs_lt.mpr v.prop).le

def routes : PageTransport R where
  pageEquiv c v := (h.transportAt c v).movesHoles.pageEquiv
  axis c x := by
    have e := (h.transportAt c R.center).movesHoles.move_read x
    exact iff_of_eq (congrArg (· = 0)
      ((congrArg Complex.im e).trans (comparison_axis c _)))

def lower (R : CorridorWidth) (x : R.strip × ℂ) :=
  (x.1, middleTransport (R.height x.1) x.2)

def upper (R : CorridorWidth) (c) (x : R.strip × ℂ) :=
  (x.1, outerTransport c (R.height x.1) x.2)

def comparisonFamily (R : CorridorWidth) (c) (x : R.strip × ℂ) :=
  (x.1, comparison c (R.height x.1) x.2)

lemma over_pos {n} {S : OpenManifold n} (u : Orientation.Field S) (f : S.X × ℂ → ℂ)
    (sm : ∀ z, SmoothComplexAt (S.prod smoothPlane) f z)
    (pos : ∀ v, Manifold.Orientation.PreservesOrientation Manifold.Orientation.complexOrientation
        Manifold.Orientation.complexOrientation (fun z => f (v, z))) :
    Manifold.Orientation.PreservesOrientation (Manifold.Orientation.rightFirst u
        Manifold.Orientation.complexOrientation) (Manifold.Orientation.rightFirst u
        Manifold.Orientation.complexOrientation) (Skein.FramedFamily.over f) :=
  Manifold.Orientation.positive_of fun ⟨v, z⟩ =>
    (Manifold.Orientation.positiveAt_over_iff (Skein.FramedFamily.smoothAt_of_global
          (A := S.prod smoothPlane) (B := smoothPlane) (f := f) sm _)).mpr ((pos v).pointwise z)

abbrev productOrientation (R : CorridorWidth) :=
  Manifold.Orientation.rightFirst R.orientation Manifold.Orientation.complexOrientation

lemma lower_pos (R : CorridorWidth) :
    Manifold.Orientation.PreservesOrientation (productOrientation R) (productOrientation R)
      (lower R) :=
  over_pos R.orientation (fun x => middleTransport (R.height x.1) x.2)
    (fun x => transportAlongCurve_smooth (S := R.interval.prod smoothPlane) (z := Prod.snd)
      (v := fun x => ClosedBand.into (R.height x.1))
      ((IsLocalDiffeomorphAt.contMDiffAt (R.val_reg _)).comp x
        (Skein.FramedFamily.smoothAt_fst (A := R.interval) (B := smoothPlane)).atPoint)
      Skein.FramedFamily.smoothAt_snd.atPoint)
    (fun v => (transportAlongCurve_transportsPage (ClosedBand.into (R.height v))).pos)

include h in
lemma upper_pos (c) :
    Manifold.Orientation.PreservesOrientation (productOrientation R) (productOrientation R)
      (upper R c) :=
  over_pos R.orientation (fun x => outerTransport c (R.height x.1) x.2)
    (fun x => transportFromCuff_smooth (S := R.interval.prod smoothPlane) (z := Prod.snd)
      (θ := fun x => baseAngle c x.1.val) (r := fun _ => upperEnd)
      c (h.transportAt c x.1).extendsSmoothly
      ((IsLocalDiffeomorphAt.contMDiffAt ((R.angle_pos c).regular _)).comp x
        (Skein.FramedFamily.smoothAt_fst (A := R.interval) (B := smoothPlane)).atPoint)
      contMDiffAt_const Skein.FramedFamily.smoothAt_snd.atPoint)
    (fun v => (transportFromCuff_transportsPage c (angleChart c (R.height v), upperEnd)).pos)

include h in
lemma comparisonFamily_pos (c) :
    Manifold.Orientation.PreservesOrientation (Manifold.Orientation.leftFirst R.orientation
        Manifold.Orientation.complexOrientation)
    (Manifold.Orientation.leftFirst R.orientation Manifold.Orientation.complexOrientation)
      (comparisonFamily R c) := by
  rw [Manifold.Orientation.leftFirst, Manifold.Orientation.withSign_yes _ (by decide)]
  have inj : Injective (upper R c) := by
    rintro ⟨v, x⟩ ⟨w, y⟩ e
    obtain ⟨rfl, b⟩ := Prod.mk.inj e
    exact Prod.ext rfl ((transportFromCuff_transportsPage c _).bij.1 b)
  apply (h.upper_pos c).of_comp_left inj
  rw [show upper R c ∘ comparisonFamily R c = lower R from
    funext fun _ => Prod.ext rfl (outerTransport_comparison ..)]
  exact lower_pos R

lemma raw_read (c) (z : R.strip × middlePage.X) :
    (h.routes.unfilledMap c z).val =
      (baseAngle c z.1.val, comparison c (R.height z.1) (pageCoords middle z.2)) :=
  Prod.ext rfl ((h.transportAt c z.1).movesHoles.move_read z.2)

lemma raw_con (c) : Continuous (h.routes.unfilledMap c) := by
  apply IsEmbedding.subtypeVal.continuous_iff.mpr
  rw [show Subtype.val ∘ _ = _ from funext (h.raw_read c)]

  exact ((((IsLocalDiffeomorph.contMDiff (R.angle_pos c).regular).continuous).prodMap
        continuous_id).comp
    (IsLocalDiffeomorph.contMDiff (h.comparisonFamily_pos c).regular).continuous).comp
      (continuous_id.prodMap (pageCoords_emb middle).continuous)

lemma pattern_pos (c) :
    Manifold.Orientation.PreservesOrientation (a := R.interval.prod middlePage.body.inner.domain)
      R.productOrientation
      (Manifold.Orientation.leftFirst (cond c Manifold.Orientation.circleOrientation.neg
            Manifold.Orientation.circleOrientation) Manifold.Orientation.complexOrientation)
      (interiorCoords c ∘ h.routes.unfilledInteriorMap c) := by
  let spin := (fun v : R.strip => baseAngle c v.val)
  have e : interiorCoords c ∘ h.routes.unfilledInteriorMap c =
      (Prod.map spin id ∘ comparisonFamily R c) ∘ Prod.map id (pageInteriorCoords middle) := by
    funext z
    change ((unfilledPage c).body.inner.f (h.routes.unfilledInteriorMap c z)).val = _
    rw [h.routes.unfilledMap_inside_read, h.raw_read]
    rfl
  rw [e]
  exact ((Manifold.Orientation.PreservesOrientation.identity R.orientation).leftProd
      (page_positive middle)).comp
    ((h.comparisonFamily_pos c).comp ((R.angle_pos c).leftProd (Manifold.Orientation.PreservesOrientation.identity _)))

def orientedTransport : OrientedTransport R where
  toPageTransport := h.routes
  regularTransport := {
    con := h.raw_con
    orientedInterior := by
      rintro (_|_)
      · exact (interiorCoords_pos false).of_comp_left (interiorCoords_emb false).injective
          (h.pattern_pos false)
      · apply (interiorCoords_pos true).neg.of_comp_left (interiorCoords_emb true).injective
        rw [← Manifold.Orientation.leftFirst_neg_left]
        exact h.pattern_pos true }

end ValidWidth
end Decomposition.Western.Transport

end

end OAI.Geometry.ExoticSphere
