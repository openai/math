import OAI.Geometry.ExoticSphere.Decomposition.WesternFilling
import OAI.Geometry.ExoticSphere.Decomposition.WesternPieces
import OAI.Geometry.Manifold.Collars.DiffeoFamily
import OAI.Geometry.Manifold.Collars.PrismFaces
import OAI.Geometry.Manifold.Gluing.RoundingGerms

/-!
A change of collar height aligns the full side of the western prism with the band used for filling.
The other sides remain fixed.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

namespace Decomposition.Western
open Decomposition
open Manifold.Gluing Manifold.Cutting
open Set Function Filter _root_.Topology
open Manifold.TangentOrientation
open Sum (inl inr)
namespace Filling
open _root_.OAI.Geometry.ExoticSphere.Lattice Manifold.TorusGluing
open Manifold.Surface
open Lattice.WestDecomposition Lattice.HorizontalFace Lattice.Pants Lattice.Surgery
  Lattice.SolidTorus
open Lattice.WestDecomposition.WestCut Lattice.WestDecomposition.WestCut.CutPullback
  Manifold.Gluing.Corner.InteriorCut

abbrev unfilledPrism := Manifold.Collars.RoundedPrism.prism (unfilledPage true)

namespace Unfilled
open Lattice.WestDecomposition.IdentifyC Manifold.Gluing.CollaredCylinder
  Manifold.Gluing.CollaredCylinder.Capping Manifold.Gluing.RoundingGerms

abbrev edgeEquiv :=
  (Capping.boundaryDiffeo freeBoundary smoothTorus).trans
    (SmoothStructure.sumCongr _ _ portEquiv portEquiv)

abbrev sideEquiv :=
  (sumHomeomorph freeBoundary smoothTorus).trans
    (portEquiv.toHomeomorph.prodCongr (Homeomorph.refl ↑ClosedBand))

abbrev faceEquiv :=
  (Homeomorph.refl (HorizontalFace.region Pants.C ⊕ HorizontalFace.region Pants.C)).trans
    (Homeomorph.sumCongr (Homeomorph.refl _) (Homeomorph.refl _))

lemma sideEquivSuit :
    ((Cylinder.manifold smoothTorus).sum (Cylinder.manifold freeBoundary)).PreservesCollar
    (Cylinder.manifold (unfilledPage true).bd) edgeEquiv sideEquiv :=
  (CollaredCylinder.Capping.sum_preservesCollar freeBoundary smoothTorus).trans
    (CollaredCylinder.preservesCollar portEquiv)

lemma faceEquivSuit : (endManifold markedCusp).PreservesCollar
    ((unfilledPage true).body.sum (unfilledPage true).body) edgeEquiv faceEquiv :=
  ((markedCusp.sum markedCusp).transfer_preservesCollar
      (Capping.boundaryDiffeo freeBoundary smoothTorus).symm
      (Homeomorph.refl _)).symm.trans
    (marked_compatible.sum marked_compatible)

lemma compatible_germs :
    CompatibleGerms (splitCylinder markedCusp) (CollaredCylinder.corner (unfilledPage true).body)
    sideEquiv faceEquiv (Homeomorph.refl _) where
  red := Eventually.of_forall fun t x => by
    exact Prod.ext (marked_compatible.map_collar (sumHomeomorph freeBoundary smoothTorus x).1 t) rfl
  blue := Eventually.of_forall fun _ x => by cases x <;> rfl
  exists_innerDiffeo := ⟨Diffeomorph.refl .., fun _ => rfl⟩

local instance : CompactSpace (Cylinder.boundary (unfilledPage true).bd).X :=
  inferInstanceAs (CompactSpace ((unfilledPage true).bd.X ⊕ (unfilledPage true).bd.X))

def prismIdentification : CollaredEquiv originalPrism.overBoundary unfilledPrism.overBoundary where
  homeomorph := Homeomorph.refl _
  boundaryMap := ProductFilling.decomposition.glueDiffeo (Manifold.Collars.RoundedPrism.halves (unfilledPage true))
    sideEquivSuit.preservesGerm faceEquivSuit.preservesGerm
    ProductFilling.decomposition.smooth_gluedAtlas (Manifold.Collars.RoundedPrism.halves (unfilledPage true)).smooth_gluedAtlas
  preservesGerm := RoundingGerms.preservesGerm ProductFilling.decomposition (Manifold.Collars.RoundedPrism.halves (unfilledPage true)) Rounding.standard
    sideEquivSuit.preservesGerm faceEquivSuit.preservesGerm compatible_germs CornerMap.standard_flatAtAxes _ _
    ProductFilling.decomposition.smooth_gluedAtlas (Manifold.Collars.RoundedPrism.halves (unfilledPage true)).smooth_gluedAtlas

lemma identification_side (x) :
    prismIdentification.boundaryMap (ProductFilling.decomposition.i x) =
      (Manifold.Collars.RoundedPrism.halves (unfilledPage true)).i (sideEquiv x) :=
  CollarGluing.glueDiffeo_left ProductFilling.decomposition (Manifold.Collars.RoundedPrism.halves
      (unfilledPage true)) sideEquivSuit.preservesGerm faceEquivSuit.preservesGerm
    ProductFilling.decomposition.smooth_gluedAtlas (Manifold.Collars.RoundedPrism.halves
        (unfilledPage true)).smooth_gluedAtlas x

lemma identification_face (x) :
    prismIdentification.boundaryMap (ProductFilling.decomposition.j x) =
      (Manifold.Collars.RoundedPrism.halves (unfilledPage true)).j (faceEquiv x) :=
  CollarGluing.glueDiffeo_right ProductFilling.decomposition (Manifold.Collars.RoundedPrism.halves
      (unfilledPage true)) sideEquivSuit.preservesGerm faceEquivSuit.preservesGerm
    ProductFilling.decomposition.smooth_gluedAtlas (Manifold.Collars.RoundedPrism.halves
        (unfilledPage true)).smooth_gluedAtlas x

lemma trace (x t) :
    prismIdentification.boundaryMap (ProductFilling.decomposition.tube (x, t)) =
      (Manifold.Collars.RoundedPrism.halves (unfilledPage true)).tube (edgeEquiv x, t) := by
  rcases Band.pos_or_neg t with ⟨t,rfl⟩|⟨t,rfl⟩
  · rw [CollarGluing.tube_pos, CollarGluing.tube_pos, identification_face]
    exact congrArg _ (faceEquivSuit.map_collar x t)
  · rw [CollarGluing.tube_neg, CollarGluing.tube_neg, identification_side]
    exact congrArg _ (sideEquivSuit.map_collar x t)

open Manifold.Collars.Prism Lattice.WestDecomposition.ProductComparison

lemma label (x) : portEquiv (inr x) = fillingChart x :=
  realizes_portEquiv.map_chart (inr ()) x

lemma edgeEquivL (x) : edgeEquiv (inl (inl x)) = inl (fillingChart x) :=
  congrArg inl (label x)

lemma edgeEquivR (x) : edgeEquiv (inl (inr x)) = inr (fillingChart x) :=
  congrArg inr (label x)

lemma boundaryMap_side (x v) :
    prismIdentification.boundaryMap (ProductComparison.cutDecomposition.i (x, v)) =
      (Manifold.Collars.RoundedPrism.prismPresentation (unfilledPage true)).arc (fillingChart x,
          center v) := by
  rw [arc_center,
    show ProductComparison.cutDecomposition.i _ = _ from Corner.PartialGluing.remainingCut_left
      ProductFilling.decomposition
      ProductFilling.decomposition.smooth_gluedAtlas (x, v), identification_side]
  exact congrArg _ (Prod.ext (label x) rfl)

lemma boundaryMap_tube (e : End) (x t) :
    prismIdentification.boundaryMap (ProductComparison.cutDecomposition.tube (e.leg x, t)) =
      (Manifold.Collars.RoundedPrism.prismPresentation (unfilledPage true)).arc (fillingChart x,
          e.along t) := by
  rw [arc_along,
    show ProductComparison.cutDecomposition.tube _ = _ from Corner.PartialGluing.remainingCut_tube
      ProductFilling.decomposition
      ProductFilling.decomposition.smooth_gluedAtlas (e.leg x) t, trace]
  cases e
  · exact congrArg _ (Prod.ext (edgeEquivL x) rfl)
  · exact congrArg _ (Prod.ext (edgeEquivR x) rfl)

end Unfilled

abbrev UnfilledCut (N : Region 2) [CompactSpace N.boundary.X] :=
  Manifold.Collars.CornerSplitting lattice unfilledPrism oppositePrism N

abbrev FilledCut (N : Region 2) [CompactSpace N.boundary.X] :=
  Manifold.Collars.CornerSplitting heightSplitting.westPiece.region
    (Manifold.Collars.RoundedPrism.prism (orientedPage true)) (Manifold.Collars.RoundedPrism.prism
      (orientedPage false)) N

def fillingArc (x : smoothTorus.X) (s : Manifold.Collars.Prism.Wide) : unfilledPrism.X :=
  unfilledPrism.manifold.collar.boundary
    ((Manifold.Collars.RoundedPrism.prismPresentation (unfilledPage true)).arc (((0 : Fin 4), x),
          s))

variable {N : Region 2} [CompactSpace N.boundary.X]

/-- Identification of band and end germs in a joint. -/
structure AlignedCuff (j : UnfilledCut N) : Prop extends SeparatesFilling j where
  arc : ∀ x v, j.L.inclusion (fillingArc x (Manifold.Collars.Prism.center v)) =
    lattice.manifold.collar.boundary (boundaryCut.i (x, ClosedBand.neg v))
  top : ∀ᶠ t in 𝓝 (0 : Band), ∀ x,
    j.L.inclusion (fillingArc x (Manifold.Collars.Prism.End.top.along t)) =
      lattice.manifold.collar.boundary (boundaryCut.tube (inr x, t))
  bottom : ∀ᶠ t in 𝓝 (0 : Band), ∀ x,
    j.L.inclusion (fillingArc x (Manifold.Collars.Prism.End.bottom.along t)) =
      lattice.manifold.collar.boundary (boundaryCut.tube (inl x, t))

lemma matchesCuff {j : UnfilledCut N} (p : AlignedCuff j) :
    MatchesCuff j Unfilled.prismIdentification where
  toSeparatesFilling := p.toSeparatesFilling
  cuff x v := by
    rw [boundaryInLattice, Unfilled.prismIdentification.map_boundary, Unfilled.boundaryMap_side]
    exact p.arc (fillingShear.act x) v
  start_germ := by
    filter_upwards [p.top] with t h x
    erw [boundaryInLattice, Unfilled.prismIdentification.map_boundary,
        Unfilled.boundaryMap_tube .top x t]
    exact h _
  end_germ := by
    filter_upwards [p.bottom] with t h x
    erw [boundaryInLattice, Unfilled.prismIdentification.map_boundary,
        Unfilled.boundaryMap_tube .bottom x t]
    exact h _

structure ExtendsCut (j : UnfilledCut N) (k : FilledCut N) : Prop where
  agreesC : ∀ z w,
    k.L.inclusion ((fillingInclusion true).point z, w) = West.attachment.i (j.L.inclusion (z, w))
  solid : ∀ z w,
    k.L.inclusion (solidFilling.R.point z, w) = West.attachment.j (z, ClosedBand.neg w)
  agreesB : ∀ z w,
    k.R.inclusion ((fillingInclusion false).point z, w) = West.attachment.i (j.R.inclusion (z, w))
  left_seam (x t) : k.L.seamCollar x t = West.attachment.i (j.L.seamCollar x t)
  right_seam (x t) : k.R.seamCollar x t = West.attachment.i (j.R.seamCollar x t)

theorem AlignedCuff.exists_extension {j : UnfilledCut N} (p : AlignedCuff j) :
    ∃ k, ExtendsCut j k := by
  obtain ⟨k, a⟩ := (matchesCuff p).exists_compatibleFilling
  exact ⟨k, fun z w => a.unfilled (z, w), fun z w => a.solid (z, w),
    fun z w => a.still (z, w), a.left_seam, a.right_seam⟩

end Filling
end Decomposition.Western

end

end OAI.Geometry.ExoticSphere

/-! Through arclength of q. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

namespace Decomposition.Western
open Decomposition
open Manifold.Gluing Manifold.Cutting
open Set Function Filter _root_.Topology
open Manifold.TangentOrientation
open Sum (inl inr)
open Skein.FramedFamily
open scoped ContDiff _root_.Manifold

namespace Filling

lemma exists_heightProfile :
    ∃ g : Manifold.Collars.IncreasingDiffeo,
      (∀ x : ℝ, x ≤ -9/8 → g x = x) ∧
      (∀ x : ℝ, -17/16 ≤ x → g x = 1 + CollarShift.η (x-1)) := by
  let h : Manifold.Collars.IncreasingDiffeo :=
    ⟨CollarShift.η, CollarShift.smooth, CollarShift.deriv_pos, CollarShift.surjective⟩
  let p :=
    ((Manifold.Collars.IncreasingDiffeo.translate (-1)).trans h).trans
      (Manifold.Collars.IncreasingDiffeo.translate 1)
  obtain ⟨g, L, R⟩ := Manifold.Collars.IncreasingDiffeo.refl.splice' p
    (by norm_num : (-9/8 : ℝ) < -17/16)
    (by
      change -9/8 < CollarShift.η (-17/16 + -1) + 1
      rw [CollarShift.eta_affine (by norm_num)]
      norm_num [CollarShift.width])
  exact ⟨g, L, fun x hx => (R x hx).trans (add_comm _ _)⟩

def heightProfile : Manifold.Collars.IncreasingDiffeo := exists_heightProfile.choose

lemma heightProfileL (x) (h : x ≤ -9/8) : heightProfile x = x :=
  exists_heightProfile.choose_spec.1 _ h

lemma heightProfileR (x) (h : -17/16 ≤ x) :
    heightProfile x = 1 + CollarShift.η (x-1) :=
  exists_heightProfile.choose_spec.2 _ h

lemma heightProfileFar (x) (h : 7/4 ≤ x) : heightProfile x = x := by
  rw [heightProfileR _ (by linarith), CollarShift.eta_eq_self (by linarith)]
  ring

def interpolateProfile (t : ℝ) :=
  heightProfile.blend .refl (Real.smoothTransition t)
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma interpolateProfile_eq (t x) :
    interpolateProfile t x = (1-Real.smoothTransition t) * heightProfile x +
      Real.smoothTransition t * x :=
  rfl

lemma interpolateProfile_zero (x) : interpolateProfile 0 x = heightProfile x := by
  simp [interpolateProfile_eq]

lemma interpolateProfile_one (x) : interpolateProfile 1 x = x := by simp [interpolateProfile_eq]

lemma interpolateProfile_fix (t x) (h : heightProfile x = x) : interpolateProfile t x = x := by
  rw [interpolateProfile_eq, h]; ring

lemma interpolateProfile_smooth : ContDiff ℝ ∞ (fun p : ℝ × ℝ => interpolateProfile p.1 p.2) := by
  simp only [interpolateProfile_eq]
  have b := heightProfile.smooth
  exact ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul
    (b.comp contDiff_snd)).add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      contDiff_snd)

def heightIsotopy (t : ℝ) :
    Manifold.Collars.Prism.wideAtlas.Diffeo Manifold.Collars.Prism.wideAtlas :=
  (interpolateProfile t).restr
    (interpolateProfile_fix _ _ (heightProfileL (-2) (by norm_num)))
    (interpolateProfile_fix _ _ (heightProfileFar 2 (by norm_num)))

def heightChange : Manifold.Collars.Prism.wideAtlas.Diffeo Manifold.Collars.Prism.wideAtlas :=
  heightIsotopy 0

lemma heightChange_val (a) : (heightChange a).val = heightProfile a.val := interpolateProfile_zero _

lemma heightIsotopy_smooth (p) :
    SmoothAt (R.prod Manifold.Collars.Prism.wideManifold) Manifold.Collars.Prism.wideManifold
      (fun x => heightIsotopy x.1 x.2) p := by
  apply Eventually.of_forall
  intro x
  apply SmoothStructure.contMDiffAt_cancel_left (A :=
      (R.prod Manifold.Collars.Prism.wideManifold).atlas) (localDiffeo_val (-2) 2 _)
    Subtype.val_injective
  let B := R.prod Manifold.Collars.Prism.wideManifold
  let a (x : B.X) : ℝ := x.1
  let b (x : B.X) : ℝ := x.2.val
  have ds : SmoothAt B Manifold.Collars.Prism.wideManifold Prod.snd x := smoothAt_snd
  have df : SmoothAt B R Prod.fst x := smoothAt_fst
  have u : ContMDiffAt B.atlas.I 𝓘(ℝ, ℝ) ∞ a x := df.atPoint
  have v : ContMDiffAt B.atlas.I 𝓘(ℝ, ℝ) ∞ b x :=
    ((localDiffeo_val (-2) 2).contMDiff _).comp x ds.atPoint
  exact interpolateProfile_smooth.contMDiff.contMDiffAt.comp x (u.prodMk_space v)

variable {n : ℕ} (S : OpenManifold n)

def productIsotopy :
    Manifold.Collars.DiffeoFamily R (S.prod Manifold.Collars.Prism.wideManifold) where
  map t := Prod.map id (heightIsotopy t)
  bij t := bijective_id.prodMap (heightIsotopy t).toEquiv.bijective
  localDiffeo := by
    rintro ⟨t, x, w⟩
    apply SmoothAt.localDiffeoAt_over
    · have hw :
          SmoothAt (R.prod (S.prod Manifold.Collars.Prism.wideManifold))
            (S.prod Manifold.Collars.Prism.wideManifold)
          Prod.snd (t, x, w) := smoothAt_snd
      have ht :
          SmoothAt (R.prod (S.prod Manifold.Collars.Prism.wideManifold)) R Prod.fst (t, x, w) :=
            smoothAt_fst
      have pr := ht.pair hw.snd
      have iw := (heightIsotopy_smooth _).comp pr
      have h := hw.fst.pair iw
      exact h
    · exact (localDiffeoAt_id (A := S) (x := x)).prod
        (localDiffeoAt_diffeo (A := Manifold.Collars.Prism.wideManifold) (B := Manifold.Collars.Prism.wideManifold) (heightIsotopy t) w)

lemma productIsotopy_one (x) : (productIsotopy S).map (1 : ℝ) x = x :=
  Prod.ext rfl (Subtype.ext (interpolateProfile_one x.2.val))

lemma productIsotopy_small [CompactSpace S.X] : (productIsotopy S).CompactSupport := by
  let c : Set Manifold.Collars.Prism.Wide := Subtype.val ⁻¹' Icc (-9/8) (7/4)
  have k : IsCompact c :=
    IsEmbedding.subtypeVal.isCompact_iff.mpr (by
      unfold c
      rw [image_preimage_eq_of_subset]
      · exact isCompact_Icc
      · rintro v ⟨h, j⟩
        exact ⟨⟨v,by constructor <;> linarith⟩,rfl⟩)
  refine ⟨univ ×ˢ c, isCompact_univ.prod k, ?_⟩
  rintro t ⟨x, w⟩ h
  refine Prod.ext rfl (Subtype.ext (interpolateProfile_fix t w.val ?_))
  rcases le_total w.val (-9/8) with l|l
  · exact heightProfileL _ l
  exact heightProfileFar _ (le_of_not_ge fun u => h ⟨trivial, l, u⟩)

end Filling
end Decomposition.Western

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

namespace Decomposition.Western
open Decomposition
open Manifold.Gluing Manifold.Cutting
open Set Function Filter _root_.Topology
open Manifold.TangentOrientation
open Sum (inl inr)
namespace Filling
open _root_.OAI.Geometry.ExoticSphere.Lattice Manifold.TorusGluing
open Manifold.Surface
open Lattice.WestDecomposition Lattice.HorizontalFace Lattice.Pants Lattice.Surgery
  Lattice.SolidTorus
open Lattice.WestDecomposition.WestCut Lattice.WestDecomposition.WestCut.CutPullback
  Manifold.Gluing.Corner.InteriorCut

abbrev unfilledPresentation := Manifold.Collars.RoundedPrism.prismPresentation (unfilledPage true)

def surgeryCuff (x : smoothTorus.X) : (unfilledPage true).bd.X :=
  ((0 : Fin 4), x)

lemma qLoc : smoothTorus.atlas.LocalDiffeo (unfilledPage true).bd.atlas surgeryCuff :=
  (Parametrization.copies (Fin 4)).chart_local 0

lemma qInj : Injective surgeryCuff :=
  fun _ _ h => (Prod.mk.inj h).2

abbrev arcDomain := smoothTorus.prod Manifold.Collars.Prism.wideManifold

def cuffArc : arcDomain.X → unfilledPrism.boundary.X :=
  unfilledPresentation.arc ∘ Prod.map surgeryCuff id

lemma cuffArcLoc : arcDomain.atlas.LocalDiffeo unfilledPrism.boundary.atlas cuffArc :=
  SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod qLoc
      Manifold.Collars.Prism.wideAtlas.id_local) unfilledPresentation.arc_local

lemma cuffArcInj : Injective cuffArc :=
  unfilledPresentation.arc_injective.comp (qInj.prodMap injective_id)

local instance : CompactSpace smoothTorus.X :=
  inferInstanceAs (CompactSpace (Circle × Circle))

def boundaryIsotopy :=
  (productIsotopy smoothTorus).extend cuffArc cuffArcLoc cuffArcInj (productIsotopy_small _)

lemma boundaryIsotopy_done : ∀ x, boundaryIsotopy.map (1 : ℝ) x = x :=
  Manifold.Collars.DiffeoFamily.extend_done _ _ _ _ _ _ (productIsotopy_one _)

def cutoffIsotopy := boundaryIsotopy.cutoff boundaryIsotopy_done

def prismChange : CollaredEquiv unfilledPrism.overBoundary unfilledPrism.overBoundary :=
  ⟨_, cutoffIsotopy.family 0, cutoffIsotopy.preservesGerm
    ⟨1/2,by constructor <;> norm_num⟩ unfilledPrism.manifold⟩

lemma prismChange_cuffArc (x s) :
    prismChange.boundaryMap (cuffArc (x, s)) = cuffArc (x, heightChange s) :=
  Manifold.Collars.DiffeoFamily.extend_at (productIsotopy smoothTorus) cuffArc cuffArcLoc cuffArcInj
    (productIsotopy_small _) (0 : ℝ) (x, s)

lemma prismChange_off (y : unfilledPrism.boundary.X) (h : y ∉ range cuffArc) :
    prismChange.boundaryMap y = y :=
  Manifold.Collars.DiffeoFamily.extend_off (productIsotopy smoothTorus) cuffArc cuffArcLoc
    cuffArcInj (productIsotopy_small _) (0 : ℝ) h

lemma prismChange_fillingArc (x s) :
    prismChange.homeomorph (fillingArc x s) = fillingArc x (heightChange s) :=
  (prismChange.map_boundary (cuffArc (x, s))).trans
    (congrArg unfilledPrism.manifold.collar.boundary (prismChange_cuffArc x s))

lemma prismChange_side (y) (h : y ∉ range surgeryCuff) (v) :
    prismChange.homeomorph ((unfilledPage true).body.collar.boundary y, v) =
      ((unfilledPage true).body.collar.boundary y, v) := by
  rw [← Manifold.Collars.RoundedPrism.prism_side, prismChange.map_boundary, prismChange_off]
  rintro ⟨⟨x, s⟩, e⟩
  have f := unfilledPresentation.arc_injective (show unfilledPresentation.arc (surgeryCuff x, s) = _
    from e.trans (unfilledPresentation.arc_center _ _).symm)
  exact h ⟨_, (Prod.mk.inj f).1⟩

abbrev surgeryCollar := CutCollar.collarC

lemma face_far (e : Manifold.Collars.Prism.End) (y) (h : y ∉ range surgeryCollar.map) :
    unfilledPresentation.face e y ∉ range cuffArc := by
  rintro ⟨⟨x, s⟩, hs⟩
  change unfilledPresentation.arc (surgeryCuff x, s) = _ at hs
  obtain ⟨⟨z, t⟩, rfl⟩ := (unfilledPresentation.face_mem_arc e y).mp ⟨_, hs⟩
  obtain rfl : surgeryCuff x = z := (Prod.mk.inj
    (unfilledPresentation.arc_injective (hs.trans (unfilledPresentation.arc_outer _ _ _).symm))).1
  exact h ⟨(x, t), rfl⟩

lemma top_fillingArc (x t) : (surgeryCollar.map (x, t), ClosedBand.left 0) =
    fillingArc x (Manifold.Collars.Prism.End.top.along (Band.pos t)) :=
  ((congrArg unfilledPrism.manifold.collar.boundary
    (unfilledPresentation.arc_outer .top (surgeryCuff x) t)).trans (Manifold.Collars.RoundedPrism.prism_top (unfilledPage true) _)).symm

lemma bottom_fillingArc (x t) : (surgeryCollar.map (x, t), ClosedBand.right 0) =
    fillingArc x (Manifold.Collars.Prism.End.bottom.along (Band.pos t)) :=
  ((congrArg unfilledPrism.manifold.collar.boundary
    (unfilledPresentation.arc_outer .bottom (surgeryCuff x) t)).trans (Manifold.Collars.RoundedPrism.prism_bottom (unfilledPage true) _)).symm

lemma heightChange_top (t) :
    heightChange (Manifold.Collars.Prism.End.top.along (Band.pos t)) =
      Manifold.Collars.Prism.End.top.along (Band.pos (CollarShift.shift t)) := by
  apply Subtype.ext
  rw [heightChange_val]
  change heightProfile (1 + t.val) = 1 + CollarShift.η t.val
  rw [heightProfileR _ (by linarith [t.prop.1]), add_sub_cancel_left]

lemma prismChange_top (y) :
    prismChange.homeomorph (y, ClosedBand.left 0) = (surgeryCollar.pushIn y,
        ClosedBand.left 0) := by
  by_cases h : y ∈ range surgeryCollar.map
  · obtain ⟨⟨x, t⟩, rfl⟩ := h
    rw [surgeryCollar.pushIn_apply, top_fillingArc, prismChange_fillingArc, heightChange_top,
        top_fillingArc]
  rw [show surgeryCollar.pushIn y = y from surgeryCollar.reparam_off h _]
  erw [← Manifold.Collars.RoundedPrism.prism_top (unfilledPage true) y, prismChange.map_boundary,
      prismChange_off]
  exact face_far .top y h

lemma prismChange_bottom (y) (h : y ∉ surgeryCollar.truncation CollarShift.minHeight) :
    prismChange.homeomorph (y, ClosedBand.right 0) = (y, ClosedBand.right 0) := by
  by_cases g : y ∈ range surgeryCollar.map
  · obtain ⟨⟨x, t⟩, rfl⟩ := g
    have ht : 1/8 < t.val :=
      lt_of_not_ge (mt (surgeryCollar.mem_truncation_iff CollarShift.minHeight x t).mpr h)
    rw [bottom_fillingArc, prismChange_fillingArc]
    refine congrArg _ (Subtype.ext ?_)
    rw [heightChange_val]
    exact heightProfileL _ (by change -(1+t.val) ≤ _; linarith)
  erw [← Manifold.Collars.RoundedPrism.prism_bottom (unfilledPage true) y, prismChange.map_boundary,
      prismChange_off]
  exact face_far .bottom y g

end Filling
end Decomposition.Western

end

end OAI.Geometry.ExoticSphere

/-! `FilledCut` is the joint upon surgery filling. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

namespace Decomposition.Western
open Decomposition
open Manifold.Gluing Manifold.Cutting
open Set Function Filter _root_.Topology
open Manifold.TangentOrientation
open Sum (inl inr)
namespace Filling
open _root_.OAI.Geometry.ExoticSphere.Lattice Manifold.TorusGluing
open Manifold.Surface
open Lattice.WestDecomposition Lattice.HorizontalFace Lattice.Pants Lattice.Surgery
  Lattice.SolidTorus
open Lattice.WestDecomposition.WestCut Lattice.WestDecomposition.WestCut.CutPullback
  Manifold.Gluing.Corner.InteriorCut

variable {N : Region 2} [CompactSpace N.boundary.X]

open Manifold.Gluing.CollarShift

def surgeryBand (x : smoothTorus.X) (t : Band) :=
  West.decomposition.tube (InsertedCylinder.cutPort x, t)

lemma boundaryCut_i (x v) :
    boundaryCut.i (x, v) = surgeryBand x (rescale v) :=
  InsertedCylinder.cylinder_apply West.atlasCompatible x v

lemma boundaryCut_L (x t) :
    boundaryCut.tube (inl x, t) = surgeryBand x (Band.reflect (rightShift t)) := by
  refine ((cutDecomposition West.atlasCompatible).tube_swap _ _).trans
    ((InsertedCylinder.bicollar_left ..).trans ?_)
  change surgeryBand x (Band.reflect (rightShift (Band.reflect (Band.reflect t)))) = _
  rw [show Band.reflect (Band.reflect t) = t from Band.reflect.left_inv _]

lemma boundaryCut_R (x t) :
    boundaryCut.tube (inr x, t) = surgeryBand x (rightShift t) := by
  refine ((cutDecomposition West.atlasCompatible).tube_swap _ _).trans
    ((InsertedCylinder.bicollar_right ..).trans ?_)
  change surgeryBand x (rightShift (Band.reflect (Band.reflect t))) = _
  rw [show Band.reflect (Band.reflect t) = t from Band.reflect.left_inv _]

lemma surgeryRegion_any {y} (h : y ∈ surgeryRegion) : ∃ x t, y = surgeryBand x t := by
  rcases h with ⟨⟨x,v⟩,rfl⟩|⟨⟨x|x,t⟩,rfl⟩
  · exact ⟨_, _, boundaryCut_i x v⟩
  · exact ⟨_, _, boundaryCut_L x t⟩
  · exact ⟨_, _, boundaryCut_R x t⟩

lemma heightChange_center (v) :
    heightChange (Manifold.Collars.Prism.center v) =
      Manifold.Collars.Prism.End.top.along (rescale (ClosedBand.neg v)) := by
  apply Subtype.ext
  rw [heightChange_val]
  change heightProfile (-v.val) = 1 + (1/8)*(-v.val)
  rw [heightProfileR _ (by linarith [v.prop.2]), eta_affine (by linarith [v.prop.1])]
  unfold CollarShift.width
  ring

lemma heightChange_in (t) :
    heightChange (Manifold.Collars.Prism.End.top.along t) =
      Manifold.Collars.Prism.End.top.along (rightShift t) := by
  apply Subtype.ext
  rw [heightChange_val]
  change heightProfile (1+t.val) = 1 + η t.val
  rw [heightProfileR _ (by linarith [t.prop.1]), add_sub_cancel_left]

lemma heightChange_out (t : Band) (h : t.val ≤ 1/16) :
    heightChange (Manifold.Collars.Prism.End.bottom.along t) =
      Manifold.Collars.Prism.End.top.along (Band.reflect (rightShift t)) := by
  apply Subtype.ext
  rw [heightChange_val]
  change heightProfile (-(1+t.val)) = 1 + -η t.val
  rw [heightProfileR _ (by linarith), eta_affine (by linarith [t.prop.1]), eta_affine (by linarith)]
  ring

def adjustCut (j : UnfilledCut N) : UnfilledCut N where
  leftExterior := j.leftExterior
  rightExterior := j.rightExterior
  cut := {
    j.cut with
    left := { j.cut.left with
      roundedEquiv := j.cut.left.roundedEquiv.trans prismChange.symm }
    gluing := j.cut.gluing
    gluedEquiv := j.cut.gluedEquiv }
  left_pattern := j.left_pattern
  right_pattern := j.right_pattern

structure MeetsSurgeryBand (j : UnfilledCut N) : Prop where
  reads (x) (t : Band) (h : -1/4 ≤ t.val) :
    j.L.inclusion (fillingArc x (Manifold.Collars.Prism.End.top.along t)) =
      lattice.manifold.collar.boundary (surgeryBand x t)
  contained (x t) : lattice.manifold.collar.boundary (surgeryBand x t) ∈ range j.L.inclusion
  disjoint (x t y d) : j.L.seamCollar y d ≠ lattice.manifold.collar.boundary (surgeryBand x t)

variable {j : UnfilledCut N}

lemma adjustCut_left (x) :
    (adjustCut j).L.inclusion x = j.L.inclusion (prismChange.homeomorph x) := rfl

lemma MeetsSurgeryBand.adjustCut_aligned (s : MeetsSurgeryBand j) : AlignedCuff (adjustCut j) where
  held _ h := by
    obtain ⟨x, t, rfl⟩ := surgeryRegion_any h
    obtain ⟨y, hy⟩ := s.contained x t
    exact ⟨prismChange.homeomorph.symm
        y, by rw [adjustCut_left, prismChange.homeomorph.apply_symm_apply, hy]⟩
  away _ h := by
    obtain ⟨x, t, rfl⟩ := surgeryRegion_any h
    exact s.disjoint x t
  arc x v := by
    rw [adjustCut_left, prismChange_fillingArc, heightChange_center, boundaryCut_i]
    exact s.reads x _ (by change -1/4 ≤ (1/8)*(-v.val); linarith [v.prop.2])
  top := Eventually.of_forall fun t x => by
    rw [adjustCut_left, prismChange_fillingArc, heightChange_in, boundaryCut_R]
    exact s.reads x _ (le_trans (by norm_num : (-1/4 : ℝ) ≤ 0) (eta_mem t).1.le)
  bottom := by
    filter_upwards [continuous_subtype_val.continuousAt (x := (0 : Band))
      (Iic_mem_nhds (by norm_num : (0:ℝ)<1/16))] with t ht x
    change t.val ≤ 1/16 at ht
    rw [adjustCut_left, prismChange_fillingArc, heightChange_out t ht, boundaryCut_L]
    apply s.reads
    change -1/4 ≤ -η t.val
    rw [eta_affine (by linarith)]
    unfold CollarShift.width
    linarith

/-- The filled joint moves points exactly via the q surgery maps. -/
structure ExtendsAdjustedCut (j : UnfilledCut N) (k : FilledCut N) : Prop where
  fillC : ∀ z w,
    k.L.inclusion ((fillingInclusion true).point z, w) = West.attachment.i (j.L.inclusion (prismChange.homeomorph (z, w)))
  solid : ∀ z w,
    k.L.inclusion (solidFilling.R.point z, w) = West.attachment.j (z, ClosedBand.neg w)
  fillB : ∀ z w,
    k.R.inclusion ((fillingInclusion false).point z, w) = West.attachment.i (j.R.inclusion (z, w))
  left_seam (x t) : k.L.seamCollar x t = West.attachment.i (j.L.seamCollar x t)
  right_seam (x t) : k.R.seamCollar x t = West.attachment.i (j.R.seamCollar x t)

theorem exists_adjustedExtension (s : MeetsSurgeryBand j) : ∃ k, ExtendsAdjustedCut j k :=
  let ⟨k, p⟩ := s.adjustCut_aligned.exists_extension
  ⟨k, p.agreesC, p.solid, p.agreesB, p.left_seam, p.right_seam⟩

end Filling
end Decomposition.Western

end

end OAI.Geometry.ExoticSphere
