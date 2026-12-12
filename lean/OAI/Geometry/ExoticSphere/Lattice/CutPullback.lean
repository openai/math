import OAI.Geometry.ExoticSphere.Lattice.West

/-!
Pull the western cut back along a boundary identification preserving the surgery cylinder and its
collar.
-/

namespace OAI.Geometry.ExoticSphere.Lattice.WestDecomposition.WestCut.CutPullback

open Set Function Filter _root_.Topology TopologicalSpace _root_.Manifold Manifold.Gluing
  Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle
open scoped ContDiff
open Pants CollarWidth Manifold.Surface.Squaring DoubleCover PunctureCenters Manifold.TorusGluing
  HorizontalFace CircleProduct FaceDecomposition SolidTorus Surgery CableFilling BoundaryAssembly
open Manifold.Gluing.CollaredCylinder Manifold.Gluing.BoundaryPairing Sum Manifold.Cutting
  Manifold.Gluing.CylinderContraction Manifold.Gluing.CollarShift Manifold.Gluing.Corner
  Manifold.Gluing.Corner.PartialGluing Manifold.Gluing.Corner.SuccessiveGluing
open West Manifold.Gluing.CollarGluing Manifold.Gluing.CollarGluing.DisjointCuts
  Manifold.Gluing.Corner.InteriorCut
noncomputable section
set_option synthInstance.maxSize 4096

variable {S : OpenManifold 2} [T2Space S.X] [CompactSpace S.X] {A T C : RegionOver S}
variable {MV Y Z MC : Type} [TopologicalSpace MV] [T2Space MV] [CompactSpace MV]
 [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
 [TopologicalSpace Z] [T2Space Z] [CompactSpace Z]
 [TopologicalSpace MC] [T2Space MC] [CompactSpace MC]
variable [CompactSpace A.X] [CompactSpace T.X] [CompactSpace C.X]

variable (K : Corner MC A.manifold C.manifold) (B : Corner MV A.manifold T.manifold)
variable (ZC : CollarGluing A.manifold.collar C.manifold.collar Y) {ΛC : SmoothStructure Y 3}
  (δC : ZC.Smooth ΛC)
variable {U : Type} [TopologicalSpace U] [CompactSpace U] [T2Space U]
variable (ξ : CornerGluing K.toCornerCollars B.toCornerCollars U Z)

structure MarkedCylinder where
  boundaryEquiv : ξ.boundaryManifold.atlas.Diffeo unfilledAtlas
  homeomorph : U ≃ₜ Exterior
  germ : ξ.gluedManifold.PreservesCollarGerm (roundedBody West.atlasCompatible) boundaryEquiv homeomorph

  decomposition : CollarGluing torusCylinder.collar Surgery.cutBody.collar Z
  cylinder_eq (x) : boundaryEquiv (decomposition.i x) = (cutDecomposition West.atlasCompatible).swap.i x
  collar_eq (x t) : boundaryEquiv (decomposition.tube (x,t)) = (cutDecomposition West.atlasCompatible).swap.tube (x,t) -- Can assume all widths.
  compatibleAtlas : decomposition.Smooth ξ.boundaryManifold.atlas
  inside : InteriorCut.Contained (J := ξ) decomposition

variable (u : MarkedCylinder K B ξ)

abbrev restrictedCorner :=
  Corner.InteriorCut.unionCut ZC δC u.decomposition u.compatibleAtlas u.inside

abbrev complementBody :=
  Corner.InteriorCut.remainder ZC δC u.decomposition u.compatibleAtlas u.inside

abbrev attachment :=
  InteriorCut.split ZC δC u.decomposition u.compatibleAtlas u.inside Rounding.standard

abbrev boundaryData := InteriorCut.unionCut_smooth ZC δC u.decomposition u.compatibleAtlas u.inside

abbrev decomposition :=
  InteriorCut.extendedGluing ZC δC u.decomposition u.compatibleAtlas u.inside Rounding.standard

instance :
    CompactSpace (DisjointCuts.remainder ZC (InteriorCut.liftCut ZC δC u.decomposition
          u.compatibleAtlas u.inside)) :=
  isCompact_iff_compactSpace.mp DisjointCuts.isClosed_remainder.isCompact

def compactComplement := compactBody (complementBody K B ZC δC ξ u)

private theorem germ_trans {n : ℕ} {X Y Z : Type}
    [TopologicalSpace X][TopologicalSpace Y][TopologicalSpace Z]
   {A B D : OpenManifold n} {X0 : CollaredManifold X A} {Y0 : CollaredManifold Y B}
     {Z0 : CollaredManifold Z D} {e : A.atlas.Diffeo B.atlas} {f : B.atlas.Diffeo D.atlas}
     {r : X≃ₜ Y} {s : Y≃ₜ Z} (j : X0.PreservesCollarGerm Y0 e r)
     (k : Y0.PreservesCollarGerm Z0 f s) :
   X0.PreservesCollarGerm Z0 (e.trans f) (r.trans s) := by
   refine ⟨?_, j.innerDiffeo.trans k.innerDiffeo, ?_⟩
   · filter_upwards [j.map_collar_germ, k.map_collar_germ] with t ht hu x; exact (congrArg s (ht x)).trans (hu (e x))
   intro x; exact (k.map_innerDiffeo _).trans (congrArg s (j.map_innerDiffeo x))

abbrev Identification :=
  WestCut.UnfilledIdentification (Q := compactBody (complementBody K B ZC δC ξ u))
    (CutPullback.attachment K B ZC δC ξ u) B (restrictedCorner K B ZC δC ξ u)
    (boundaryData K B ZC δC ξ u) (CutPullback.decomposition K B ZC δC ξ u)

def identification : Identification K B ZC δC ξ u := by
 let F := boundaryDiffeo ZC δC u.decomposition u.compatibleAtlas u.inside Rounding.standard
 let V := gluedHomeomorph ZC δC u.decomposition u.compatibleAtlas u.inside Rounding.standard
 refine ⟨F.symm.trans u.boundaryEquiv, V.symm.trans u.homeomorph, ?_, ?_, ?_⟩
 · exact germ_trans (glued_preservesGerm ZC δC u.decomposition u.compatibleAtlas u.inside
       Rounding.standard).symm u.germ
 · intro x
   change u.boundaryEquiv (F.symm _) = _
   apply Eq.trans ?_ (u.cylinder_eq x)
   apply congrArg u.boundaryEquiv; apply F.injective
   exact (Diffeomorph.apply_symm_apply F _).trans
     ((complement_collar ZC δC u.decomposition u.compatibleAtlas u.inside Rounding.standard x).trans
       (boundaryDiffeo_apply ZC δC u.decomposition u.compatibleAtlas u.inside Rounding.standard
         _).symm)
 · filter_upwards with t x
   change u.boundaryEquiv (F.symm _) = _
   apply Eq.trans ?_ (u.collar_eq x t)
   apply congrArg u.boundaryEquiv; apply F.injective
   exact (Diffeomorph.apply_symm_apply F _).trans
     ((complement_formula ZC δC u.decomposition u.compatibleAtlas u.inside Rounding.standard
         (x, t)).trans (boundaryDiffeo_apply ZC δC u.decomposition u.compatibleAtlas u.inside
         Rounding.standard _).symm)

namespace ProductIdentification

abbrev restrictedCorner := CutPullback.restrictedCorner K B ZC δC ξ u

abbrev decomposition :=
  WestCut.Reattachment.cylinderDecomposition (Q := compactBody (complementBody K B ZC δC ξ u))
    (ProductIdentification.restrictedCorner K B ZC δC ξ u) (boundaryData K B ZC δC ξ u)

abbrev inducedDecomposition := InteriorCut.liftCut ZC δC u.decomposition u.compatibleAtlas u.inside

omit [T2Space S.X] [CompactSpace S.X] [T2Space MV] [CompactSpace MV] [T2Space Z] [CompactSpace Z]
  [T2Space MC] [CompactSpace MC] [CompactSpace A.X] [CompactSpace T.X] [CompactSpace C.X]
  [CompactSpace U] [T2Space U] in
lemma inclusion_eq (x) :
    (ProductIdentification.decomposition K B ZC δC ξ u).i x =
      (inducedDecomposition K B ZC δC ξ u).i x := by
 exact PartialGluing.remainingCut_left ..

omit [T2Space S.X] [CompactSpace S.X] [T2Space MV] [CompactSpace MV] [T2Space Z] [CompactSpace Z]
  [T2Space MC] [CompactSpace MC] [CompactSpace A.X] [CompactSpace T.X] [CompactSpace C.X]
  [CompactSpace U] [T2Space U] in
theorem collar_eq (x : ((cutBoundary : OpenManifold 2).X)) (t) :
    (ProductIdentification.decomposition K B ZC δC ξ u).tube (x, t) =
      (inducedDecomposition K B ZC δC ξ u).tube (x, t) := by

  apply Eq.trans (Corner.PartialGluing.remainingCut_tube ..)
  refine Eq.trans ?_ (CollarGluing.DisjointCuts.tube_inr ZC _ (InteriorCut.disjoint ..) δC
      ((InteriorCut.commonChart ZC δC u.decomposition u.inside).gluing_smooth u.compatibleAtlas) x
      t)
  exact swappedCut_tube (ProductIdentification.restrictedCorner K B ZC δC ξ u)
    (boundaryData K B ZC δC ξ u) (inr x) t

open Manifold.Gluing.Rounding

structure ProductGerm where

  boundaryEquiv : (CollaredManifold.gluedAtlas _ _ IdentifyC.ProductFilling.decomposition.pushout).Diffeo ΛC
  homeomorph : (HorizontalFace.region Pants.C × ClosedBand) ≃ₜ MC
  germ : ProductComparison.productBody.PreservesCollarGerm (ZC.roundCorner Rounding.standard K ΛC δC) boundaryEquiv homeomorph

  cylinder_eq (x : Manifold.TorusModel.Torus) (v : ClosedBand) :
    boundaryEquiv (ProductComparison.cutDecomposition.tube (inl x, rescale (ClosedBand.neg v))) =
      ZC.j (C.manifold.inner.f ((Corner.InteriorCut.commonChart ZC δC u.decomposition u.inside).liftPiece (fillingShear.act x, ClosedBand.neg v)))
  right_germ : ∀ᶠ t in 𝓝 (0 : Manifold.Gluing.Band), ∀ x : Manifold.TorusModel.Torus, boundaryEquiv (ProductComparison.cutDecomposition.tube (inl x, rightShift t)) =
      ZC.j (C.manifold.inner.f ((Corner.InteriorCut.commonChart ZC δC u.decomposition u.inside).liftTube (inr (fillingShear.act x), t)))
  left_germ : ∀ᶠ t in 𝓝 (0 : Manifold.Gluing.Band), ∀ x : Manifold.TorusModel.Torus, boundaryEquiv (ProductComparison.cutDecomposition.tube (inl x, leftShift (Band.reflect t))) =
      ZC.j (C.manifold.inner.f ((Corner.InteriorCut.commonChart ZC δC u.decomposition u.inside).liftTube (inl (fillingShear.act x), t)))

variable (φ : ProductGerm K B ZC δC ξ u)

omit [T2Space S.X] [T2Space MV] [CompactSpace MV] [CompactSpace Y] [T2Space Z] [CompactSpace Z]
  [T2Space MC] [CompactSpace MC] [CompactSpace A.X] [CompactSpace T.X] [CompactSpace C.X]
  [CompactSpace U] [T2Space U] in
private lemma shape_eq :
  let Ω := Rounding.standard
  let I := (ZC.roundCorner Rounding.standard K ΛC δC)
  let R :=
    (CutPullback.restrictedCorner K B ZC δC ξ u).roundCorner Ω
      (InteriorCut.split ZC δC u.decomposition u.compatibleAtlas u.inside Ω) ΛC
      (boundaryData K B ZC δC ξ u)
  R.PreservesCollar I (reflDiffeo _) (Homeomorph.refl _) := round_split_preservesCollar ..

include φ u in
noncomputable def cylinderIdentification :
    WestCut.Reattachment.CylinderIdentification (Q := compactBody (complementBody K B ZC δC ξ u))
      (CutPullback.attachment K B ZC δC ξ u) (ProductIdentification.restrictedCorner K B ZC δC ξ u)
      (boundaryData K B ZC δC ξ u) := by
 refine ⟨φ.boundaryEquiv, φ.homeomorph, ?metric, ?q, ?N, ?S⟩
 case q =>
   intro x v; exact (φ.cylinder_eq ..).trans (ProductIdentification.inclusion_eq K B ZC δC ξ u _).symm
 case N =>
   filter_upwards [φ.right_germ] with t h x
   exact (h x).trans (((InteriorCut.commonChart ZC δC u.decomposition u.inside).gluing_tube
         u.compatibleAtlas _).symm.trans (collar_eq K B ZC δC ξ u _ _).symm)
 case S =>
   filter_upwards [φ.left_germ] with t h x; exact (h x).trans (((InteriorCut.commonChart ZC δC u.decomposition u.inside).gluing_tube u.compatibleAtlas _).symm.trans (collar_eq K B ZC δC ξ u _ _).symm)
 case metric =>
   exact germ_trans (germ_trans φ.germ (shape_eq K B ZC δC ξ u).symm.preservesGerm)
     (SuccessiveGluing.swap_formula (CutPullback.attachment K B ZC δC ξ u)
       (ProductIdentification.restrictedCorner K B ZC δC ξ u) (boundaryData K B ZC δC ξ u)
       Rounding.standard).preservesGerm

variable {UB : Type} [TopologicalSpace UB] {UBb : SmoothStructure UB 3}
  (far : CollarGluing A.manifold.collar T.manifold.collar UB) (δ : far.Smooth UBb)
  (ψ : WestCut.Reattachment.ProductIdentificationB B far δ)

instance : CompactSpace (compactBody (complementBody K B ZC δC ξ u)).X :=
  inferInstanceAs (CompactSpace (CollarGluing.DisjointCuts.remainder ZC
        (InteriorCut.liftCut ZC δC u.decomposition u.compatibleAtlas u.inside)))

end ProductIdentification

end

end OAI.Geometry.ExoticSphere.Lattice.WestDecomposition.WestCut.CutPullback
