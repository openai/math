import OAI.Geometry.ExoticSphere.Decomposition.PageTrims
import OAI.Geometry.ExoticSphere.Decomposition.WesternSplitting
import OAI.Geometry.Manifold.Collars.PrismCollar

/-!
The seam collar and the retimed prism equator agree near each of the three arms. This identifies the
trims inside the exterior faces.
-/

namespace OAI.Geometry

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

open ExoticSphere.Decomposition.Western
open ExoticSphere.Decomposition
open Manifold.Gluing Manifold.Cutting
open Set Function Filter _root_.Topology
open ExoticSphere.Incidence ExoticSphere.Lattice Manifold.TorusGluing
open ExoticSphere.Lattice.AttachingRegions
open Manifold.Surface Manifold.TangentOrientation
open ExoticSphere.Decomposition.Seams hiding latticeRegion
open Sum (inl inr)
open ExoticSphere.Lattice.WestDecomposition ExoticSphere.Lattice.HorizontalFace
  ExoticSphere.Lattice.Pants ExoticSphere.Lattice.Surgery ExoticSphere.Lattice.SolidTorus
  ExoticSphere.Decomposition.Western.Filling

section

variable {R : CorridorWidth} {e : CollarRescaling} (s : FilledSplitting R e)

def ExoticSphere.Decomposition.Compression.armInPrism (z : (Compression.arms R).X) :
    (Manifold.Collars.RoundedPrism.prism middlePage).boundary.X :=
  (Manifold.Collars.RoundedPrism.prismStructure middlePage).side (Compression.selectEnd z.2,
      ClosedBand.into (Band.reflect (R.height z.1)))

lemma ExoticSphere.Decomposition.Compression.armInPrism_loc :
    (Compression.arms R).atlas.LocalDiffeo (Manifold.Collars.RoundedPrism.prism
        middlePage).boundary.atlas armInPrism :=
  SmoothStructure.LocalDiffeo.comp (SmoothStructure.prodComm ..).isLocalDiffeomorph <|
    SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod Compression.selectEnd_loc
      (R.heightPos.comp Manifold.Orientation.Products.negative_band_reflect).regular)
      (Manifold.Collars.PrismCollar.openSide_loc (Manifold.Collars.RoundedPrism.prismPresentation
            middlePage))

lemma ExoticSphere.Decomposition.Compression.boundary_armInPrism (z : (Compression.arms R).X) :
    (Manifold.Collars.RoundedPrism.prism middlePage).manifold.collar.boundary
      (Compression.armInPrism z) = R.pageEmbedding (z.1, middlePage.body.collar.boundary
        (Compression.selectEnd z.2)) :=
  Manifold.Collars.RoundedPrism.prism_side ..

def ExoticSphere.Decomposition.Compression.seamProductMap :
    Manifold.Collars.ProductEmbedding (Compression.trimmedSeam R)
      s.orientedCut.seam.toCollaredPiece where
  point z := R.pageEmbedding (z.1, z.2.val)
  inside z := R.interiorEmbedding (z.1, z.2.val)
  cuff := Compression.armInPrism
  inj := by
    intro z z' h
    have ⟨a, b⟩ := Prod.mk.inj (R.pageEmbedding_emb.injective h)
    exact Prod.ext a (Subtype.ext b)
  pos := ((Manifold.Orientation.PreservesOrientation.identity R.orientation).leftProd Compression.surfaceTrim.incl.inside.preservesOrientation).comp s.interiorEmbedding_pos
  read _ := rfl
  loc := Compression.armInPrism_loc
  meets := by
    suffices h : ∀ᶠ t in 𝓝 (0 : Half), ∀ (x : (Compression.trimmedSeam R).X) y,
        R.pageEmbedding (x.1, x.2.val) = s.orientedCut.seam.toCollaredPiece.collar y t ↔
        ∃ z, x = (Compression.trimmedSeam R).collar z t ∧ y = Compression.armInPrism z by
      obtain ⟨d, k, g⟩ := Manifold.Collars.PrismCollar.exists_depth_of_eventually h
      exact ⟨d, k, fun x y t ht => g t ht x y⟩
    filter_upwards [Manifold.Collars.PrismCollar.strip s.presentation.seamPrism.prism,
        ge_mem_nhds Compression.quarter_pos] with t p ht x y
    refine (p (Band.reflect (R.height x.1)) ?_ x.2.val y).trans ?_
    · change |-x.1.val| ≤ _
      rw [abs_neg]; exact ((R.bound _).trans (by norm_num)).le
    constructor
    · rintro ⟨z, h, rfl⟩
      obtain ⟨w, rfl⟩ := x.2.prop z t h ht
      exact ⟨(x.1, w), Prod.ext rfl (Subtype.ext h), rfl⟩
    rintro ⟨z, rfl, rfl⟩
    exact ⟨Compression.selectEnd z.2, rfl, rfl⟩

def ExoticSphere.Decomposition.Compression.includeSeam :
    Manifold.Collars.CollarEmbedding (Compression.trimmedSeam R)
      s.orientedCut.seam.toCollaredPiece :=
  (Compression.seamProductMap s).level

lemma ExoticSphere.Decomposition.Compression.seamProductMap_out (c)
    (x : (Compression.trimmedSeam R).X) :
    (s.sideInclusion c).seamInBoundary ((Compression.includeSeam s).f x) =
      outward c (Compression.transport s.transport c x) := by
  refine seamFace_agrees_on_corridor s.realizesTransport c (x.1, x.2.val) ?_
  rintro rfl ⟨⟨⟨α, u⟩, t⟩, ⟨-, ht⟩, h⟩
  obtain ⟨i, r, -, k⟩ :=
    (s.transport.unfilledMap_eq_cuff true (x.1, x.2.val) fillingHole α u t).mp h.symm
  obtain rfl : i = fillingHole := r
  exact (Compression.trimmedSurface_keep _).mp x.2.prop α t (le_trans ht (by
    change (1 : ℝ)/8 ≤ 1/4; norm_num)) k

lemma ExoticSphere.Decomposition.Compression.seamProductMap_B :
    s.presentation.cut.leftSeamMap ∘ (Compression.includeSeam s).f =
      (Compression.leftEquator s.presentation).j ∘ (Compression.includeLeft s.presentation).f ∘
        (Compression.seamToLeft s.presentation).f := by
  unfold Compression.leftEquator; rw [Manifold.Collars.Prism.equator_j_B]
  exact funext (Compression.seamProductMap_out s false)

lemma ExoticSphere.Decomposition.Compression.seamProductMap_C :
    s.presentation.cut.rightSeamMap ∘ (Compression.includeSeam s).f =
      (Compression.rightEquator s.presentation).i ∘ (Compression.includeRight s.presentation).f ∘
        (Compression.seamToRight s.presentation).f := by
  unfold Compression.rightEquator; rw [Manifold.Collars.Prism.equator_i_C]
  exact funext (Compression.seamProductMap_out s true)

end

/-! ## Exterior trims in equator charts -/

section
open ExoticSphere.Decomposition.Western.PrismCut Manifold.Collars.Prism

variable (R : CorridorWidth)

def ExoticSphere.Decomposition.Compression.equatorProfile : Bool → BoundaryStretch
  | false => Width.basic.B
  | true => Width.basic.C

abbrev ExoticSphere.Decomposition.Compression.sidePrism (c) :=
  Manifold.Collars.RoundedPrism.prismPresentation (orientedPage c)

def ExoticSphere.Decomposition.Compression.sideParam (c) (y : (filledPage c).bd.X)
    (r : ClosedBand) :=
  (Compression.sidePrism c).side (y, orientHeight c r)

def ExoticSphere.Decomposition.Compression.innerFaceMap (c) :=
  (Compression.sidePrism c).extendedFace (Compression.equatorProfile c) (innerEnd c)

def ExoticSphere.Decomposition.Compression.trimInBoundary (c) :
    (Compression.trimmedSide R c).X → (Manifold.Collars.RoundedPrism.prism
        (orientedPage c)).boundary.X :=
  Compression.innerFaceMap c ∘ Subtype.val

lemma ExoticSphere.Decomposition.Compression.trimInBoundary_inj (c) :
    Injective (Compression.trimInBoundary R c) :=
  ((Compression.sidePrism c).extendedFace_injective ..).comp Subtype.val_injective

def ExoticSphere.Decomposition.Compression.orientedTrim (c : Bool) :
    Manifold.Collars.CollaredPiece 2 :=
  { Compression.trimmedSide R c with cell := { (Compression.trimmedSide R c).cell with
    orientation := cond c (Compression.trimmedSide R c).cell.orientation (Compression.trimmedSide R c).cell.orientation.neg } }

variable {R} {e : CollarRescaling} (s : FilledSplitting R e)

lemma ExoticSphere.Decomposition.Compression.trimInBoundary_pos (c) :
    Manifold.Orientation.PreservesOrientation (Compression.orientedTrim R c).cell.orientation
      (s.piece c).outward
      (Compression.trimInBoundary R c ∘ (Compression.trimmedSide R c).interiorInclusion) := by
  cases c
  · exact (Compression.includeSide R false).inside.preservesOrientation.neg.comp
      (s.presentation.leftPrism.prism.positive_extendedFace Width.basic.B .bottom)
  exact (Compression.includeSide R true).inside.preservesOrientation.comp
    (s.presentation.rightPrism.prism.positive_extendedFace Width.basic.C .top)

variable (R)

lemma ExoticSphere.Decomposition.Compression.rho_end : Width.basic.rho 3 = 1 :=
  (Width.basic.rho_far _ (by linarith [Width.basic.small])).trans (by norm_num)

def ExoticSphere.Decomposition.Compression.combinedDepth (v : ℝ) (h : v ∈ Ico (0 : ℝ) 3) : Half :=
  ⟨Width.basic.rho v, Compression.rho_zero.ge.trans (Width.basic.rho.mono h.1),
      (Width.basic.rho.strict h.2).trans_eq Compression.rho_end⟩

lemma ExoticSphere.Decomposition.Compression.combinedDepth_span (t : Half) :
    ∃ v h, t = Compression.combinedDepth v h := by
  obtain ⟨v, k⟩ := Width.basic.rho.onto t.val
  exact ⟨v, ⟨Width.basic.rho.strict.le_iff_le.mp ((Compression.rho_zero.le.trans t.prop.1).trans
          k.ge),
    Width.basic.rho.strict.lt_iff_lt.mp ((k.le.trans_lt t.prop.2).trans_le Compression.rho_end.ge)⟩,
      Subtype.ext k.symm⟩

def ExoticSphere.Decomposition.Compression.sideDepth (r : ClosedBand) :=
  Compression.combinedDepth (1 - r.val) ⟨by linarith [r.prop.2], by linarith [r.prop.1]⟩

def ExoticSphere.Decomposition.Compression.innerDepth (t : Half) :=
  Compression.combinedDepth (2 + t.val) ⟨by linarith [t.prop.1], by linarith [t.prop.2]⟩

lemma ExoticSphere.Decomposition.Compression.side_innerFaceMap (c y r) :
    Compression.innerFaceMap c ((orientedPage c).body.collar.map (y, Compression.sideDepth r)) =
      Compression.sideParam c y r := by
  refine ((Compression.sidePrism c).extendedFace_arc (Compression.equatorProfile c)
      (innerEnd c) y _).trans ?_
  rw [Compression.sideParam, ← arc_center]
  congr 2
  apply Subtype.ext
  cases c
  · exact (Width.basic.B_rho _).trans (by change _ = - -r.val; ring)
  exact (Width.basic.C_rho _).trans (by change _ = -r.val; ring)

lemma ExoticSphere.Decomposition.Compression.innerFaceMap_collar (c y t) :
    Compression.innerFaceMap c ((orientedPage c).body.collar.map (y, Compression.innerDepth t)) =
      inward c ((orientedPage c).body.collar.map (y, t)) := by
  refine ((Compression.sidePrism c).extendedFace_arc (Compression.equatorProfile c)
      (innerEnd c) y _).trans (Eq.trans ?_
    ((Compression.sidePrism c).arc_outer (innerEnd c) y t))
  congr 2
  apply Subtype.ext
  cases c
  · exact (Width.basic.B_rho _).trans (by change _ = -(1 + t.val); ring)
  exact (Width.basic.C_rho _).trans (by change _ = 1 + t.val; ring)

lemma ExoticSphere.Decomposition.Compression.depths_span (t : Half) :
    (∃ r, t = Compression.sideDepth r) ∨ (∃ u, t = Compression.innerDepth u) := by
  obtain ⟨v, ⟨l, h⟩, rfl⟩ := Compression.combinedDepth_span t
  rcases le_total v 2 with k|k
  · exact .inl ⟨⟨1-v, by constructor <;> linarith⟩, Subtype.ext
      (congrArg Width.basic.rho (by change v = 1-(1-v); ring))⟩
  exact .inr ⟨⟨v-2, by constructor <;> linarith⟩, Subtype.ext
    (congrArg Width.basic.rho (by change v = 2+(v-2); ring))⟩

lemma ExoticSphere.Decomposition.Compression.innerFaceMap_trimInBoundary (c x)
    (h : x ∈ (Compression.sideTrim R c).retained) :
    Compression.innerFaceMap c x ∈ range (Compression.trimInBoundary R c) :=
  ⟨⟨x, h⟩, rfl⟩

lemma ExoticSphere.Decomposition.Compression.innerFaceMap_far (c x)
    (h : x ∉ range (orientedPage c).body.collar.map) :
    Compression.innerFaceMap c x = inward c x :=
  (Compression.sidePrism c).extendedFace_off (Compression.equatorProfile c) (innerEnd c) h

lemma ExoticSphere.Decomposition.Compression.trimInBoundary_inner (c x) :
    inward c x ∈ range (Compression.trimInBoundary R c) := by
  by_cases h : x ∈ range (orientedPage c).body.collar.map
  · obtain ⟨⟨y, t⟩, rfl⟩ := h
    rw [← Compression.innerFaceMap_collar]
    apply Compression.innerFaceMap_trimInBoundary
    apply ((Compression.sideTrim R c).retained_iff ..).mpr
    have lt : Compression.depth < Compression.innerDepth t :=
      Width.basic.rho.strict (by linarith [t.prop.1])
    exact fun le => (not_le.mpr lt le).elim
  rw [← Compression.innerFaceMap_far c x h]
  exact Compression.innerFaceMap_trimInBoundary R c x (fun y t e => (h ⟨(y, t), e.symm⟩).elim)

lemma ExoticSphere.Decomposition.Compression.trimInBoundary_low (c y t)
    (l : t < Compression.quarter) :
    Compression.sideParam c y (ClosedBand.left t) ∈ range (Compression.trimInBoundary R c) := by
  rw [← Compression.side_innerFaceMap]
  apply Compression.innerFaceMap_trimInBoundary
  apply ((Compression.sideTrim R c).retained_iff ..).mpr
  have lt : Compression.depth < Compression.sideDepth (ClosedBand.left t) :=
    Width.basic.rho.strict (by
    change t.val < 1/4 at l
    change _ < 1 - (t.val - 1); linarith)
  exact fun le => (not_le.mpr lt le).elim

lemma ExoticSphere.Decomposition.Compression.trimInBoundary_arm (c z r) :
    Compression.sideParam c (Compression.armInBoundary R c z) r ∈
      range (Compression.trimInBoundary R c) := by
  rw [← Compression.side_innerFaceMap]
  exact Compression.innerFaceMap_trimInBoundary _ _ _
    (((Compression.sideTrim R c).retained_iff ..).mpr (fun _ => ⟨z, rfl⟩))

lemma ExoticSphere.Decomposition.Compression.trimInBoundary_span (c x) :
    (∃ z, Compression.trimInBoundary R c x = inward c z) ∨
    (∃ y t, t < Compression.quarter ∧ Compression.trimInBoundary R c x = Compression.sideParam c y
        (ClosedBand.left t)) ∨
    (∃ z r, Compression.trimInBoundary R c x = Compression.sideParam c
        (Compression.armInBoundary R c z) r) := by
  rcases x with ⟨x, k⟩
  by_cases h : x ∈ range (orientedPage c).body.collar.map
  · obtain ⟨⟨y, t⟩, rfl⟩ := h
    rcases Compression.depths_span t with ⟨r,rfl⟩|⟨u,rfl⟩
    · right
      rcases le_or_gt (Compression.sideDepth r) Compression.depth with l|l
      · obtain ⟨z, rfl⟩ := k _ _ rfl l
        exact .inr ⟨z, _, Compression.side_innerFaceMap ..⟩
      have b : r.val + 1 < 1/4 := by
        have : 2 - 1/4 < 1 - r.val := Width.basic.rho.strict.lt_iff_lt.mp l
        linarith
      obtain ⟨u, rfl, hu⟩ : ∃ u, r = ClosedBand.left u ∧ u < quarter :=
        ⟨⟨_, by constructor <;> linarith [r.prop.1]⟩,
          Subtype.ext (show r.val = r.val + 1 - 1 by ring), b⟩
      exact .inl ⟨_, _, hu, Compression.side_innerFaceMap ..⟩
    exact .inl ⟨_, Compression.innerFaceMap_collar ..⟩
  exact .inl ⟨_, Compression.innerFaceMap_far c x h⟩

lemma ExoticSphere.Decomposition.Compression.sideDepth_germ :
    ∀ᶠ t in 𝓝 (0 : Half), Compression.sideDepth (ClosedBand.right t) = t := by
  filter_upwards [continuous_subtype_val.continuousAt (ge_mem_nhds
    (show (0:ℝ) < Width.basic.r/4 by linarith [Width.basic.pos]))] with t ht
  exact Subtype.ext ((congrArg Width.basic.rho
    (by change 1 - (-(t.val-1)) = t.val; ring)).trans (Width.basic.rho_near _ ht))

lemma ExoticSphere.Decomposition.Compression.trimInBoundary_cuff (c) :
    ∀ᶠ t in 𝓝 (0 : Half), ∀ z,
      Compression.trimInBoundary R c ((Compression.trimmedSide R c).collar z t) =
        Compression.sideParam c (Compression.armInBoundary R c z) (ClosedBand.right t) := by
  obtain ⟨b, h, -, k⟩ := Compression.shortProfile.depth Compression.quarter Compression.quarter_pos
  filter_upwards [Compression.sideDepth_germ, ge_mem_nhds h] with t e u z
  change Compression.innerFaceMap c ((orientedPage c).body.collar.map
      (Compression.armInBoundary R c z, Compression.shortProfile.scale t)) = _
  rw [k t u, ← Compression.side_innerFaceMap, e]

end

/-!
## Level on exteriors via red crossings

Criterion on seam collars in the sewn space, using bicollar injectivity.
-/

section
variable {R : CorridorWidth} {e : CollarRescaling} (s : FilledSplitting R e) (c : Bool)

def ExoticSphere.Decomposition.Compression.boundaryInWest (x) :=
  (s.sideInclusion c).inclusion ((s.piece c).body.collar.boundary x)

lemma ExoticSphere.Decomposition.Compression.boundaryInWest_inj :
    Injective (Compression.boundaryInWest s c) :=
  (s.sideInclusion c).inclusion_closedEmbedding.injective.comp
    (s.piece c).body.collar.isClosedEmbedding_boundary.injective

lemma ExoticSphere.Decomposition.Compression.boundaryInWest_inner (x) :
    Compression.boundaryInWest s c (inward c x) = pageInWest c x :=
  s.sewn_pageInSeparator c x

lemma ExoticSphere.Decomposition.Compression.boundaryInWest_cross (y t) :
    Compression.boundaryInWest s c ((s.sideInclusion c).outerInBoundary
        ((s.outerPieces c).toCollaredPiece.collar y t)) =
      (s.sideInclusion c).seamCollar (s.orientedCut.seam.body.collar.boundary y) t :=
  ((s.sideInclusion c).edge_outerInBoundary _).trans
    ((s.sideInclusion c).outerInBoundary_cornerCoords ..)

/-- Cleared for crossing. -/
def ExoticSphere.Decomposition.Compression.MatchesArmCollars : Prop :=
  ∀ᶠ t in 𝓝 (0 : Half), ∀ x y,
    Compression.boundaryInWest s c (Compression.trimInBoundary R c x) =
      (s.sideInclusion c).seamCollar y t ↔
      ∃ z, x = (Compression.trimmedSide R c).collar z t ∧
        y = s.orientedCut.seam.body.collar.boundary (Compression.armInPrism z)

namespace ExoticSphere.Decomposition.Compression.MatchesArmCollars
variable {s c} (k : MatchesArmCollars s c)
include k

lemma mem_outerFace (x) : trimInBoundary R c x ∈ range (s.sideInclusion c).outerInBoundary := by
  let a := (s.sideInclusion c).site
  obtain ⟨v, hv⟩ := a.roundedEquiv.boundaryMap.surjective (trimInBoundary R c x)
  rcases a.gluing.pushout.onto v with ⟨y,rfl⟩|⟨y,rfl⟩
  · have h : boundaryInWest s c (trimInBoundary R c x) = (s.sideInclusion c).seamCollar y 0 :=
      by rw [← hv]; exact (s.sideInclusion c).seam_seamInBoundary _
    obtain ⟨z, -, rfl⟩ := (Eventually.self_of_nhds k ..).mp h
    exact ⟨_, boundaryInWest_inj s c ((boundaryInWest_cross ..).trans h.symm)⟩
  exact ⟨_, hv⟩

def map (x) := (k.mem_outerFace x).choose

lemma map_eq (x) : (s.sideInclusion c).outerInBoundary (k.map x) = trimInBoundary R c x :=
  (k.mem_outerFace x).choose_spec

lemma map_boundaryInWest (x) :
    heightSplitting.westPiece.body.collar.boundary ((s.sideInclusion c).edge (k.map x)) =
      boundaryInWest s c (trimInBoundary R c x) := by
  rw [← k.map_eq]
  exact ((s.sideInclusion c).edge_outerInBoundary _).symm

lemma map_in (x) :
    k.map ((trimmedSide R c).interiorInclusion x) ∈ range (s.outerPieces c).body.inner.f := by
  rw [(s.outerPieces c).body.mem_inner_iff]
  rintro ⟨y, h⟩
  have g := boundaryInWest_cross s c y 0
  rw [show (s.outerPieces c).toCollaredPiece.collar y 0 = _ from h, k.map_eq] at g
  obtain ⟨z, j, -⟩ := (Eventually.self_of_nhds k ..).mp g
  exact (trimmedSide R c).body.inner_not_boundary x ⟨z, j.symm⟩

def interiorMap (x) := (k.map_in x).choose

lemma interiorMap_in (x) :
    (s.outerPieces c).body.inner.f (k.interiorMap x) =
      k.map ((trimmedSide R c).interiorInclusion x) :=
  (k.map_in x).choose_spec

def productEmbedding :
    Manifold.Collars.ProductEmbedding (orientedTrim R c) (s.outerPieces c).toCollaredPiece where
  point := k.map
  inside := k.interiorMap
  cuff := armInPrism
  inj := by
    intro x y h
    apply trimInBoundary_inj R c
    rw [← k.map_eq, ← k.map_eq, h]
  pos := by
    apply (s.positive_exterior c).of_comp_left
      ((Manifold.Collars.CornerFaces.blue_embedding _).injective.comp
      (s.outerPieces c).body.inner.open_emb.injective)
    erw [show ((s.sideInclusion c).outerInBoundary ∘ (s.outerPieces c).body.inner.f) ∘
        k.interiorMap = trimInBoundary R c ∘ (trimmedSide R c).interiorInclusion from funext
      (fun x => (congrArg _ (k.interiorMap_in x)).trans (k.map_eq _))]
    exact trimInBoundary_pos s c
  read x := (k.interiorMap_in x).symm
  loc := armInPrism_loc
  meets := by
    obtain ⟨d, l, h⟩ := Manifold.Collars.PrismCollar.exists_depth_of_eventually k
    refine ⟨d, l, fun x y t ht => ?_⟩
    rw [← (Manifold.Collars.CornerFaces.blue_embedding (s.sideInclusion c).site).injective.eq_iff,
      ← (boundaryInWest_inj s c).eq_iff]
    change boundaryInWest s c ((s.sideInclusion c).outerInBoundary _) = boundaryInWest s c
      ((s.sideInclusion c).outerInBoundary _) ↔ _
    rw [k.map_eq, boundaryInWest_cross, h t ht]
    exact exists_congr fun _ => and_congr_right'
      s.orientedCut.seam.body.collar.isClosedEmbedding_boundary.injective.eq_iff

def exterior := k.productEmbedding.level

end ExoticSphere.Decomposition.Compression.MatchesArmCollars
end

open ExoticSphere.Decomposition.Western.PrismCut ExoticSphere.Decomposition.Western.Transport
  Manifold.Collars.CollarCoordinate ExoticSphere.Decomposition.Western.PlanarSection
open ExoticSphere.Lattice.WestDecomposition

variable (c : Bool)

abbrev ExoticSphere.Decomposition.Compression.seamCollar :=
  (filledSplitting.sideInclusion c).seamCollar

abbrev ExoticSphere.Decomposition.Compression.sideInWest :=
  Compression.boundaryInWest filledSplitting c

def ExoticSphere.Decomposition.Compression.unfilledCuff (y : (filledPage c).bd.X) :
    (unfilledPage c).bd.X :=
  (unfilledIndex c y.1, y.2)

def ExoticSphere.Decomposition.Compression.unfilledBoundaryPoint (y) :=
  (unfilledPage c).body.collar.boundary (Compression.unfilledCuff c y)

lemma ExoticSphere.Decomposition.Compression.inWest_side (y r) :
    Compression.sideInWest c (Compression.sideParam c y r) =
      West.attachment.i ((unfilledSide cutAtWidth c).inclusion
          (sliceAt c (Compression.unfilledBoundaryPoint c y) r)) := by
  refine Eq.trans (congrArg (filledSplitting.sideInclusion c).inclusion
    (Manifold.Collars.RoundedPrism.prism_side (orientedPage c) y (orientHeight c r))) ?_
  have g :
      (orientedPage c).body.collar.boundary y = (fillingInclusion c).point
        (Compression.unfilledBoundaryPoint c y) :=
    (fillingInclusion_cuff ..).symm
  rw [g]
  cases c
  · exact unfilledSplitting.extendsCut.fillB _ _
  refine (unfilledSplitting.extendsCut.fillC _ _).trans ?_
  have h : Compression.unfilledCuff true y ∉ range surgeryCuff := by
    rintro ⟨x, h⟩
    exact Fin.succ_ne_zero y.1 (Prod.mk.inj h.symm).1
  rw [Compression.unfilledBoundaryPoint, prismChange_side _ h]
  rfl

lemma ExoticSphere.Decomposition.Compression.inWest_seamCollar (x t) :
    Compression.seamCollar c x t = West.attachment.i
      (((shortening.seamCollar c).map (x, t)).val) := by
  refine Eq.trans ?_ (congrArg _ (unfilledCut_seamCollar valid_outerWidth c x t))
  cases c
  · exact unfilledSplitting.extendsCut.right_seam x t
  exact unfilledSplitting.extendsCut.left_seam x t

lemma ExoticSphere.Decomposition.Compression.inWest_low (y t) (h : t ≤ Compression.quarter) :
    Compression.sideInWest c (Compression.sideParam c y (ClosedBand.left t)) =
      West.attachment.i (outerCollar c (Compression.unfilledBoundaryPoint c y) t) := by
  rw [Compression.inWest_side, slice_L]
  exact congrArg _ (unfilledCut_low valid_outerWidth c _ _
    (le_trans (show t.val ≤ (1:ℝ)/4 from h) (by norm_num)) (.inr ⟨_,rfl⟩))

lemma ExoticSphere.Decomposition.Compression.low_ne (y t) (h : t ≤ Compression.quarter) (x u) :
    Compression.sideInWest c (Compression.sideParam c y (ClosedBand.left t)) ≠
      Compression.seamCollar c x u := by
  rw [Compression.inWest_low c _ _ h, Compression.inWest_seamCollar,
      ← unfilledCut_seamCollar valid_outerWidth]
  exact West.attachment.pushout.closed_left.injective.ne
    (unfilledCut_no_outerCollar valid_outerWidth c x u _ _).symm

abbrev ExoticSphere.Decomposition.Compression.armChart := Compression.armInBoundary PrismCut.width

lemma ExoticSphere.Decomposition.Compression.outerFace_corresponds (z) :
    Corresponds c (PrismCut.width.height z.1) (middlePage.body.collar.boundary
        (Compression.selectEnd z.2))
      (Compression.unfilledBoundaryPoint c (Compression.armChart c z)) := by
  have e :
      valid_width.orientedTransport.unfilledMap c (z.1, middlePage.body.collar.boundary
          (Compression.selectEnd z.2)) = Compression.unfilledBoundaryPoint c
        (Compression.armChart c z) :=
    (valid_width.orientedTransport.unfilledMap_eq_cuff ..).mpr ⟨_, endLabel_unfilledIndex .., rfl, rfl⟩
  rw [← e]
  exact transport_corresponds ..

lemma ExoticSphere.Decomposition.Compression.inWest_arm (z r) :
    Compression.sideInWest c (Compression.sideParam c (Compression.armChart c z) r) =
      West.attachment.i (sideMap c (sliceAt c (Compression.unfilledBoundaryPoint c
              (Compression.armChart c z)) r)) := by
  rw [Compression.inWest_side]
  exact congrArg _ (unfilledCut_preserves valid_outerWidth c _ _
    (fixedSet_link c (includeAngle z.1) _ _ (Compression.outerFace_corresponds c z).1)
    ⟨_, Manifold.Collars.RoundedPrism.prism_side (unfilledPage c) _ _⟩)

lemma ExoticSphere.Decomposition.Compression.uniform_fiberMatch :
    ∀ᶠ t in 𝓝 (0 : Half), ∀ v : PrismCut.width.strip, MatchesFibers c (PrismCut.width.height v)
      t := by
  have h : IsCompact {v : Band | |v.val| ≤ outerWidth.radius} := by
    apply IsEmbedding.subtypeVal.isCompact_iff.mpr
    convert isCompact_Icc (a := -outerWidth.radius) (b := outerWidth.radius)
    ext x
    constructor
    · rintro ⟨v, h, rfl⟩
      exact abs_le.mp h
    intro g
    exact ⟨⟨x, abs_lt.mp ((abs_le.mpr g).trans_lt
      (lt_of_le_of_lt outerWidth.narrow (by norm_num)))⟩,abs_le.mpr g,rfl⟩
  have g : ∀ᶠ t in 𝓝 (0:Half), ∀ v ∈ {v : Band | |v.val| ≤ outerWidth.radius},
      MatchesFibers c v t :=
    h.eventually_forall_of_forall_eventually fun v hv =>
      (continuous_swap.continuousAt (x := ((0 : Half), v))).eventually (p := fun z => MatchesFibers c z.1 z.2) (matchesFibers_near c (valid_outerWidth c v hv))
  exact g.mono fun t k v => k _ ((abs_lt.mpr v.prop).trans PrismCut.width_lt_outerWidth).le

lemma ExoticSphere.Decomposition.Compression.collars_agree_near_arm :
    ∀ᶠ t in 𝓝 (0 : Half), ∀ z,
      Compression.sideInWest c (Compression.sideParam c (Compression.armChart c z)
          (ClosedBand.right t)) =
        Compression.seamCollar c (filledSplitting.orientedCut.seam.body.collar.boundary
            (Compression.armInPrism z)) t := by
  filter_upwards [Compression.uniform_fiberMatch c] with t g z
  rw [Compression.inWest_arm, Compression.inWest_seamCollar,
    show filledSplitting.orientedCut.seam.body.collar.boundary (Compression.armInPrism z) =
      PrismCut.width.pageEmbedding (z.1, middlePage.body.collar.boundary (Compression.selectEnd z.2)) from
        ((Manifold.Collars.Rounding.collarChange (Manifold.Collars.RoundedPrism.prism middlePage) shortening.collarScale).map_boundary (Compression.armInPrism z)).symm.trans (Compression.boundary_armInPrism z)]
  exact congrArg _ (congrArg Subtype.val ((g z.1).2 _ _ (Compression.outerFace_corresponds c z)))

lemma ExoticSphere.Decomposition.Compression.height_on_seam (x y)
    (e : sideHomeo c x = (shortening.seamCollar c).boundary y) :
    (annulusCoords c x).2.val = 1 := by
  have a : (seamDepth c).IsZero (sideHomeo c x) :=
    (Manifold.Collars.Rounding.collarCoord_hit ..).mpr ⟨y, e.symm⟩
  rcases at_end c ((radialDepth_hits c x).mpr (.inl a)) with h|h
  · rw [h] at a; exact (low_no_seamDepth c _ a).elim
  rw [h, annulusCoords_at]; change -((0 : ℝ)-1) = _; ring

lemma ExoticSphere.Decomposition.Compression.uniform_seam_depth (d : Half) (hd : 0 < d) :
    ∀ᶠ t in 𝓝 (0 : Half), ∀ y x,
      sideHomeo c x = (shortening.seamCollar c).map (y, t) → 1 - (annulusCoords c x).2.val <
        d.val := by
  let p := (sideHomeo c).symm ∘ (shortening.seamCollar c).map ∘ Prod.swap
  have ct : Continuous p := (sideHomeo c).symm.continuous.comp
    ((shortening.seamCollar c).emb.continuous.comp continuous_swap)
  let : CompactSpace (seamPrism shortening.collarScale).X :=
    inferInstanceAs (CompactSpace (Manifold.Collars.RoundedPrism.prism middlePage).X)
  refine Manifold.Collars.PrismCollar.uniform fun y => ?_
  have h :=
    ((continuous_const (y := 1)).sub (((annulusCoords_con c).comp ct).snd.subtype_val)).continuousAt
    (x := (0, y))
  filter_upwards [h (gt_mem_nhds (a := d.val) (by
    change 1 - (annulusCoords c (p (0, y))).2.val < d.val
    rw [Compression.height_on_seam c (p (0, y)) y ((sideHomeo c).apply_symm_apply _), sub_self]
    exact hd))] with ⟨t, z⟩ g x e
  obtain rfl : x = p (t, z) :=
    (sideHomeo c).injective (e.trans ((sideHomeo c).apply_symm_apply _).symm)
  exact g

lemma ExoticSphere.Decomposition.Compression.matchesArmCollars :
    Compression.MatchesArmCollars filledSplitting c := by
  obtain ⟨d, hd, f⟩ :=
    Manifold.Collars.PrismCollar.exists_depth_of_eventually (Compression.collars_agree_near_arm c)
  filter_upwards [Compression.trimInBoundary_cuff PrismCut.width c,
      Compression.uniform_seam_depth c d hd, Compression.collars_agree_near_arm c] with t l h g x y
  change Compression.sideInWest c (Compression.trimInBoundary PrismCut.width c x) =
    Compression.seamCollar c y t ↔ _
  constructor
  · intro e
    rcases Compression.trimInBoundary_span PrismCut.width c x with ⟨a,k⟩|⟨a,s,b,k⟩|⟨z,r,k⟩
    · rw [k, Compression.sideInWest, Compression.boundaryInWest_inner] at e
      exact (filledSplitting.fixesInnerFaces.safe c a y t e.symm).elim
    · rw [k] at e
      exact (Compression.low_ne c a s b.le y t e).elim
    rw [k] at e
    have p := e
    change Compression.sideInWest c (Compression.sideParam c (Compression.armChart c z) r) = _ at p
    rw [Compression.inWest_arm, Compression.inWest_seamCollar] at p
    have b := h y (sliceAt c (Compression.unfilledBoundaryPoint c (Compression.armChart c z)) r)
      (Subtype.ext (West.attachment.pushout.closed_left.injective p))
    rw [annulusCoords_at] at b
    obtain ⟨v, rfl, hv⟩ : ∃ v, r = ClosedBand.right v ∧ v ≤ d :=
      ⟨⟨_, sub_nonneg.mpr r.prop.2, b.trans d.prop.2⟩,
        Subtype.ext (by change _ = -(1 - r.val - 1); ring),b.le⟩
    obtain ⟨rfl, rfl⟩ := (filledSplitting.sideInclusion c).seamCollar_inj (e.symm.trans (f v hv z))
    exact ⟨z, Compression.trimInBoundary_inj PrismCut.width c (k.trans (l z).symm), rfl⟩
  rintro ⟨z, rfl, rfl⟩
  rw [l]
  exact g z

abbrev ExoticSphere.Decomposition.Compression.exteriorEmbedding :=
  (Compression.matchesArmCollars c).exterior

end

end OAI.Geometry
