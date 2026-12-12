import OAI.Geometry.ExoticSphere.Decomposition.SeamOrientations

/-!
Each of the two western page manifolds is the union of a product piece and a cable piece along their
common torus.
-/

namespace OAI.Geometry

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

open ExoticSphere.Decomposition
open Manifold.Gluing Manifold.Cutting
open Set Function Filter _root_.Topology
open ExoticSphere.Incidence ExoticSphere.Lattice Manifold.TorusGluing
open ExoticSphere.Lattice.AttachingRegions
open Manifold.Surface Manifold.TangentOrientation
open ExoticSphere.Decomposition.Seams
open Sum (inl inr)
open ExoticSphere.Lattice.WestDecomposition
open ExoticSphere.Lattice.HorizontalFace

def ExoticSphere.Decomposition.Western.verticalIndexB (i : FreeIndex) : VerticalPort := ![
    inl 1, inr (inl Pants.B), inr (inr Pants.B)] i

def ExoticSphere.Decomposition.Western.verticalIndexC (i : FreeIndex) : VerticalPort := ![
    inl 2, inr (inl Pants.C), inr (inr Pants.C)] i

def ExoticSphere.Decomposition.Western.verticalIndex (c : Bool) :=
  cond c Western.verticalIndexC Western.verticalIndexB

def ExoticSphere.Decomposition.Western.verticalTori :=
  Sum.elim (fun (x : FreeIndex × Angles) => verticalCharts.chart (Western.verticalIndexB x.1) x.2)
    (fun (x : FreeIndex × Angles) => verticalCharts.chart (Western.verticalIndexC x.1) x.2)

def ExoticSphere.Decomposition.Western.transposeTori (x : FreeIndex × Angles) :
    FreeIndex × Angles :=
  (x.1, TorusMatrix.swap.act x.2)

def ExoticSphere.Decomposition.Western.exteriorGluing :
    Manifold.Collars.Gluing verticalPieces (bodyB.sum bodyC) cutBody (freeBoundary.sum freeBoundary)
      Western.verticalTori (Sum.map Western.transposeTori Western.transposeTori) := by
  apply Manifold.Collars.Gluing.ofGluing faceQuotient (Diffeomorph.refl ..) false
  · rintro (⟨i,x⟩|⟨i,x⟩)
    · refine (realizes_faceGluing.src.map_chart (inl i) x).trans ?_
      change nodePieceCharts.chart (routeB.index i) ((1 : TorusMatrix).act x) = _
      rw [TorusMatrix.one_act]
      fin_cases i <;> rfl
    · refine (realizes_faceGluing.src.map_chart (inr i) x).trans ?_
      change nodePieceCharts.chart (routeC.index i) ((1 : TorusMatrix).act x) = _
      rw [TorusMatrix.one_act]
      fin_cases i <;> rfl
  · rintro (⟨i,x⟩|⟨i,x⟩)
    · exact realizes_faceGluing.dest.map_chart (inl i) x
    · exact realizes_faceGluing.dest.map_chart (inr i) x

def ExoticSphere.Decomposition.Western.includePageB :
    Manifold.Collars.BodyEmbedding portsB.body cutBody :=
  Manifold.Collars.BodyEmbedding.compose (Manifold.Collars.BodyEmbedding.ofCollarEquiv
      IdentifyB.cusp_compatible.symm) (Manifold.Collars.BodyEmbedding.compose
      (Manifold.Collars.BodyEmbedding.includeLeft ..) Western.exteriorGluing.R)

def ExoticSphere.Decomposition.Western.includePageC :
    Manifold.Collars.BodyEmbedding IdentifyC.filledBody cutBody :=
  Manifold.Collars.BodyEmbedding.compose (Manifold.Collars.BodyEmbedding.ofCollarEquiv
      IdentifyC.filled_compatible.symm) (Manifold.Collars.BodyEmbedding.compose
      (Manifold.Collars.BodyEmbedding.includeRight ..) Western.exteriorGluing.R)

abbrev ExoticSphere.Decomposition.Western.exteriorInSeparator :
    CutSpace → heightSplitting.westPiece.bd.X :=
  (WestDecomposition.split West.attachment).i

lemma ExoticSphere.Decomposition.Western.exteriorInSeparatorEmb :
    IsClosedEmbedding exteriorInSeparator :=
  (WestDecomposition.split West.attachment).pushout.closed_left

lemma ExoticSphere.Decomposition.Western.exteriorInSeparatorReg :
    cutBody.inner.domain.atlas.LocalDiffeo heightSplitting.westPiece.bd.atlas
      (Western.exteriorInSeparator ∘ cutBody.inner.f) :=
  (split_atlas West.attachment).red

local instance : CompactSpace CutSpace := Western.exteriorInSeparatorEmb.compactSpace
local instance : T2Space CutSpace := Western.exteriorInSeparatorEmb.isEmbedding.t2Space
local instance : SecondCountableTopology heightSplitting.westPiece.bd.X := heightSplitting.westPiece.region.boundary_secondCountable
local instance : SecondCountableTopology CutSpace :=
  Western.exteriorInSeparatorEmb.isEmbedding.isInducing.secondCountableTopology

def ExoticSphere.Decomposition.Western.exterior : Manifold.Collars.CompactPiece 2 where
  bd := freeBoundary
  cell := {
    X := CutSpace
    manifold := cutBody
    compact := inferInstance
    orientation := Manifold.Orientation.pullOrientation Western.exteriorInSeparatorReg heightSplitting.boundaryOrientation.neg }

lemma ExoticSphere.Decomposition.Western.exteriorInSeparatorPos :
    Manifold.Orientation.PreservesOrientation Western.exterior.cell.orientation
      heightSplitting.boundaryOrientation.neg (Western.exteriorInSeparator ∘ cutBody.inner.f) :=
  Manifold.Orientation.positive_pullOrientation Western.exteriorInSeparatorReg
    heightSplitting.boundaryOrientation.neg

def ExoticSphere.Decomposition.Western.filledBody : Bool → Manifold.Collars.CompactBody freeBoundary
  | false => Manifold.Collars.BodyEmbedding.inducedBody Western.exterior Western.includePageB
  | true => { Manifold.Collars.BodyEmbedding.inducedBody Western.exterior Western.includePageC with orientation := (Manifold.Collars.BodyEmbedding.inducedBody Western.exterior Western.includePageC).orientation.neg.neg }

def ExoticSphere.Decomposition.Western.filledPage (c : Bool) : Manifold.Collars.CompactPiece 2 := { bd := freeBoundary, cell := Western.filledBody c }

def ExoticSphere.Decomposition.Western.pageOrientation :
    (c : Bool) → Orientation.Field (Western.filledPage c).body.inner.domain
  | false => (Western.filledPage false).cell.orientation
  | true => (Manifold.Collars.BodyEmbedding.inducedBody Western.exterior Western.includePageC).orientation.neg

lemma ExoticSphere.Decomposition.Western.pageOrientation_true :
    Western.pageOrientation true = (Western.filledPage true).cell.orientation.neg :=
  (AtlasOrientation.neg_neg (Western.pageOrientation true)).symm

def ExoticSphere.Decomposition.Western.orientedPage (c : Bool) : Manifold.Collars.CompactPiece 2 :=
  { Western.filledPage c with cell := { (Western.filledPage c).cell with orientation := Western.pageOrientation c } }

def ExoticSphere.Decomposition.Western.pageInExterior :
    (c : Bool) → Manifold.Collars.BodyEmbedding (Western.filledPage c).body cutBody
  | false => Western.includePageB
  | true => Western.includePageC

def ExoticSphere.Decomposition.Western.pageInSeparator (c) :
    (Western.filledPage c).X → heightSplitting.westPiece.bd.X :=
  Western.exteriorInSeparator ∘ (Western.pageInExterior c).point

lemma ExoticSphere.Decomposition.Western.pageInSeparatorEmb (c) :
    IsClosedEmbedding (Western.pageInSeparator c) :=
  Western.exteriorInSeparatorEmb.comp (Western.pageInExterior c).emb

lemma ExoticSphere.Decomposition.Western.pageInSeparatorPos (c) :
    Manifold.Orientation.PreservesOrientation (Western.filledPage c).cell.orientation
      heightSplitting.boundaryOrientation.neg (Western.pageInSeparator c ∘
        (Western.filledPage c).body.inner.f) := by
  rw [show Western.pageInSeparator c ∘ (Western.filledPage c).body.inner.f =
      (Western.exteriorInSeparator ∘ cutBody.inner.f) ∘ (Western.pageInExterior c).inside
    from funext fun x => congrArg Western.exteriorInSeparator ((Western.pageInExterior c).formula x).symm]
  have :
      Manifold.Orientation.PreservesOrientation (Western.filledPage c).cell.orientation
        Western.exterior.cell.orientation (Western.pageInExterior c).inside := by
    cases c
    · exact Manifold.Orientation.positive_pullOrientation Western.includePageB.reg
        Western.exterior.cell.orientation
    · change Manifold.Orientation.PreservesOrientation (Manifold.Collars.BodyEmbedding.inducedBody
          Western.exterior Western.includePageC).orientation.neg.neg _ _
      rw [AtlasOrientation.neg_neg]
      exact Manifold.Orientation.positive_pullOrientation Western.includePageC.reg
        Western.exterior.cell.orientation
  exact this.comp Western.exteriorInSeparatorPos

def ExoticSphere.Decomposition.Western.cusp : Bool → Fin 3
  | false => Pants.B
  | true => Pants.C

def ExoticSphere.Decomposition.Western.numEnds : Bool → ℕ
  | false => 3
  | true => 4

def ExoticSphere.Decomposition.Western.ends :
    (c : Bool) → PortIndexing (Western.cusp c) (Western.numEnds c)
  | false => portsB
  | true => portsC

def ExoticSphere.Decomposition.Western.unfilledIndex : (c : Bool) → Fin 3 → Fin (Western.numEnds c)
  | false => id
  | true => Fin.succ

open ExoticSphere.Lattice.Surgery ExoticSphere.Lattice.SolidTorus

def ExoticSphere.Decomposition.Western.fillingChart (x : smoothTorus.X) : Fin 4 × Angles :=
  (0, fillingShear.act x)

def ExoticSphere.Decomposition.Western.solidFilling :
    Manifold.Collars.Gluing portsC.body solid (Western.filledPage true).body smoothTorus
      Western.fillingChart id := by
  apply Manifold.Collars.Gluing.ofGluing IdentifyC.cuspQuotient (Diffeomorph.refl ..) false
  · intro x; exact IdentifyC.realizes_cuspGluing.src.map_chart () x
  · intro x; refine (IdentifyC.realizes_cuspGluing.dest.map_chart () x).trans ?_
    change inr ((1 : TorusMatrix).act x) = _
    rw [TorusMatrix.one_act]
    rfl

def ExoticSphere.Decomposition.Western.fillingInclusion :
    (c : Bool) → Manifold.Collars.BodyEmbedding (Western.ends c).body (Western.filledPage c).body
  | false => .refl _
  | true => Western.solidFilling.L

def ExoticSphere.Decomposition.Western.unfilledPage (c : Bool) :
    Manifold.Collars.CompactPiece 2 where
  bd := tori (Fin (Western.numEnds c))
  cell := Manifold.Collars.BodyEmbedding.inducedBody (Western.filledPage c) (Western.fillingInclusion c)
  compact_edge := by
    have : CompactSpace Angles := inferInstanceAs (CompactSpace (Circle × Circle))
    exact ⟨Set.univ_prod_univ ▸ (isCompact_univ (X := Fin (Western.numEnds c))).prod
      (isCompact_univ (X := Angles))⟩

lemma ExoticSphere.Decomposition.Western.fillingInclusionPos (c) :
    Manifold.Orientation.PreservesOrientation (Western.unfilledPage c).cell.orientation
      (Western.filledPage c).cell.orientation (Western.fillingInclusion c).inside :=
  Manifold.Orientation.positive_pullOrientation (Western.fillingInclusion c).reg
    (Western.filledPage c).cell.orientation

lemma ExoticSphere.Decomposition.Western.fillingInclusion_cuff (c) (i : FreeIndex) (x) (h) :
    (Western.fillingInclusion c).point ((Western.ends c).body.collar.map
        ((Western.unfilledIndex c i, x), h)) =
      (Western.filledPage c).body.collar.map ((i, x), h) := by
  cases c
  · rfl
  change IdentifyC.fillCusp _ = IdentifyC.filledBody.collar.map ((i, x), h)
  rw [IdentifyC.cuspQuotient.map_freeCollar]
  congr 1
  change _ = IdentifyC.cuspWithSolid.collar.map (IdentifyC.cuspGluing.free _, _)
  have openEye : IdentifyC.cuspGluing.free (i, x) = inl (Western.unfilledIndex true i, x) := by
    refine (IdentifyC.realizes_cuspGluing.free.map_chart i x).trans ?_
    change IdentifyC.cuspCharts.chart _ ((1 : TorusMatrix).act x) = _
    rw [TorusMatrix.one_act]
    fin_cases i <;> rfl
  rw [openEye]
  rfl

def ExoticSphere.Decomposition.Western.pantsIndex : Bool → ExoticSphere.Incidence.Seam
  | false => 4
  | true => 5

abbrev ExoticSphere.Decomposition.Western.pantsVertex (c) := vertex (Western.pantsIndex c)

abbrev ExoticSphere.Decomposition.Western.cablePiece (c) := vertex (cableVertex c)

def ExoticSphere.Decomposition.Western.pantsGluingLeg : (c : Bool) → LegIndex (Western.pantsIndex c)
  | false => (2 : Fin 3)
  | true => (2 : Fin 3)

def ExoticSphere.Decomposition.Western.cableGluingLeg : (c : Bool) → LegIndex (cableVertex c)
  | false => (1 : Fin 2)
  | true => (1 : Fin 2)

def ExoticSphere.Decomposition.Western.fiberTwist : Bool → ℤ
  | false => 2
  | true => 1

def ExoticSphere.Decomposition.Western.cableMatrix (c : Bool) : TorusMatrix :=
  TorusMatrix.swap * TorusMatrix.shear (-Western.fiberTwist c)

def ExoticSphere.Decomposition.Western.pantsGluingChart (c) (x : Angles) :
    (Western.pantsVertex c).bd.X :=
  (legCharts _).chart (Western.pantsGluingLeg c) ((TorusMatrix.shear (-Western.fiberTwist c)).act x)

def ExoticSphere.Decomposition.Western.cableGluingChart (c) (x : Angles) :
    (Western.cablePiece c).bd.X :=
  (legCharts _).chart (Western.cableGluingLeg c) ((Western.cableMatrix c).act x)

lemma ExoticSphere.Decomposition.Western.transpose_cableMatrix (c x) :
    TorusMatrix.swap.act ((Western.cableMatrix c).act x) =
      (TorusMatrix.shear (-Western.fiberTwist c)).act x := by
  rw [← TorusMatrix.mul_act]; cases c <;> rfl

lemma ExoticSphere.Decomposition.Western.cableMatrix_eq (c) (x y : Circle) :
    (Western.cableMatrix c).act (x, y) = (y, x*y^(-Western.fiberTwist c)) := by
  rw [Western.cableMatrix, TorusMatrix.mul_act, TorusMatrix.shear_act]
  simp [TorusMatrix.act, TorusMatrix.swap]

lemma ExoticSphere.Decomposition.Western.pInB (x : Angles) :
    Western.pantsGluingChart false x = (CircleProduct.parametrization 3).chart 2 x := by
  change (CircleProduct.parametrization 3).chart 2 ((TorusMatrix.shear 2).act _) = _
  rw [← TorusMatrix.mul_act]
  exact congrArg _ (TorusMatrix.one_act x)

lemma ExoticSphere.Decomposition.Western.pInC (x : Angles) :
    Western.pantsGluingChart true x = (CircleProduct.parametrization 3).chart 2 x := by
  change (CircleProduct.parametrization 3).chart 2 ((TorusMatrix.shear 1).act _) = _
  rw [← TorusMatrix.mul_act]
  exact congrArg _ (TorusMatrix.one_act x)

def ExoticSphere.Decomposition.Western.vertexGluing (c) :
    Manifold.Collars.Gluing (Western.pantsVertex c).body (Western.cablePiece c).body
      (Western.filledPage c).body smoothTorus (Western.pantsGluingChart c)
      (Western.cableGluingChart c) := by
  cases c
  · refine Manifold.Collars.Gluing.transport ?_ IdentifyB.cusp_compatible
    apply Manifold.Collars.Gluing.ofGluing quotientB (Western.cableMatrix false).diffeomorph true
    · intro x
      refine (realizes_nodeB.dest.map_chart () ((Western.cableMatrix false).act x)).trans ?_
      change chartsB.chart _ (TorusMatrix.swap.act _) = _
      rw [Western.transpose_cableMatrix]
      rfl
    · intro x
      refine (realizes_nodeB.src.map_chart () ((Western.cableMatrix false).act x)).trans ?_
      change chartsB.chart _ ((1 : TorusMatrix).act _) = _
      rw [TorusMatrix.one_act]
      rfl
  · refine Manifold.Collars.Gluing.transport ?_ IdentifyC.filled_compatible
    apply Manifold.Collars.Gluing.ofGluing quotientC (Western.cableMatrix true).diffeomorph true
    · intro x
      refine (realizes_nodeC.dest.map_chart () ((Western.cableMatrix true).act x)).trans ?_
      change chartsC.chart _ (TorusMatrix.swap.act _) = _
      rw [Western.transpose_cableMatrix]
      rfl
    · intro x
      refine (realizes_nodeC.src.map_chart () ((Western.cableMatrix true).act x)).trans ?_
      change chartsC.chart _ ((1 : TorusMatrix).act _) = _
      rw [TorusMatrix.one_act]
      rfl

lemma ExoticSphere.Decomposition.Western.fillingInclusion_pantsVertex_B (x) :
    (Western.fillingInclusion false).point (CuspB.projection (.inl x)) =
      (Western.vertexGluing false).L.point x :=
  (IdentifyB.homeomorph_apply (inl x)).symm

lemma ExoticSphere.Decomposition.Western.fillingInclusion_pantsVertex_C (x) :
    (Western.fillingInclusion true).point (CuspC.projection (.inl x)) =
      (Western.vertexGluing true).L.point x :=
  (IdentifyC.homeomorph_apply (inl x)).symm

lemma ExoticSphere.Decomposition.Western.fillingInclusion_cablePiece_B (x) :
    (Western.fillingInclusion false).point (CuspB.projection (.inr (.inl x))) =
      (Western.vertexGluing false).R.point ((unfilledPart 6).point x) :=
  (IdentifyB.homeomorph_apply (inr (inl x))).symm

lemma ExoticSphere.Decomposition.Western.fillingInclusion_cablePiece_C (x) :
    (Western.fillingInclusion true).point (CuspC.projection (.inr x)) =
      (Western.vertexGluing true).R.point ((unfilledPart 7).point x) :=
  (IdentifyC.homeomorph_apply (inr (inl x))).symm

lemma ExoticSphere.Decomposition.Western.fillingInclusion_solid_B (x) :
    (Western.fillingInclusion false).point (CuspB.projection (.inr (.inr x))) =
      (Western.vertexGluing false).R.point ((fill false).cap.point x) :=
  (IdentifyB.homeomorph_apply (inr (inr x))).symm

lemma ExoticSphere.Decomposition.Western.solidFilling_cap_C (x) :
    Western.solidFilling.R.point (reverseLongitude x) =
      (Western.vertexGluing true).R.point ((fill true).cap.point x) :=
  (IdentifyC.homeomorph_apply (inr (inr (reverseLongitude x)))).symm

lemma ExoticSphere.Decomposition.Western.pageInExteriorB (x) :
    (Western.pageInExterior false).point (IdentifyB.homeomorph x) = faceProjection
      (.inr (.inl x)) :=
  congrArg (fun x => faceProjection (.inr (.inl x))) (IdentifyB.homeomorph.symm_apply_apply x)

lemma ExoticSphere.Decomposition.Western.pageInExteriorC (x) :
    (Western.pageInExterior true).point (IdentifyC.homeomorph x) = faceProjection (.inr (.inr x)) :=
  congrArg (fun x => faceProjection (.inr (.inr x))) (IdentifyC.homeomorph.symm_apply_apply x)

lemma ExoticSphere.Decomposition.Western.pageInSeparatorP (c x) :
    Western.pageInSeparator c ((Western.vertexGluing c).L.point x) = ungappedVertex
      (Western.pantsIndex c) x := by
  cases c
  · exact (congrArg Western.exteriorInSeparator (Western.pageInExteriorB _)).trans
      (split_left West.attachment (inr (inl (inl x))))
  · exact (congrArg Western.exteriorInSeparator (Western.pageInExteriorC _)).trans
      (split_left West.attachment (inr (inr (inl x))))

lemma ExoticSphere.Decomposition.Western.vertexGluingPosL (c) :
    Manifold.Orientation.PreservesOrientation (Western.pantsVertex c).cell.orientation
      (Western.filledPage c).cell.orientation (Western.vertexGluing c).L.inside := by
  apply (Manifold.Orientation.Boundary.positive_comp_iff (Western.vertexGluing c).L.reg
      (Western.pageInSeparatorPos c)).mpr
  have e :
      (Western.pageInSeparator c ∘ (Western.filledPage c).body.inner.f) ∘
        (Western.vertexGluing c).L.inside =
      ungappedVertex (Western.pantsIndex c) ∘ (Western.pantsVertex c).body.inner.f :=
    funext fun x => (congrArg _ ((Western.vertexGluing c).L.formula x)).trans (Western.pageInSeparatorP c _)
  rw [e]
  exact positive_ungappedVertex _

lemma ExoticSphere.Decomposition.Western.pageInSeparatorQ (c x) :
    Western.pageInSeparator c ((Western.vertexGluing c).R.point x) = ungappedVertex
      (cableVertex c) x := by
  cases c
  · exact (congrArg Western.exteriorInSeparator (Western.pageInExteriorB _)).trans
      (split_left West.attachment (inr (inl (inr x))))
  · exact (congrArg Western.exteriorInSeparator (Western.pageInExteriorC _)).trans
      (split_left West.attachment (inr (inr (inr x))))

lemma ExoticSphere.Decomposition.Western.vertexGluingPosR (c) :
    Manifold.Orientation.PreservesOrientation (Western.cablePiece c).cell.orientation
      (Western.filledPage c).cell.orientation (Western.vertexGluing c).R.inside := by
  apply (Manifold.Orientation.Boundary.positive_comp_iff (Western.vertexGluing c).R.reg
      (Western.pageInSeparatorPos c)).mpr
  have e :
      (Western.pageInSeparator c ∘ (Western.filledPage c).body.inner.f) ∘
        (Western.vertexGluing c).R.inside =
      ungappedVertex (cableVertex c) ∘ (Western.cablePiece c).body.inner.f :=
    funext fun x => (congrArg _ ((Western.vertexGluing c).R.formula x)).trans (Western.pageInSeparatorQ c _)
  rw [e]
  exact positive_ungappedVertex _

lemma ExoticSphere.Decomposition.Western.positive_leg (i) (j : LegIndex i) :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.torusOrientation
      (vertex i).outward ((legCharts i).chart j) := by
  rw [← funext (boundaryCharts_chart i j)]
  exact positive_boundaryCharts _ _

lemma ExoticSphere.Decomposition.Western.positive_pantsGluingChart (c) :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.torusOrientation
      (Western.pantsVertex c).outward (Western.pantsGluingChart c) :=
  (Manifold.Orientation.positive_turn (P := TorusMatrix.shear (-Western.fiberTwist c))
      (by simp [TorusMatrix.det, TorusMatrix.shear])).comp
    (Western.positive_leg _ (Western.pantsGluingLeg c))

lemma ExoticSphere.Decomposition.Western.vertexGluingPos (c) :
    Manifold.Orientation.PreservesOrientation (Manifold.Orientation.rightFirst
        Manifold.Orientation.torusOrientation Manifold.Orientation.bandOrientation)
      (Western.filledPage c).cell.orientation (Western.vertexGluing c).bicollar := by
  have p :=
    (Manifold.Orientation.Boundary.positive_boundary_iff _ _ _ (Western.vertexGluing c).srcLoc).mp
      (Western.positive_pantsGluingChart c)
  have q :
      Manifold.Orientation.PreservesOrientation (Manifold.Orientation.rightFirst
          Manifold.Orientation.torusOrientation Manifold.Orientation.openIntervalOrientation).neg
        (Western.filledPage c).cell.orientation ((Western.vertexGluing c).bicollar ∘
          negativeSide) := by
    rw [show (Western.vertexGluing c).bicollar ∘ negativeSide =
        (Western.vertexGluing c).L.inside ∘ (Western.pantsVertex c).body.innerCollar ∘ Prod.map (Western.pantsGluingChart c) id from
        funext fun _ => (Western.vertexGluing c).bicollar_under ..]
    exact p.comp (Western.vertexGluingPosL c)
  have r :
      Manifold.Orientation.PreservesOrientation (Manifold.Orientation.rightFirst
          Manifold.Orientation.torusOrientation Manifold.Orientation.openIntervalOrientation).neg
        (Manifold.Orientation.rightFirst Manifold.Orientation.torusOrientation
          Manifold.Orientation.bandOrientation)
      negativeSide := by
    rw [← Manifold.Orientation.rightFirst_neg_right]
    exact (Manifold.Orientation.PreservesOrientation.identity
        Manifold.Orientation.torusOrientation).prod
      (Manifold.Orientation.Products.positive_intervalIncl.comp
        Manifold.Orientation.Products.negative_band_reflect).negL
  obtain ⟨x⟩ := angles_nonempty
  exact ((r.pointwise (x, Manifold.Orientation.Products.halfHeight)).of_comp_right
      (q.pointwise _)).everywhere (Western.vertexGluing c).bicollarLoc pipe_conn

lemma ExoticSphere.Decomposition.Western.pathConnected_of_cover {A B C : Type} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace C]
    (a : PathConnectedSpace A) (b : PathConnectedSpace B)
    {f : A → C} {g : B → C} (cf : Continuous f) (cg : Continuous g)
    (all : ∀ z, z ∈ range f ∨ z ∈ range g)
    {x y} (h : f x = g y) : PathConnectedSpace C := by
  rw [pathConnectedSpace_iff_univ, show univ = range f ∪ range g from (eq_univ_of_forall all).symm]
  exact (isPathConnected_range cf).union (isPathConnected_range cg)
    ⟨_, ⟨x, h⟩, mem_range_self y⟩

lemma ExoticSphere.Decomposition.Western.filledPage_conn (c) :
    PathConnectedSpace (Western.filledPage c).X := by
  obtain ⟨x⟩ := angles_nonempty
  exact Western.pathConnected_of_cover (vertex_conn _) (vertex_conn _)
    (Western.vertexGluing c).L.emb.continuous (Western.vertexGluing c).R.emb.continuous
    (Western.vertexGluing c).cover ((Western.vertexGluing c).gluing.commutes x)

lemma ExoticSphere.Decomposition.Western.cableGluingChart_raw (c x t) :
    (Western.cablePiece c).body.collar.map (Western.cableGluingChart c x, t) =
    (unfilledPart (cableVertex c)).point ((baseBody (cableVertex c)).collar.map
        ((twistedCharts (cableVertex c)).chart
      (leg (cableVertex c) (Western.cableGluingLeg c)) ((Western.cableMatrix c).act x), t)) :=
  leg_collar ..

lemma ExoticSphere.Decomposition.Western.unfilledPage_conn (c) :
    PathConnectedSpace (Western.unfilledPage c).X := by
  cases c
  · exact Western.filledPage_conn false
  · obtain ⟨x⟩ := angles_nonempty
    have h := (Western.vertexGluing true).gluing.commutes x
    change (Western.vertexGluing true).L.point _ = (Western.vertexGluing true).R.point
      ((Western.cablePiece true).body.collar.map (Western.cableGluingChart true x, 0)) at h
    rw [Western.cableGluingChart_raw] at h
    refine Western.pathConnected_of_cover (C := region Pants.C)
      (inferInstanceAs (PathConnectedSpace (Circle × (pants 5).complement)))
      (inferInstanceAs (PathConnectedSpace (Circle × (pants 7).complement)))
      (CuspC.isQuotientMap.continuous.comp continuous_inl)
      (CuspC.isQuotientMap.continuous.comp continuous_inr)
      ?_ ((Western.fillingInclusion true).emb.injective ((Western.fillingInclusion_pantsVertex_C _).trans (h.trans (Western.fillingInclusion_cablePiece_C _).symm)))
    intro y
    rcases CuspC.isQuotientMap.surjective y with ⟨z|z,rfl⟩
    · exact Or.inl ⟨z, rfl⟩
    · exact Or.inr ⟨z, rfl⟩

lemma ExoticSphere.Decomposition.Western.unfilledPage_inside_conn (c) :
    PathConnectedSpace (Western.ends c).body.inner.domain.X :=
  letI := Western.unfilledPage_conn c
  ConnectedInterior.pathConnected (Western.unfilledPage c).body

end

end OAI.Geometry
