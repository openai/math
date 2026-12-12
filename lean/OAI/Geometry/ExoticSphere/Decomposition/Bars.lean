import OAI.Geometry.ExoticSphere.Decomposition.SeamOrientations

/-!
Three handle prisms and one cable prism form the eastern bars. The boundary charts locate each
matching cylinder on a prism face.
-/

/-! ## `barPiece` split and exact positions -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Decomposition.Bars
open Decomposition
open Manifold.Gluing Manifold.Cutting
open Set Function Filter _root_.Topology

open Incidence _root_.OAI.Geometry.ExoticSphere.Lattice Manifold.TorusGluing
open Lattice.AttachingRegions
open Manifold.Surface Manifold.TangentOrientation

open Seams _root_.OAI.Geometry.ExoticSphere.Bars
open Bars.Pairing Bars.Transport
open Sum (inl inr)

set_option synthInstance.maxSize 8192

abbrev HandleIndex := Fin 3

abbrev BarIndex := HandleIndex ⊕ Unit

def barIndex : Bar ≃ BarIndex where
  toFun := ![inl 0, inl 1, inl 2, inr ()]
  invFun := Sum.elim Fin.castSucc (fun _ => 3)
  left_inv := by unfold LeftInverse; decide
  right_inv := by unfold RightInverse LeftInverse; decide

abbrev cableCorner := (CollaredCylinder.corner (vertex 6).body).swap

abbrev handleCorner := Handle.corner compatibleAtlas

def handleSlice03 : Manifold.Collars.CornerMap handleCorner bar03 :=
  .reface handleCorner assembly03.endsEquiv.preservesCollar assembly03.cylinder_compatible

def handleSlice12 : Manifold.Collars.CornerMap handleCorner bar12 :=
  .reface handleCorner assembly12.endsEquiv.preservesCollar assembly12.cylinder_compatible

def handleSlice45 : Manifold.Collars.CornerMap handleCorner bar45 :=
  .reface handleCorner assembly45.endsEquiv.preservesCollar assembly45.cylinder_compatible

def cableSlice67 : Manifold.Collars.CornerMap cableCorner bar67 :=
  .reface cableCorner identifyEnds.preservesCollar cylinder_compatible

abbrev lastPair := bar45.amalgam bar67

abbrev lastThree := bar12.amalgam lastPair

def slice : HandleIndex → Manifold.Collars.CornerMap handleCorner Bars.corner :=
  ![handleSlice03.trans (.west bar03 lastThree),
    (handleSlice12.trans (.west bar12 lastPair)).trans (.east bar03 lastThree),
    ((handleSlice45.trans (.west bar45 bar67)).trans (.east bar12 lastPair)).trans (.east bar03 lastThree)]

def cableSlice : Manifold.Collars.CornerMap cableCorner Bars.corner :=
  ((cableSlice67.trans (.east bar45 bar67)).trans (.east bar12 lastPair)).trans
    (.east bar03 lastThree)

open EasternCut (stripGluing cut_glue_equiv)
open Manifold.Gluing.Rounding

local instance doubleCompact : CompactSpace ((vertex 6).bd.sum (vertex 6).bd).X :=
  Manifold.Collars.CompactPiece.doubleCompact _

abbrev cableCut :=
  CollarGluing.canonical ((vertex 6).body.sum (vertex 6).body) (Cylinder.manifold (vertex 6).bd)

abbrev cableAtlas := cableCut.smooth_gluedAtlas

abbrev cableBody := cableCut.swap.roundCorner standard cableCorner.swap _ cableAtlas.flip

abbrev handleBody :=
  Transport.decomposition.swap.roundCorner standard Handle.productCorner _ compatibleAtlas.flip

lemma cable_swap :
    cableBody.PreservesCollar (cableCut.roundCorner standard cableCorner _ cableAtlas)
      (Diffeomorph.refl ..) (Homeomorph.refl _) := by
  have h := cableCut.swap_preservesCollar cableCorner standard cableAtlas
  rw [Reflection.flip_standard] at h
  exact h

abbrev handleCut := Handle.decomposition compatibleAtlas

abbrev handleAtlas := Handle.compatibleAtlas compatibleAtlas

lemma handle_swap :
    handleBody.PreservesCollar (handleCut.roundCorner standard handleCorner _ handleAtlas)
      (Diffeomorph.refl ..) (Homeomorph.refl _) := by
  have h :=
    Transport.decomposition.swap_preservesCollar Handle.productCorner.swap standard compatibleAtlas
  rw [Reflection.flip_standard] at h
  exact h.trans (cut_glue_equiv handleCut handleAtlas standard
      (Handle.rounded compatibleAtlas)).symm

def handleBar (i : HandleIndex) :
    Manifold.Collars.BodyMap handleBody heightSplitting.barPiece.body :=
  (Manifold.Collars.BodyMap.suit handle_swap).trans
    ((slice i).round handleCut stripGluing handleAtlas stripGluing.smooth_gluedAtlas standard)

def cableBar : Manifold.Collars.BodyMap cableBody heightSplitting.barPiece.body :=
  (Manifold.Collars.BodyMap.suit cable_swap).trans
    (cableSlice.round cableCut stripGluing cableAtlas stripGluing.smooth_gluedAtlas standard)

def scatter : Manifold.Collars.BodyDecomposition BarIndex heightSplitting.barPiece.body where
  part := Sum.elim (fun _ => Manifold.Collars.bodyWithBoundary handleBody) (fun _ => Manifold.Collars.bodyWithBoundary cableBody)
  item := Sum.rec handleBar (fun _ => cableBar)
  union := by
    refine Function.bijective_iff_has_inverse.mpr ⟨?_, ?_, ?_⟩
    · exact Sum.elim (fun x => ⟨inl 0, x⟩) (Sum.elim (fun x => ⟨inl 1, x⟩)
        (Sum.elim (fun x => ⟨inl 2, x⟩) (fun x => ⟨inr (), x⟩)))
    · rintro ⟨i|⟨⟩,x⟩
      · fin_cases i <;> rfl
      · rfl
    · rintro (x|x|x|x) <;> rfl

abbrev HandleMatchIndex := Fin 3

abbrev handleMatch (i : HandleIndex) (a : HandleMatchIndex) :=
  Incidence.handleMatch (finProdFinEquiv (i, a))

lemma match_cases : ∀ m, (∃ i a, m = Bars.handleMatch i a) ∨ ∃ j, m = cableMatch j := by decide

lemma handleMatch_bar : ∀ i a, barIndex (matchPath (Bars.handleMatch i a)).bar = inl i := by decide

lemma cableMatch_bar : ∀ j, barIndex (matchPath (cableMatch j)).bar = inr () := by decide

def matchSide : HandleMatchIndex → PrismFace := ![.top, .bottom, .side]

lemma handleMatch_side : ∀ i a, (matchPath (Bars.handleMatch i a)).zone = matchSide a := by decide

lemma cableMatch_side : ∀ j, (matchPath (cableMatch j)).zone = .side := by decide

def encodeMatch : HandleMatchIndex → HandleMatch := ![inl (inl ()), inl (inr ()), inr ()]

def decodeMatch : HandleMatch → HandleMatchIndex := select 0 1 2

def includeHandleMatch : HandleIndex → HandleMatch → Bars.Match :=
  ![inl, inr ∘ inl, inr ∘ inr ∘ inl]

def includeCableMatch : Fin 2 → Bars.Match := inr ∘ inr ∘ inr

def matchIndex : Incidence.Match ≃ Bars.Match where
  toFun := ![
    includeHandleMatch 0 (encodeMatch 0), includeCableMatch 0, includeHandleMatch 2 (encodeMatch 1), includeHandleMatch 0 (encodeMatch 2),
    includeHandleMatch 0 (encodeMatch 1), includeHandleMatch 1 (encodeMatch 2), includeHandleMatch 1 (encodeMatch 0), includeCableMatch 1,
    includeHandleMatch 2 (encodeMatch 0), includeHandleMatch 1 (encodeMatch 1), includeHandleMatch 2 (encodeMatch 2)]
  invFun := Sum.elim (Bars.handleMatch 0 ∘ decodeMatch)
    (Sum.elim (Bars.handleMatch 1 ∘ decodeMatch) (Sum.elim (Bars.handleMatch 2 ∘ decodeMatch) cableMatch))
  left_inv := by unfold LeftInverse; decide
  right_inv := by unfold RightInverse LeftInverse; decide

lemma matchIndex_handleMatch :
    ∀ i a, matchIndex (Bars.handleMatch i a) = includeHandleMatch i (encodeMatch a) := by
  decide

lemma matchIndex_cableMatch : ∀ j, matchIndex (cableMatch j) = includeCableMatch j := by decide

lemma source_index :
    ∀ m, Bars.matching.p.index (matchIndex m) = jointIndexEquiv (matchPath m).start := by
  decide

lemma target_index :
    ∀ m, Bars.matching.q.index (matchIndex m) = jointIndexEquiv (matchPath m).stop := by
  decide

lemma source_matrix : ∀ m, Bars.matching.p.matrix (matchIndex m) = 1 := by decide

lemma target_matrix : ∀ m, Bars.matching.q.matrix (matchIndex m) = (matchPath m).turn := by decide

def matchPipe (m : Incidence.Match) :
    Manifold.Collars.BodyMap (Cylinder.manifold smoothTorus) heightSplitting.matchPiece.body :=
  Manifold.Collars.Cylinder.Tube.incl Bars.gluing (Manifold.Collars.Cylinder.relabel Bars.charts
      matchIndex) (fun _ => false) m

lemma pipe_point (m) (x t) :
    (matchPipe m).point (x, t) = (Bars.charts.chart (matchIndex m) x, t) := rfl

lemma match_start (m) (x) :
    (matchPipe m).edge (inl x) = jointCharts.chart (matchPath m).start x := by
  have h := Bars.realizes_gluing.src.map_chart (matchIndex m) x
  rw [Bars.source_index, source_matrix, TorusMatrix.one_act] at h
  rw [matchPipe, Manifold.Collars.Cylinder.Tube.foot]
  exact h

lemma match_stop (m) (x) :
    (matchPipe m).edge (inr x) = jointCharts.chart (matchPath m).stop
      ((matchPath m).turn.act x) := by
  have h := Bars.realizes_gluing.dest.map_chart (matchIndex m) x
  rw [Bars.target_index, Bars.target_matrix] at h
  rw [matchPipe, Manifold.Collars.Cylinder.Tube.head]
  exact h

def pipes : Manifold.Collars.CylinderDecomposition Incidence.Match heightSplitting.matchPiece where
  component m := (matchPipe m).partition
  union := Manifold.Collars.Cylinder.Tube.union Bars.gluing (Manifold.Collars.Cylinder.relabel Bars.charts matchIndex) (fun _ => false)

def handleVertex (i : HandleIndex) (b : Bool) : Seam :=
  cond b (higherSeam i.castSucc) (lowerSeam i.castSucc)

def handleIdentification : (i : HandleIndex) → (b : Bool) →
    MarkedEquiv (vertex (handleVertex i b)).body (legCharts (handleVertex i b))
      (Handle.attachingBody b) (CircleProduct.parametrization 3)
  | 0, false => assembly03.leftEquiv
  | 0, true => assembly03.rightEquiv
  | 1, false => assembly12.leftEquiv
  | 1, true => assembly12.rightEquiv
  | 2, false => assembly45.leftEquiv
  | 2, true => assembly45.rightEquiv

def endMatchIndex (b : Bool) : HandleMatchIndex := cond b 1 0

def matchMatrix : HandleIndex → HandleMatchIndex → TorusMatrix :=
  ![assembly03.portMap.matrix ∘ encodeMatch, assembly12.portMap.matrix ∘ encodeMatch,
      assembly45.portMap.matrix ∘ encodeMatch]

def legRoute (i) (b) : ComponentMap (IncidentSlots (handleVertex i b)) (Fin 3) :=
  ⟨(handleIdentification i b).componentMap.index ∘ legIndex _,
      (handleIdentification i b).componentMap.matrix ∘ legIndex _⟩

lemma handleIdentification_angle (i b d x) :
    (handleIdentification i b).boundaryEquiv ((boundaryCharts _).chart d x) =
    (CircleProduct.parametrization 3).chart ((legRoute i b).index d)
      (((legRoute i b).matrix d).act x) :=
  (handleIdentification i b).realizes.map_chart (legIndex _ d) x

lemma legRoute_bij : ∀ i b, Bijective (legRoute i b).index := by
  unfold Bijective Injective Surjective; decide

lemma legRoute_sign : ∀ i b d,
    ((legRoute i b).matrix d).c = 0 ∧
    ((legRoute i b).matrix d).det = cond b (-1) 1 := by decide

abbrev selfMatch (i b) := Bars.handleMatch i (endMatchIndex b)

abbrev peripheralMatch (i) := Bars.handleMatch i 2

abbrev vertexInBoundary (i) := heightSplitting.seamToBar ∘ (vertexPieces.item i).point

abbrev matchInBoundary (m) := heightSplitting.matchToBar ∘ (matchPipe m).point

def endIn {X : Type} (b : Bool) : X → X ⊕ X := cond b inr inl

abbrev handleEnd (b : Bool) := Transport.decomposition.i ∘ endIn b

abbrev cableEnd (b : Bool) := cableCut.i ∘ endIn b

def vertexReparam : (b : Bool) → CircleProduct.Space (Handle.pants b) →
    CircleProduct.Space (Handle.pants false) ⊕ CircleProduct.Space (Handle.pants true)
  | false => inl
  | true => inr

lemma handleEnd_vertexReparam (b x) :
    handleEnd b (Handle.includePants b x) = handleCut.i (vertexReparam b x) := by
  cases b <;> rfl

lemma handle_vertex_reparam (i b x) :
    vertexInBoundary (handleVertex i b) ((handleIdentification i b).homeomorph.symm x) =
    (handleBar i).edge (handleEnd b (Handle.includePants b x)) := by
  rw [handleEnd_vertexReparam]
  refine Eq.trans ?_ ((slice i).edge_leftMap handleCut stripGluing (vertexReparam b x)).symm
  fin_cases i <;> cases b <;> rfl

lemma handle_vertex (i b x) :
    vertexInBoundary (handleVertex i b) x =
    (handleBar i).edge (handleEnd b (Handle.includePants b
          ((handleIdentification i b).homeomorph x))) := by
  rw [← handle_vertex_reparam, Homeomorph.symm_apply_apply]

def handleBoundaryMap : HandleIndex → Handle.matchTori.atlas.Diffeo Handle.matchTori.atlas :=
  ![assembly03.portEquiv, assembly12.portEquiv, assembly45.portEquiv]

def includeHandleBoundary : HandleIndex → Handle.matchTori.X → Bars.boundary.X :=
  ![inl, inr ∘ inl, inr ∘ inr ∘ inl]

lemma includeHandleBoundary_angle (i a x) :
    includeHandleBoundary i (Handle.matchCharts.chart a x) = Bars.charts.chart
      (includeHandleMatch i a) x := by
  fin_cases i <;> rfl

lemma handleBoundaryMap_chart (i a x) :
    handleBoundaryMap i (Handle.matchCharts.chart (encodeMatch a) x) =
      Handle.matchCharts.chart (encodeMatch a) ((matchMatrix i a).act x) := by
  fin_cases i
  · exact assembly03.portEquiv_apply _ x
  · exact assembly12.portEquiv_apply _ x
  · exact assembly45.portEquiv_apply _ x

lemma handle_match_reparam (i y t) :
    stripGluing.j (includeHandleBoundary i ((handleBoundaryMap i).symm y), t) =
    (handleBar i).edge (handleCut.j (y, t)) := by
  refine Eq.trans ?_ ((slice i).edge_rightMap handleCut stripGluing (y, t)).symm
  fin_cases i <;> rfl

lemma handle_match (i a x t) :
    matchInBoundary (Bars.handleMatch i a) (x, t) =
    (handleBar i).edge (handleCut.j (Handle.matchCharts.chart (encodeMatch a)
          ((matchMatrix i a).act x), t)) := by
  rw [← handleBoundaryMap_chart, ← handle_match_reparam, Diffeomorph.symm_apply_apply,
      includeHandleBoundary_angle, ← matchIndex_handleMatch]
  rfl

lemma endMatch_eq (i b x t) :
    matchInBoundary (selfMatch i b) (x, t) =
    (handleBar i).edge (handleEnd b (Handle.includeBand b ((matchMatrix i (endMatchIndex b)).act x,
            t))) := by
  rw [handle_match]
  cases b <;> rfl

lemma peripheralMatch_eq (i x t) :
    matchInBoundary (peripheralMatch i) (x, t) =
    (handleBar i).edge (Transport.decomposition.j (Handle.pageParametrization.chart ()
          ((matchMatrix i 2).act x), t)) := by
  rw [handle_match]
  rfl

lemma left_cableFace (x) :
    vertexInBoundary 6 x = cableBar.edge (cableEnd false x) :=
  (cableSlice.edge_leftMap cableCut stripGluing (inl x)).symm

lemma right_cableFace_reparam (x) :
    vertexInBoundary 7 (cableEquiv.homeomorph x) = cableBar.edge (cableEnd true x) :=
  (cableSlice.edge_leftMap cableCut stripGluing (inr x)).symm

lemma right_cableFace (x) :
    vertexInBoundary 7 x = cableBar.edge (cableEnd true (cableEquiv.homeomorph.symm x)) := by
  rw [← right_cableFace_reparam, Homeomorph.apply_symm_apply]

abbrev leftCableLeg := (legIndex 6).symm

abbrev rightCableLeg (j : Fin 2) := (legIndex 7).symm (free67.index j)

lemma cableMatch_stop : ∀ j,
    (matchPath (cableMatch j)).stop = ⟨7,rightCableLeg j⟩ ∧ (matchPath (cableMatch j)).turn = free67.matrix j := by decide

lemma cable_angle (j x) :
    cableEquiv.boundaryEquiv ((boundaryCharts 6).chart (leftCableLeg j) x) =
      (boundaryCharts 7).chart (rightCableLeg j) ((matchPath (cableMatch j)).turn.act x) := by
  rw [boundaryCharts_chart, boundaryCharts_chart, (cableMatch_stop j).2]
  exact cableEquiv.realizes.map_chart j x

lemma cable_matchInBoundary (j x t) :
    matchInBoundary (cableMatch j) (x, t) =
    cableBar.edge (cableCut.j ((boundaryCharts 6).chart (leftCableLeg j) x, t)) := by
  rw [matchInBoundary, comp_apply, pipe_point, matchIndex_cableMatch, boundaryCharts_chart]
  exact (cableSlice.edge_rightMap cableCut stripGluing ((legCharts 6).chart j x, t)).symm

/-! ## Signs -/

lemma positive_matchFace :
    Manifold.Orientation.PreservesOrientation heightSplitting.matchPiece.cell.orientation
      heightSplitting.barPiece.outward (heightSplitting.matchToBar ∘
        heightSplitting.matchPiece.body.inner.f) := heightSplitting.polygon.leftSeamOrientation

lemma positive_vertexFace :
    Manifold.Orientation.PreservesOrientation heightSplitting.seamBody.orientation
      heightSplitting.barPiece.outward (heightSplitting.seamToBar ∘
        heightSplitting.seamBody.manifold.inner.f) :=
      heightSplitting.polygon.leftExteriorOrientation

lemma match_boundaryOrientation :
    heightSplitting.matchPiece.outward = heightSplitting.seamBody.outward.neg := by
  unfold Manifold.Collars.CompactPiece.outward Manifold.Collars.CompactBody.outward
  rw [positive_matchFace.eq_pullOrientation, positive_vertexFace.eq_pullOrientation]
  let p :
      ClosedCut heightSplitting.seamBody.toRegionOver heightSplitting.matchPiece.cell.toRegionOver
        heightSplitting.barPiece.bd :=
    ⟨stripGluing, stripGluing.smooth_gluedAtlas⟩
  exact Orientation.opposite p heightSplitting.barPiece.outward

attribute [local instance] angles_secondCountable

lemma positive_pipe (m) :
    Manifold.Orientation.PreservesOrientation (Manifold.Orientation.withBand
        Manifold.Orientation.torusOrientation) heightSplitting.matchPiece.cell.orientation
      (matchPipe m).inside := by
  apply (Manifold.Orientation.Boundary.bodyMap_positive_iff_on_boundary
      (Manifold.Orientation.Products.cylinderBody smoothTorus)
      heightSplitting.matchPiece.cell.toRegionOver heightSplitting.matchPiece.cell.orientation
      (matchPipe m)
    pipe_conn angles_nonempty (Manifold.Orientation.Products.negative_pipe_left Manifold.Orientation.torusOrientation)).mpr
  change Manifold.Orientation.PreservesOrientation _ heightSplitting.matchPiece.outward _
  rw [show (matchPipe m).edge ∘ inl = jointCharts.chart (matchPath m).start from funext
      (match_start m),
    match_boundaryOrientation]
  exact (positive_jointCharts _).neg

lemma positive_vertexInBoundary (i) :
    Manifold.Orientation.PreservesOrientation (vertex i).cell.orientation
      heightSplitting.barPiece.outward (vertexInBoundary i ∘ (vertex i).body.inner.f) := by
  convert (vertex_inside i).comp positive_vertexFace using 1
  exact funext fun x => congrArg heightSplitting.seamToBar ((vertexPieces.item i).formula x).symm

open Bars.Handle hiding PageSpace

abbrev surfCoord (x : Handle.surfaceBody.inner.domain.X) := (Handle.surfaceBody.inner.f x).val

lemma surfReg : Handle.surfaceBody.inner.domain.atlas.LocalDiffeo smoothTorus.atlas surfCoord :=
  SmoothStructure.localDiffeoAt_inclusion puncturedTorus.oneSidedRegion.inside

/-- One-hole torus in handle pages. -/
def surface : Manifold.Collars.CompactPiece 1 where
  bd := surfaceBoundary
  compact_edge := by
    change CompactSpace (_root_.Unit × _root_.Circle)
    exact ⟨by rw [← Set.univ_prod_univ]; exact Set.finite_univ.isCompact.prod isCompact_univ⟩
  cell := { X := Surface, compact := inferInstance, manifold := Handle.surfaceBody, orientation := Manifold.Orientation.pullOrientation surfReg Manifold.Orientation.torusOrientation }

lemma positive_surface :
    Manifold.Orientation.PreservesOrientation surface.cell.orientation
      Manifold.Orientation.torusOrientation surfCoord :=
  Manifold.Orientation.positive_pullOrientation _ _

lemma positive_well :
    Manifold.Orientation.PreservesOrientation (Manifold.Orientation.rightFirst
        Manifold.Orientation.circleOrientation Manifold.Orientation.bandOrientation)
      Manifold.Orientation.torusOrientation holeChart.collar :=
  (Manifold.Orientation.Surface.positive_slab holeChart.collarWidth).comp
    ((Manifold.Orientation.Surface.positive_of_holomorphicChart scaleQuarter_local).comp
      Manifold.Orientation.TorusMap.positive_exp)

lemma negative_leg :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.circleOrientation.neg
      surface.outward (Prod.mk ()) := by
  apply (Manifold.Orientation.Boundary.positive_boundary_iff surface.cell.toRegionOver _
      surface.cell.orientation (DiscreteProduct.includeFiber_local circleStructure ())).mpr
  apply positive_surface.of_comp_left Subtype.val_injective
  have e :
      surfCoord ∘ surface.body.innerCollar ∘ Prod.map (DiscreteProduct.includeFiber Circle ()) id =
      holeChart.collar ∘ Prod.map id posBand := by
    funext z
    exact congrArg Subtype.val (Handle.surfaceBody.map_innerCollar _)
  rw [e, Manifold.Orientation.rightFirst_neg_left, AtlasOrientation.neg_neg]
  exact ((Manifold.Orientation.PreservesOrientation.identity
        Manifold.Orientation.circleOrientation).prod
      Manifold.Orientation.Products.positive_intervalIncl).comp positive_well

def handlePage : Manifold.Collars.CompactPiece 2 where
  bd := pageBoundary
  cell := {
    X := Handle.PageSpace
    compact := inferInstance
    manifold := page
    orientation := Manifold.Orientation.leftFirst Manifold.Orientation.circleOrientation surface.cell.orientation }

lemma handle_out :
    handlePage.outward = Manifold.Orientation.leftFirst Manifold.Orientation.circleOrientation
      surface.outward.neg := by
  rw [Manifold.Orientation.leftFirst_neg_right]
  exact Manifold.Orientation.Products.boundaryOrientation_leftFirst
    Manifold.Orientation.circleOrientation surface.cell.toRegionOver surface.cell.orientation

lemma positive_handleBoundary :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.torusOrientation
      handlePage.outward (pageParametrization.chart ()) := by
  rw [handle_out]
  exact (Manifold.Orientation.PreservesOrientation.identity
      Manifold.Orientation.circleOrientation).leftProd negative_leg.negR

lemma page_conn : PreconnectedSpace handlePage.body.inner.domain.X := by
  have : PathConnectedSpace handlePage.X := inferInstanceAs (PathConnectedSpace Handle.PageSpace)
  have := ConnectedInterior.pathConnected handlePage.body
  infer_instance

abbrev handleEmbedding (i b) := includePants b ∘ (handleIdentification i b).homeomorph

lemma handleEmbedding_collar (i b d) (hd : (legRoute i b).index d = 0) (x t) :
    handleEmbedding i b ((vertex _).body.collar.map ((Seams.boundaryCharts _).chart d x, t)) =
    page.collar.map (pageParametrization.chart () (((legRoute i b).matrix d).act x), t) := by
  rw [handleEmbedding, comp_apply, (handleIdentification i b).preservesCollar.map_collar,
      handleIdentification_angle, hd, ← selfGluing_free, free_collar]

lemma handleEnd_positive (i) :
    Manifold.Orientation.PreservesOrientation handlePage.cell.orientation
      heightSplitting.barPiece.outward
      ((handleBar i).edge ∘ handleEnd false ∘ page.inner.f) := by
  obtain ⟨d, hd⟩ := (legRoute_bij i false).2 0
  let m := vertex (handleVertex i false)
  let k := (Seams.boundaryCharts _).chart d
  let j := pageParametrization.chart () ∘ ((legRoute i false).matrix d).act
  have t :
      Manifold.Orientation.PreservesOrientation Manifold.Orientation.torusOrientation
        handlePage.outward j :=
    (Manifold.Orientation.positive_turn (P := (legRoute i false).matrix d)
      (by rw [(legRoute_sign i false d).2]; decide)).comp positive_handleBoundary
  have a :=
    (Manifold.Orientation.Boundary.positive_boundary_iff handlePage.cell.toRegionOver _
        handlePage.cell.orientation t.regular).mp t
  have u :
      Manifold.Orientation.PreservesOrientation Manifold.Orientation.torusOrientation m.outward k :=
    positive_boundaryCharts _ d
  have b :=
    ((Manifold.Orientation.Boundary.positive_boundary_iff m.cell.toRegionOver _ m.cell.orientation
          u.regular).mp u).comp
    (positive_vertexInBoundary (handleVertex i false))
  have e :
      (vertexInBoundary (handleVertex i false) ∘ m.body.inner.f) ∘ m.body.innerCollar ∘
        Prod.map k id =
      ((handleBar i).edge ∘ handleEnd false ∘ page.inner.f) ∘ page.innerCollar ∘ Prod.map j id := by
    funext x
    simp only [comp_apply, m.body.map_innerCollar, page.map_innerCollar]
    refine (handle_vertex i false (m.body.collar.inside (Prod.map k id x))).trans ?_
    exact congrArg ((handleBar i).edge ∘ handleEnd false) (handleEmbedding_collar _ _ d hd _ _)
  rw [e] at b
  refine (((a.pointwise ((1, 1), Manifold.Orientation.Products.halfHeight))).of_comp_right
      (b.pointwise _)).everywhere ?_ page_conn
  exact ((page.inner.domain.atlas.localDiffeo_inl _).comp Transport.compatibleAtlas.red).comp
    (handleBar i).localDiffeo

def split : Manifold.Collars.Split BarIndex heightSplitting.barPiece := scatter.split

def handlePrism (i : HandleIndex) : Manifold.Collars.Prism (split.part (inl i)) where
  page := handlePage
  slit := Transport.decomposition.swap
  smoothCut := Transport.compatibleAtlas.flip
  equiv := .refl _
  boundary_eq _ := rfl
  topOrientation := (split.positive_edge (inl i)).of_comp_left
    (split.bodyDecomposition.edge_embedding (inl i)).injective (handleEnd_positive i)

def cablePrism : Manifold.Collars.Prism (split.part (inr ())) where
  page := vertex 6
  slit := cableCut.swap
  smoothCut := cableAtlas.flip
  equiv := .refl _
  boundary_eq _ := rfl
  topOrientation := by
    apply (split.positive_edge (inr ())).of_comp_left
      (split.bodyDecomposition.edge_embedding (inr ())).injective
    convert positive_vertexInBoundary 6 using 1
    exact funext fun x => (left_cableFace _).symm

/-! ## Bars -/

def prisms : (i : BarIndex) → Manifold.Collars.Prism (split.part i) :=
  Sum.rec handlePrism (fun _ => cablePrism)

def reindex {n : ℕ} {M : Manifold.Collars.CompactPiece n} {ι κ : Type}
    (s : Manifold.Collars.Split ι M) (e : κ ≃ ι) : Manifold.Collars.Split κ M where
  part i := s.part (e i)
  incl i := s.incl (e i)
  union := s.union.comp (Equiv.sigmaCongrLeft e).bijective
  extendsPart i := s.extendsPart (e i)

lemma matchInBoundary_subset (m) :
    range (matchInBoundary m) ⊆
    (split.incl (barIndex (matchPath m).bar)).edge '' faceRange (prisms _) (matchPath m).zone := by
  rintro _ ⟨⟨x, t⟩, rfl⟩
  rcases match_cases m with ⟨i,a,rfl⟩ | ⟨j,rfl⟩
  · rw [handleMatch_bar, handleMatch_side]
    fin_cases a
    · exact ⟨_, ⟨_, rfl⟩, (endMatch_eq i false x t).symm⟩
    · exact ⟨_, ⟨_, rfl⟩, (endMatch_eq i true x t).symm⟩
    · exact ⟨_, ⟨_, rfl⟩, (peripheralMatch_eq i x t).symm⟩
  rw [cableMatch_bar, cableMatch_side]
  exact ⟨_, ⟨_, rfl⟩, (cable_matchInBoundary j x t).symm⟩

def decomposition : BarDecomposition Seams.decomposition where
  bars := reindex split barIndex
  prisms i := prisms (barIndex i)
  pipes := pipes
  foot := match_start
  head := match_stop
  layout := matchInBoundary_subset
  low b := by
    change range (vertexInBoundary (lowerSeam b)) ⊆ (split.incl (barIndex b)).edge '' faceRange
      (prisms _) .top
    obtain ⟨k, rfl⟩ := barIndex.symm.surjective b
    rw [barIndex.apply_symm_apply]
    rintro _ ⟨x, rfl⟩
    rcases k with i|⟨⟩
    · exact ⟨_, ⟨_, rfl⟩, (handle_vertex i false x).symm⟩
    · exact ⟨_, ⟨_, rfl⟩, (left_cableFace x).symm⟩
  high b := by
    change range (vertexInBoundary (higherSeam b)) ⊆ (split.incl (barIndex b)).edge '' faceRange
      (prisms _) .bottom
    obtain ⟨k, rfl⟩ := barIndex.symm.surjective b
    rw [barIndex.apply_symm_apply]
    rintro _ ⟨x, rfl⟩
    rcases k with i|⟨⟩
    · exact ⟨_, ⟨_, rfl⟩, (handle_vertex i true x).symm⟩
    · exact ⟨_, ⟨_, rfl⟩, (right_cableFace x).symm⟩

lemma handle_page (i : HandleIndex) : (Bars.decomposition.prisms i.castSucc).page = handlePage := by
  fin_cases i <;> rfl

end Decomposition.Bars

end

end OAI.Geometry.ExoticSphere
