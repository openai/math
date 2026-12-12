import OAI.AlgebraicTopology.GroupoidVanKampen.CollaredStar
import OAI.Geometry.ExoticSphere.CapGluing

/-!
When the vertex groups have trivial image, the exterior has free fundamental group on four
generators. The polygon words give a basis of meridians killed by capping, proving simple
connectivity.
-/

namespace OAI.Geometry.ExoticSphere.ExteriorFundamentalGroup

open Set Function Metric Filter unitInterval _root_.Topology TopologicalSpace _root_.Manifold
  Manifold.Gluing Manifold.Surface
open BoundaryFraming BoundaryFraming.ArcCoordinates
open OAI.AlgebraicTopology.GroupoidVanKampen OAI.AlgebraicTopology.GroupoidVanKampen.Transport Real
open scoped PathOrder ContDiff
noncomputable section
variable {n : ℕ} (i : ArcIndex n)

def traverse : Curve ↑ClosedBand :=
  ⟨Icc.convexComb (ClosedBand.left 0) (ClosedBand.right 0), by fun_prop⟩

@[simp] lemma traverse_zero : traverse 0 = ClosedBand.left 0 := Icc.convexComb_zero ..

@[simp] lemma traverse_one : traverse 1 = ClosedBand.right 0 := Icc.convexComb_one ..

lemma traverse_coord (t : I) : normalizedParam (traverse t) = t.val := by
  change normalizedParam (Icc.convexComb _ _ t) = _; rw [normalizedParam, Icc.coe_convexComb]; simp; ring

def startTime : I :=
  ⟨offset i / arcCount n, div_nonneg (offset_nonneg i) (arcCount_pos _).le,
      (div_le_one (arcCount_pos _)).mpr (by linarith only [offset_le i])⟩

def middleTime : I :=
  ⟨(offset i+1)/arcCount n, div_nonneg (by linarith only [offset_nonneg i]) (arcCount_pos _).le,
 (div_le_one (arcCount_pos _)).mpr (by linarith only [offset_le i])⟩

def endTime : I :=
  ⟨(offset i+2)/arcCount n, div_nonneg (by linarith only [offset_nonneg i]) (arcCount_pos _).le,
 (div_le_one (arcCount_pos _)).mpr (by linarith only [offset_le i])⟩

lemma start_le_middle : startTime i ≤ middleTime i :=
  div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (arcCount_pos _).le

lemma middle_le_end : middleTime i ≤ endTime i :=
  div_le_div_of_nonneg_right (add_le_add_right (by norm_num : (1 : ℝ) ≤ 2) _) (arcCount_pos _).le

abbrev westSegment : Curve Circle :=
  (⟨pieceArc i, continuous_pieceArc i⟩ : C(↑ClosedBand, Circle)).comp traverse

abbrev barSegment : Curve Circle :=
  (⟨bandArc i, continuous_bandArc i⟩ : C(↑ClosedBand, Circle)).comp traverse

abbrev positiveLoop := Manifold.TorusModel.Tube.positiveCircleLoop.toContinuousMap

lemma part_west : part positiveLoop (startTime i) (middleTime i) = westSegment i := by
  apply ContinuousMap.ext; intro t
  change Circle.exp _ = Circle.exp (_* (offset i+ normalizedParam (traverse t)))
  congr 1; change 2*π*(Icc.convexComb _ _ t).val = angularStep n * _
  rw [traverse_coord, Icc.coe_convexComb, angularStep]
  dsimp only [middleTime, startTime]; ring

lemma part_bar : part positiveLoop (middleTime i) (endTime i) = barSegment i := by
  apply ContinuousMap.ext; intro t
  change Circle.exp _ = Circle.exp (_* (offset i + 1 + normalizedParam (traverse t)))
  congr 1; change 2*π*(Icc.convexComb (middleTime i) _ t).val = angularStep n * _; rw [traverse_coord, Icc.coe_convexComb, angularStep]; dsimp only [middleTime, endTime]; ring

@[simp] lemma startTime_zero : startTime (0 : ArcIndex n) = 0 := by
  apply Subtype.ext; simp [startTime]

lemma west_start : pieceArc (0 : ArcIndex n) (ClosedBand.left 0) = 1 := by
  simp only [pieceArc, offset_first, normalizedParam_left, zero_add,
      ArcCoordinates.circleParam_zero]

lemma endTime_last (h : i.val = n) : endTime i = 1 := by
  apply Subtype.ext; simp [endTime, offset_last i h, (arcCount_pos _).ne']

lemma end_eq_next_start (h : i.val < n) : endTime i = startTime (ArcCoordinates.next i) := by
  apply Subtype.ext; simp only [endTime, startTime, ArcCoordinates.offset_next i h]

variable {G : Type*} [Group G] (T : Transport Circle G)

lemma read_step :
    T.read (part positiveLoop (startTime i) (endTime i)) = T.read (westSegment i)*T.read
      (barSegment i) := by
  rw [T.sub_split positiveLoop (start_le_middle i) (middle_le_end i), part_west, part_bar]

lemma read_prefix :
    T.read (part positiveLoop 0 (endTime i)) = T.read (part positiveLoop 0 (startTime i)) *
      (T.read (westSegment i)*T.read (barSegment i)) := by
  rw [T.sub_split positiveLoop (show 0 ≤ startTime i from bot_le) ((start_le_middle i).trans
        (middle_le_end i)), read_step]

def stepHolonomy (i : ArcIndex n) : G := T.read (westSegment i)*T.read (barSegment i)

lemma read_first (n : ℕ) :
    T.read (part positiveLoop 0 (endTime (0 : ArcIndex n))) = stepHolonomy T (0 : ArcIndex n) := by
  rw [read_prefix, startTime_zero, part_self, T.const, one_mul]; rfl

lemma read_next {j : ArcIndex n} (hx : (i : ℕ)+1 = j.val) :
    T.read (part positiveLoop 0 (endTime j)) = T.read (part positiveLoop 0 (endTime i))*stepHolonomy
      T j := by
  rw [read_prefix j]; have h : i.val<n := by omega
  rw [end_eq_next_start _ h, show ArcCoordinates.next i = j from Fin.ext (by
    obtain ⟨i, hi⟩ := i; rw [ArcCoordinates.next, finRotate_of_lt (show i < n from h)]; exact hx)]; rfl

lemma read_last (h : (i : ℕ) = n) :
    T.read positiveLoop = T.read (part positiveLoop 0 (endTime i)) := by
  rw [endTime_last i h, part_zero_one]

lemma read_four :
    T.read positiveLoop = stepHolonomy T (0 : ArcIndex 3)*stepHolonomy T
      (1 : ArcIndex 3)*stepHolonomy T (2 : ArcIndex 3)*stepHolonomy T (3 : ArcIndex 3) := by
  rw [read_last 3 T (n := 3) rfl, read_next (n := 3) (j := 3) 2 T rfl,
      read_next (n := 3) (j := 2) 1 T rfl, read_next (n := 3) (j := 1) 0 T rfl, read_first]

lemma read_two :
    T.read positiveLoop = stepHolonomy T (0 : ArcIndex 1)*stepHolonomy T (1 : ArcIndex 1) := by
  rw [read_last 1 T (n := 1) rfl, read_next (n := 1) (j := 1) 0 T rfl, read_first]

lemma read_three :
    T.read positiveLoop = stepHolonomy T (0 : ArcIndex 2)*stepHolonomy T
      (1 : ArcIndex 2)*stepHolonomy T (2 : ArcIndex 2) := by
  rw [read_last 2 T (n := 2) rfl, read_next (n := 2) (j := 2) 1 T rfl,
      read_next (n := 2) (j := 1) 0 T rfl, read_first]

end

end OAI.Geometry.ExoticSphere.ExteriorFundamentalGroup

/-!
## Layout of the compact star in W

At this step, supply path connectedness and hypotheses of collapse for certain group images
in `Condition`.
-/

namespace OAI.Geometry.ExoticSphere.ExteriorFundamentalGroup

open Set Function Metric Filter _root_.Topology TopologicalSpace _root_.Manifold Manifold.Gluing
  Manifold.Surface Manifold.TorusGluing
open _root_.OAI.Geometry.ExoticSphere.Lattice Lattice.CircleProduct Lattice.CableFilling Lattice.AttachingRegions Bars Bars.Pairing
  Bars.Attachment BoundaryFraming Manifold.Gluing.PairedCylinder
open Sum (inl inr)
open Manifold.Gluing.BoundaryPairing (SmoothGluing reflDiffeo)
open OAI.AlgebraicTopology.GroupoidVanKampen OAI.AlgebraicTopology.GroupoidVanKampen.CollarGluing
  OAI.AlgebraicTopology.GroupoidVanKampen.Transport
open scoped PathOrder ContDiff
noncomputable section
set_option synthInstance.maxSize 8192

abbrev Piece0 := CircleProduct.Space FourthHoleFilling.pants

abbrev Piece3 := CircleProduct.Space CuspA.pants

abbrev Piece1 := CircleProduct.Space Lattice.Pants.pants

abbrev Piece4 := CircleProduct.Space CuspB.nodePants.pants

abbrev Piece5 := CircleProduct.Space CuspC.nodePants.pants

abbrev BarIndex := Quad Unit

def indexEquiv : Fin 4 ≃ BarIndex where
  toFun i := componentInclusion i ()
  invFun := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (Sum.elim (fun _ => 2) (fun _ => 3)))
  left_inv := by unfold LeftInverse; decide
  right_inv := by unfold RightInverse LeftInverse; decide

-- Bundle path hypotheses for use in the conditional layouts.
class ConnectedPieces : Prop where
  piece0 : PathConnectedSpace Piece0
  piece1 : PathConnectedSpace Piece1
  piece3 : PathConnectedSpace Piece3
  piece4 : PathConnectedSpace Piece4
  piece5 : PathConnectedSpace Piece5
  cable6 : PathConnectedSpace Cable6
  cable7 : PathConnectedSpace Cable7
  handleBar : PathConnectedSpace Handle.Cylinder
  cableBar : PathConnectedSpace CableBar
attribute [instance] ConnectedPieces.piece0 ConnectedPieces.piece1 ConnectedPieces.piece3
  ConnectedPieces.piece4 ConnectedPieces.piece5 ConnectedPieces.cable6 ConnectedPieces.cable7
  ConnectedPieces.handleBar ConnectedPieces.cableBar
variable [ConnectedPieces]

def rows03 : AttachmentComponents bar03.red.boundaryMap Unit Bool :=
  .dual _ (FourthHoleFilling.filledBody.collar.boundary ((shearCharts height0).chart 0 1))
    (region3.collar.boundary ((shearCharts height3).chart 0 1))

def rows12 : AttachmentComponents bar12.red.boundaryMap Unit Bool :=
  .dual _ (FaceDecomposition.baseProduct.collar.boundary ((shearCharts height1).chart 2 1))
    (FaceDecomposition.baseProduct.collar.boundary ((shearCharts height2).chart 2 1))

def rows45 : AttachmentComponents bar45.red.boundaryMap Unit Bool :=
  .dual _ (region4.collar.boundary ((shearCharts height4).chart 1 1))
    (region5.collar.boundary ((shearCharts height5).chart 1 1))

def rows67 : AttachmentComponents bar67.red.boundaryMap Unit Bool :=
  .dual _ (region6.collar.boundary (freeCharts.chart 0 1)) (region7.collar.boundary
      (freeCharts.chart 1 1))

abbrev lastTwoCollars := (bar45.amalgam bar67).red

abbrev lastThreeCollars := (bar12.amalgam (bar45.amalgam bar67)).red

def lastTwoRows : AttachmentComponents lastTwoCollars.boundaryMap (Unit⊕ Unit) Bool :=
  AttachmentComponents.sumComponents rows45 rows67 (fun _ => rfl) (fun _ => rfl)

def lastThreeRows : AttachmentComponents lastThreeCollars.boundaryMap (Unit ⊕ (Unit⊕Unit)) Bool :=
  AttachmentComponents.sumComponents rows12 lastTwoRows (fun _ => rfl) (fun _ => rfl)

def allRows : AttachmentComponents Bars.corner.red.boundaryMap BarIndex Bool :=
  AttachmentComponents.sumComponents rows03 lastThreeRows (fun _ => rfl) (fun _ => rfl)

def attachingRows := allRows.reindex indexEquiv

@[simp] lemma root_false : attachingRows.baseIndex = false := rfl

def barEnd (i : AttachingRegions.Port) : Fin 4 × Bool :=
  Sum.elim (Sum.elim (fun _ => (0, false)) (fun _ => (0, true)))
  (Sum.elim (Sum.elim (fun _ => (1, false)) (fun _ => (1, true)))
   (Sum.elim (Sum.elim (fun _ => (2, false)) (fun _ => (2, true)))
    (Sum.elim (fun _ => (3, false)) (fun _ => (3, true))))) i

omit [ConnectedPieces] in
private lemma rim_sum_inl {B D : OpenManifold 2} {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (P : CollaredManifold X B) (Q : CollaredManifold Y D) (x : B.X) :
    (P.sum Q).collar.boundary (inl x) = inl (P.collar.boundary x) := rfl

omit [ConnectedPieces] in
private lemma rim_sum_inr {B D : OpenManifold 2} {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (P : CollaredManifold X B) (Q : CollaredManifold Y D) (x : D.X) :
    (P.sum Q).collar.boundary (inr x) = inr (Q.collar.boundary x) := rfl

-- Maps for flags.
lemma attachingRows_label (k : AttachingRegions.Port) (x : Manifold.TorusModel.Torus) :
    attachingRows.seamIndex (AttachingRegions.body.collar.boundary
        (AttachingRegions.charts.chart k x)) = barEnd k := by
  rw [attachingRows,AttachmentComponents.seamIndex_reindex]; rcases k with (k|k)|((k|k)|((k|k)|(k|k)))
  all_goals
    simp only [AttachingRegions.charts, charts03, charts12, charts45, charts67,
        AttachingRegions.body, pair03, pair12, pair45, pair67, Parametrization.chart_sum_inl,
        Parametrization.chart_sum_inr]
    simp only [allRows, lastThreeRows, lastTwoRows, rows03, rows12, rows45, rows67]
    repeat first | erw [rim_sum_inl] | erw [rim_sum_inr]
    repeat first | erw [AttachmentComponents.seamIndex_inl] | erw [AttachmentComponents.seamIndex_inr]
    first | erw [AttachmentComponents.dual_inl] | erw [AttachmentComponents.dual_inr]
    rfl

abbrev GraphGroup := FreeGroup (Fin 4)

variable {Y M Y' W K : Type} [TopologicalSpace Y] {Z : SmoothStructure Y 3}
  {S : Manifold.Gluing.CollarGluing vertical.collar horizontal.collar Y}
 {D : S.Smooth Z} [TopologicalSpace M] [TopologicalSpace Y'] {P : Surgery.HandleAttachment D M Y'}
 [TopologicalSpace W] [TopologicalSpace K]
variable (F : BarAttachment P W K)
open OAI.AlgebraicTopology.GroupoidVanKampen.CollarGluing.Star

def generatorIndex : NonTreeEdge attachingRows ≃ Fin 4 where
  toFun x := x.1
  invFun i := (i, ⟨true, by simp⟩)
  left_inv := by
    rintro ⟨i, u, e⟩; cases u; exact (e rfl).elim; rfl
  right_inv _ := rfl

def graphEquiv := FreeGroup.freeGroupCongr generatorIndex

def edgeLabel (x : Fin 4 × Bool) : GraphGroup := if x.2 then FreeGroup.of x.1 else 1

@[simp] lemma map_letter (x : Fin 4 × Bool) :
    graphEquiv (letter attachingRows x) = ExteriorFundamentalGroup.edgeLabel x := by
  rcases x with ⟨k,_|_⟩
  · rw [← root_false, letter_baseIndex, map_one, root_false]; rfl
  change graphEquiv (letter attachingRows (((generatorIndex.symm k) : NonTreeEdge attachingRows).1,
        ((generatorIndex.symm k) : NonTreeEdge attachingRows).2.1)) = FreeGroup.of k
  rw [letter_nonTreeEdge]; simp [graphEquiv]

def graphTransport := (edgeTransport F.pushout attachingRows).mapGroup graphEquiv.toMonoidHom

def barGauge (x : Bars.Space) : GraphGroup := graphEquiv (Star.edgeLabel attachingRows x)

lemma barGauge_apply (s : AttachingRegions.Port) (x : Manifold.TorusModel.Torus) :
    barGauge (Bars.corner.red.boundary (AttachingRegions.body.collar.boundary
          (AttachingRegions.charts.chart s x))) = ExteriorFundamentalGroup.edgeLabel
      (barEnd s) := by
  unfold barGauge; rw [edgeLabel_rim, attachingRows_label, map_letter]

lemma transport_west : (graphTransport F).pull F.pushout.i' = trivialTransport M GraphGroup := by
  rw [graphTransport, mapGroup_pull, edgeTransport_center]; apply Transport.ext; funext c; exact map_one _

lemma transport_bars : (graphTransport F).pull F.pushout.j' = coboundary barGauge := by
  rw [graphTransport, mapGroup_pull, edgeTransport_outer]; apply Transport.ext; funext c; change graphEquiv (_⁻¹ * _) = _; rw [map_mul, map_inv]; rfl

variable [PathConnectedSpace M]
variable (b : M)

structure TrivialVertexGroups : Prop where
  west : loopsMap F.pushout.i' b = 1
  bars : ∀ x, loopsMap F.pushout.j' x = 1

include F in
lemma pathConnected : PathConnectedSpace W := Star.pathConnected F.pushout attachingRows

variable {F b}

def freeGroupEquiv (D : TrivialVertexGroups F b) : LoopGroup W (F.i b) ≃* GraphGroup :=
  (loopGroupEquivFreeGroup F.pushout attachingRows b D.west D.bars).trans graphEquiv

lemma freeGroupEquiv_apply (D : TrivialVertexGroups F b) (p : LoopGroup W (F.i b)) :
    freeGroupEquiv D p = (graphTransport F).rep (F.i b) p := by
  unfold freeGroupEquiv graphTransport; simp only [MulEquiv.trans_apply, loopGroupEquivFreeGroup_apply, rep_mapGroup, MonoidHom.comp_apply]; rfl

end

end OAI.Geometry.ExoticSphere.ExteriorFundamentalGroup

/-!
## Follow the graph word on each actual meridian

It may start at any torus basepoint.
-/

namespace OAI.Geometry.ExoticSphere.ExteriorFundamentalGroup

open Set Function Metric unitInterval Filter _root_.Topology TopologicalSpace _root_.Manifold
  Manifold.Gluing Manifold.Surface Manifold.TorusGluing
open _root_.OAI.Geometry.ExoticSphere.Lattice Lattice.CableFilling Lattice.AttachingRegions Bars Bars.Pairing Bars.Attachment
  BoundaryFraming Manifold.Gluing.PairedCylinder BoundaryFraming.AlternatingStrips
  BoundaryFraming.ArcCoordinates BoundaryFraming.BoundaryCycles
open Sum (inl inr)
open OAI.AlgebraicTopology.GroupoidVanKampen OAI.AlgebraicTopology.GroupoidVanKampen.CollarGluing
  OAI.AlgebraicTopology.GroupoidVanKampen.Transport
open scoped PathOrder ContDiff
noncomputable section
set_option synthInstance.maxSize 8192

variable {Y M Y' W K : Type} [TopologicalSpace Y] {Z : SmoothStructure Y 3}
  {S : Manifold.Gluing.CollarGluing vertical.collar horizontal.collar Y}
 {D : S.Smooth Z} [TopologicalSpace M] [TopologicalSpace Y'] {P : Surgery.HandleAttachment D M Y'}
 [TopologicalSpace W] [TopologicalSpace K] (F : BarAttachment P W K)

-- Outer rim of compact W.
def includeFactor (X : Type) [TopologicalSpace X] (j : Fin 4) : C(X, Quad X) :=
  ⟨componentInclusion j, by
  fin_cases j
  · exact continuous_inl
  · exact continuous_inr.comp continuous_inl
  · exact continuous_inr.comp (continuous_inr.comp continuous_inl)
  · exact continuous_inr.comp (continuous_inr.comp continuous_inr)⟩

def capBoundaryMap (j : Fin 4) : C(ThreeTorus, W) :=
  (CapGluing.framedExterior F).collar.boundaryMap.comp (includeFactor _ j)

lemma capBoundaryMap_apply (j : Fin 4) (x : ThreeTorus) :
    capBoundaryMap F j x = F.exterior.collar.boundary (boundaryFraming F
        (componentInclusion j x)) :=
  CapGluing.framedExterior_collar ..

variable {j : Fin 4} {n : ℕ} {f : ArcIndex n → CycleIndex} (U : FramingOnCycle F j n f)

def westArc (s : CycleIndex) (x : Manifold.TorusModel.Torus) : C(↑ClosedBand, M) :=
  ⟨fun t => (WestCorner.corner P).blue.boundary (pieceCoord s x t), by
  apply (WestCorner.corner P).blue.isClosedEmbedding_boundary.continuous.comp
     (f := fun t => pieceCoord s x t)
  unfold pieceCoord; cases h : pieceForward s <;> simp only [Bool.false_eq_true, ↓reduceIte]
  exact continuous_const.prodMk ClosedBand.neg.continuous; exact continuous_const.prodMk continuous_id⟩

def barArc (s : CycleIndex) (x : Manifold.TorusModel.Torus) : C(↑ClosedBand, Space) :=
  ⟨fun t => Bars.corner.blue.boundary (bandCoord s x t), by
  apply Bars.corner.blue.isClosedEmbedding_boundary.continuous.comp (f := fun t => bandCoord s x t)
  unfold bandCoord; cases h : bandForward s <;> simp only [Bool.false_eq_true, ↓reduceIte]
  exact continuous_const.prodMk ClosedBand.neg.continuous; exact continuous_const.prodMk continuous_id⟩
include U
lemma capBoundaryMap_west (i : ArcIndex n) (x : Manifold.TorusModel.Torus) (t : ClosedBand) :
    capBoundaryMap F j (x, pieceArc i t) = F.i (westArc (P := P) (f i) x t) := by
  erw [capBoundaryMap_apply, U.on_piece]; exact BarAttachment.collar_west ..

lemma capBoundaryMap_bar (i : ArcIndex n) (x : Manifold.TorusModel.Torus) (t : ClosedBand) :
    capBoundaryMap F j (x, bandArc i t) = F.j (barArc (f i) x t) := by
  erw [capBoundaryMap_apply, U.on_band]; exact BarAttachment.collar_bars ..
omit U

variable [ConnectedPieces]

def sourceLabel (s : Match) := edgeLabel (barEnd (Bars.matching.p.index s))

def targetLabel (s : Match) := edgeLabel (barEnd (Bars.matching.q.index s))

lemma barGauge_left (x : Manifold.TorusModel.Torus) (s : Match) :
    barGauge (Bars.corner.blue.boundary (Bars.charts.chart s x, ClosedBand.left 0)) =
      sourceLabel s := by
  have e :
      Bars.corner.blue.boundary (Bars.charts.chart s x, ClosedBand.left 0) =
        Bars.corner.red.boundary (body.collar.boundary (AttachingRegions.charts.chart
            (Bars.matching.p.index s) ((Bars.matching.p.matrix s).act x))) := by
    rw [show AttachingRegions.charts.chart (Bars.matching.p.index s)
        ((Bars.matching.p.matrix s).act x) = _ from (Bars.realizes_gluing.src.map_chart s x).symm]
    rw [← left_collar Bars.gluing (Bars.charts.chart s x) (0 : Half)]
    exact (Bars.corner.toCornerCollars.corner_eq _).symm
  rw [e, barGauge_apply]; rfl

lemma barGauge_right (x : Manifold.TorusModel.Torus) (s : Match) :
    barGauge (Bars.corner.blue.boundary (Bars.charts.chart s x, ClosedBand.right 0)) =
      targetLabel s := by
  have e :
      Bars.corner.blue.boundary (Bars.charts.chart s x, ClosedBand.right 0) =
        Bars.corner.red.boundary (body.collar.boundary (AttachingRegions.charts.chart
            (Bars.matching.q.index s) ((Bars.matching.q.matrix s).act x))) := by
    rw [show AttachingRegions.charts.chart (Bars.matching.q.index s)
        ((Bars.matching.q.matrix s).act x) = _ from (Bars.realizes_gluing.dest.map_chart s x).symm]
    rw [← right_collar Bars.gluing (Bars.charts.chart s x) (0 : Half)]
    exact (Bars.corner.toCornerCollars.corner_eq _).symm
  rw [e, barGauge_apply]; rfl

include U
def meridianTransport (j : Fin 4) (x : Manifold.TorusModel.Torus) :=
  (graphTransport F).pull ((capBoundaryMap F j).comp (rightSlice x))

lemma west_holonomy (i : ArcIndex n) (x : Manifold.TorusModel.Torus) :
    (meridianTransport F j x).read (westSegment i) = 1 := by
  change (graphTransport F).read _ = 1
  have e :
      ((capBoundaryMap F j).comp (rightSlice x)).comp (westSegment i) = F.pushout.i'.comp
        ((westArc (P := P) (f i) x).comp traverse) :=
    ContinuousMap.ext fun t => capBoundaryMap_west F U i x (traverse t)
  rw [e]; change ((graphTransport F).pull F.pushout.i').read _ = 1; rw [transport_west]; rfl

def crossingWord (s : CycleIndex) :=
  if bandForward s then (sourceLabel (bandAssignment.index s))⁻¹*targetLabel
    (bandAssignment.index s) else
   (targetLabel (bandAssignment.index s))⁻¹*sourceLabel (bandAssignment.index s)

lemma bar_holonomy (i : ArcIndex n) (x : Manifold.TorusModel.Torus) :
    (meridianTransport F j x).read (barSegment i) = crossingWord (f i) := by
  change (graphTransport F).read _ = _
  rw [show ((capBoundaryMap F j).comp (rightSlice x)).comp (barSegment i) =
      F.pushout.j'.comp ((barArc (f i) x).comp traverse) from
    ContinuousMap.ext fun t => capBoundaryMap_bar F U i x (traverse t)]
  change ((graphTransport F).pull F.pushout.j').read ((barArc (f i) x).comp traverse) = _
  rw [transport_bars]; simp only [coboundary, ContinuousMap.comp_apply, traverse_zero, traverse_one]; change (barGauge (Bars.corner.blue.boundary _))⁻¹*barGauge (Bars.corner.blue.boundary _) = _
  unfold bandCoord crossingWord; cases H : bandForward (f i) <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [show ClosedBand.neg (ClosedBand.left 0) = ClosedBand.right 0 from rfl,
        show ClosedBand.neg (ClosedBand.right 0) = ClosedBand.left 0 from ClosedBand.neg.left_inv _,
        barGauge_left, barGauge_right]
  rw [barGauge_right, barGauge_left]

lemma crossing_holonomy (i : ArcIndex n) (x : Manifold.TorusModel.Torus) :
    stepHolonomy (meridianTransport F j x) i = crossingWord (f i) := by
  rw [stepHolonomy, west_holonomy F U, bar_holonomy F U, one_mul]
omit U

private abbrev generator (k : Fin 4) := FreeGroup.of k

lemma polygon0_word (x : Manifold.TorusModel.Torus) :
    (meridianTransport F 0 x).read positiveLoop = ExteriorBasis.graphWord 0 := by
  rw [ExteriorFundamentalGroup.read_four]; repeat rw [crossing_holonomy F (framing_first F)]
  change ((1 : GraphGroup)⁻¹ * 1) * ((1 : GraphGroup)⁻¹ * generator 3) *
    ((generator 2 : GraphGroup)⁻¹ * generator 2) * ((1 : GraphGroup)⁻¹ * generator 0) = _
  simp [generator, ExteriorBasis.graphWord, ExteriorBasis.meridianCrossings, ExteriorBasis.symbol]

lemma polygon1_word (x : Manifold.TorusModel.Torus) :
    (meridianTransport F 1 x).read positiveLoop = ExteriorBasis.graphWord 1 := by
  rw [ExteriorFundamentalGroup.read_two]; repeat rw [crossing_holonomy F (framing_second F)]
  change ((generator 0 : GraphGroup)⁻¹ * generator 0) * ((generator 1 : GraphGroup)⁻¹ * 1) = _
  simp [generator, ExteriorBasis.graphWord, ExteriorBasis.meridianCrossings, ExteriorBasis.symbol]

lemma polygon2_word (x : Manifold.TorusModel.Torus) :
    (meridianTransport F 2 x).read positiveLoop = ExteriorBasis.graphWord 2 := by
  rw [ExteriorFundamentalGroup.read_three]; repeat rw [crossing_holonomy F (framing_third F)]
  change ((1 : GraphGroup)⁻¹ * 1) * ((generator 3 : GraphGroup)⁻¹ * 1) * ((1 : GraphGroup)⁻¹ * 1) =
    _
  simp [generator, ExteriorBasis.graphWord, ExteriorBasis.meridianCrossings, ExteriorBasis.symbol]

lemma polygon3_word (x : Manifold.TorusModel.Torus) :
    (meridianTransport F 3 x).read positiveLoop = ExteriorBasis.graphWord 3 := by
  rw [ExteriorFundamentalGroup.read_two]; repeat rw [crossing_holonomy F (framing_fourth F)]
  change ((generator 1 : GraphGroup)⁻¹ * generator 1) * ((generator 2 : GraphGroup)⁻¹ * 1) = _
  simp [generator, ExteriorBasis.graphWord, ExteriorBasis.meridianCrossings, ExteriorBasis.symbol]

theorem polygon_word (k : Fin 4) (x : Manifold.TorusModel.Torus) :
    (meridianTransport F k x).read positiveLoop = ExteriorBasis.graphWord k := by
  fin_cases k; exact polygon0_word ..; exact polygon1_word ..; exact polygon2_word ..; exact polygon3_word ..

end

end OAI.Geometry.ExoticSphere.ExteriorFundamentalGroup

namespace OAI.Geometry.ExoticSphere.ExteriorFundamentalGroup

open Set Function Metric Filter unitInterval _root_.Topology TopologicalSpace _root_.Manifold
  Manifold.Gluing Manifold.Surface Manifold.TorusGluing
open _root_.OAI.Geometry.ExoticSphere.Lattice Lattice.CableFilling Lattice.AttachingRegions Bars Bars.Pairing Bars.Attachment
  BoundaryFraming Manifold.Gluing.PairedCylinder BoundaryFraming.AlternatingStrips
  BoundaryFraming.ArcCoordinates BoundaryFraming.BoundaryCycles CapGluing
open Sum (inl inr)
open OAI.AlgebraicTopology.GroupoidVanKampen OAI.AlgebraicTopology.GroupoidVanKampen.CollarGluing
  OAI.AlgebraicTopology.GroupoidVanKampen.Transport OAI.AlgebraicTopology.GroupoidVanKampen.ProductPaths
  Path.Homotopic.Quotient
open scoped PathOrder ContDiff
noncomputable section
set_option synthInstance.maxSize 8192

instance : ContractibleSpace ↑closedUnitDisk :=
  (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, Metric.mem_closedBall_self (by norm_num)⟩

lemma cap_boundary_product :
    capBody.collar.boundaryMap = ProductPaths.product (.id Manifold.TorusModel.Torus)
      CollarWidth.thickness.collaredDisk.collar.boundaryMap := rfl

lemma cap_loops_surjective : ∀ x, SurjectiveOnLoops caps.collar.boundaryMap x := by
  have q : ∀ x, SurjectiveOnLoops capBody.collar.boundaryMap x := by
    rintro ⟨x, y⟩; rw [cap_boundary_product]; exact surjectiveOnLoops_prod _ _ (SurjectiveOnLoops.id x) (SurjectiveOnLoops.of_simplyConnected _ _)
  let t := capBody.sum capBody; let u := capBody.sum t
  have T : t.collar.boundaryMap = sumMap capBody.collar.boundaryMap capBody.collar.boundaryMap :=
    sumMap_eq (fun _ => rfl) (fun _ => rfl)
  have U : u.collar.boundaryMap = sumMap capBody.collar.boundaryMap t.collar.boundaryMap :=
    sumMap_eq (fun _ => rfl) (fun _ => rfl)
  have V : caps.collar.boundaryMap = sumMap capBody.collar.boundaryMap u.collar.boundaryMap :=
    sumMap_eq (fun _ => rfl) (fun _ => rfl)
  rw [V, U, T]; exact surjectiveOnLoops_sumMap _ _ q (surjectiveOnLoops_sumMap _ _ q (surjectiveOnLoops_sumMap _ _ q q))

def singleCapRows : AttachmentComponents capBody.collar.boundaryMap Unit Unit := by
  let _ : PathConnectedSpace threeTorus.X := inferInstanceAs (PathConnectedSpace ThreeTorus)
  exact .single _ ((1, 1) : ThreeTorus)

def capRows : AttachmentComponents caps.collar.boundaryMap BarIndex Unit := by
  let t := capBody.sum capBody; let u := capBody.sum t
  let U :=
    AttachmentComponents.sumComponents (w := t.collar.boundaryMap) singleCapRows singleCapRows
      (fun _ => rfl) (fun _ => rfl)
  let V :=
    AttachmentComponents.sumComponents (w := u.collar.boundaryMap) singleCapRows U (fun _ => rfl)
      (fun _ => rfl)
  exact AttachmentComponents.sumComponents singleCapRows V (fun _ => rfl) (fun _ => rfl)

lemma cap_rim_apply (j : Fin 4) (x : ThreeTorus) :
    caps.collar.boundary (componentInclusion j x) = componentInclusion j
      (capBody.collar.boundary x) := by
  fin_cases j <;> rfl

variable {Y M Y' W K H : Type} [TopologicalSpace Y] {Z : SmoothStructure Y 3}
  {S : Manifold.Gluing.CollarGluing vertical.collar horizontal.collar Y} {D : S.Smooth Z}
 [TopologicalSpace M] [TopologicalSpace Y'] {P : Surgery.HandleAttachment D M Y'}
 [TopologicalSpace W] [TopologicalSpace K] [TopologicalSpace H] (F : BarAttachment P W K)

lemma exists_framingOnCycle (j : Fin 4) : ∃ n f, FramingOnCycle F j n f := by
  fin_cases j <;> first
    | exact ⟨_,_, framing_first F⟩ | exact ⟨_,_, framing_second F⟩ | exact ⟨_,_, framing_third F⟩ | exact ⟨_,_, framing_fourth F⟩

lemma basePoint_mem_west (j : Fin 4) (x : Manifold.TorusModel.Torus) :
    capBoundaryMap F j (x, 1) ∈ range F.i := by
  obtain ⟨n, f, h⟩ := exists_framingOnCycle F j
  rw [← west_start (n := n), capBoundaryMap_west F h]; exact mem_range_self _

variable [good : ConnectedPieces] [PathConnectedSpace M] (b : M)

def toMeridian (k : Fin 4) (x : Manifold.TorusModel.Torus) :
    PathClass (F.i b) (capBoundaryMap F k (x, 1)) :=
  ((chosenPathClass b ((basePoint_mem_west F k x).choose)).map F.pushout.i').cast rfl
    ((basePoint_mem_west F k x).choose_spec).symm

lemma toMeridian_trivial (k : Fin 4) (x : Manifold.TorusModel.Torus) :
    (graphTransport F).eval (toMeridian F b k x) = 1 := by
  rw [toMeridian, eval_cast, ←pull_eval, transport_west]; exact trivialTransport_eval ..
-- Define meridian based in W.
def circleClass (x : Manifold.TorusModel.Torus) : PathClass (x, (1 : Circle)) (x, 1) :=
  (Path.Homotopic.Quotient.mk Manifold.TorusModel.Tube.positiveCircleLoop).map (rightSlice x)

def meridian (k : Fin 4) (x : Manifold.TorusModel.Torus) : LoopGroup W (F.i b) :=
  closePath (toMeridian F b k x) (toMeridian F b k x) ((circleClass x).map (capBoundaryMap F k))

lemma meridian_word (k : Fin 4) (x : Manifold.TorusModel.Torus) :
    (graphTransport F).rep (F.i b) (meridian F b k x) = ExteriorBasis.graphWord k := by
  unfold meridian; rw [rep_apply]; change (graphTransport F).eval (toMeridian F b k x ◇> (circleClass x).map (capBoundaryMap F k) ◇> (toMeridian F b k x).symm) = _; erw [eval_trans, eval_trans, eval_symm, toMeridian_trivial, inv_one, one_mul, mul_one, ←pull_eval, circleClass, ←pull_eval]; exact polygon_word F k x

variable {F b}

def meridianBasis (D : TrivialVertexGroups F b) : FreeGroupBasis (Fin 4) (LoopGroup W (F.i b)) :=
  ⟨(freeGroupEquiv D).trans ExteriorBasis.changeBasis.symm⟩

lemma meridianBasis_apply (D : TrivialVertexGroups F b) (k : Fin 4)
    (x : Manifold.TorusModel.Torus) :
    meridianBasis D k = meridian F b k x := by
  apply (freeGroupEquiv D).injective
  change freeGroupEquiv D ((freeGroupEquiv D).symm (_)) = _; rw [MulEquiv.apply_symm_apply, freeGroupEquiv_apply, meridian_word]; exact ExteriorBasis.changeBasis_apply _

variable (X : Presentation F H)
include X
omit good in
lemma meridian_killed (b : M) (j : Fin 4) (x : Manifold.TorusModel.Torus) :
    loopsMap X.pushout.i' (F.i b) (meridian F b j x) = 1 := by
  let A := circleClass x; let g := A.map (includeFactor _ j)
  have h : (A.map capBody.collar.boundaryMap) = .refl _ := by

    apply fst_injective_iff.mpr; unfold fstClass; change ((A.map _).map ContinuousMap.fst) = Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.refl _) ContinuousMap.fst
    rw [pathClass_map_refl]
    rfl
  have z : g.map caps.collar.boundaryMap = .refl _ := by
    unfold g
    erw [pathClass_two_paths_eq (f := includeFactor _ j) (s := includeFactor _ j)
        (g := capBody.collar.boundaryMap) (r := caps.collar.boundaryMap) (cap_rim_apply j), h,
        pathClass_map_refl]
    exact (show ∀ (x y : CapSpace) (h : y = x), (Path.Homotopic.Quotient.refl x).cast h h = Path.Homotopic.Quotient.refl y from fun _ _ E => by cases E; rfl) _ _ _
  unfold meridian capBoundaryMap; erw [Path.Homotopic.Quotient.map_comp]
  exact seam_loop_trivial X.pushout _ _ z

include good
lemma simplyConnected_capped (D : TrivialVertexGroups F b) : SimplyConnectedSpace H := by
  let := pathConnected F; refine Star.simplyConnected_tree X.pushout capRows (F.i b) ?_ fun k => cap_loops_surjective _
  apply (meridianBasis D).ext_hom
  intro w; rw [meridianBasis_apply D w 1]; exact meridian_killed X b w _

end

end OAI.Geometry.ExoticSphere.ExteriorFundamentalGroup
