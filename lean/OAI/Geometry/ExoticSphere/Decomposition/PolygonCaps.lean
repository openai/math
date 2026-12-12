import OAI.Geometry.ExoticSphere.Decomposition.HandleLoops
import OAI.Geometry.ExoticSphere.Decomposition.RoundedCap

/-!
Each polygon cap is a product of a torus with a disk. Its oriented boundary alternates between slots
and matches in the specified cyclic order.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Decomposition.Caps
open Decomposition Manifold.Gluing Manifold.Cutting
open Manifold.Surface Manifold.TorusGluing
open Set Function Filter _root_.Topology
open scoped _root_.Manifold ContDiff
open Sum (inl inr)

open Incidence
open CapGluing
open _root_.OAI.Geometry.ExoticSphere.Lattice
open Manifold.TangentOrientation
open BoundaryFraming
open BoundaryFraming.BoundaryCycles BoundaryFraming.AlternatingStrips
open Seams

open _root_.OAI.Geometry.ExoticSphere.Decomposition.Bars Bars.Attachment
open Bars.Exterior (attachment)

def capInclusion : Incidence.Cap → Manifold.Collars.BodyMap capBody caps :=
  ![Manifold.Collars.BodyMap.inl _ _, (Manifold.Collars.BodyMap.inl _ _).trans
      (Manifold.Collars.BodyMap.inr _ _),
    ((Manifold.Collars.BodyMap.inl _ _).trans (Manifold.Collars.BodyMap.inr _ _)).trans
      (Manifold.Collars.BodyMap.inr _ _),
    ((Manifold.Collars.BodyMap.inr _ _).trans (Manifold.Collars.BodyMap.inr _ _)).trans (Manifold.Collars.BodyMap.inr _ _)]

def capEmbedding (j : Incidence.Cap) :
    Manifold.Collars.BodyMap capBody heightSplitting.capPiece.body :=
  (capInclusion j).trans (.suit (caps.transfer_preservesCollar (boundaryFraming attachment)
        (.refl _)))

lemma capEmbedding_point (j) : (capEmbedding j).point = componentInclusion j := by
  fin_cases j <;> rfl

lemma capEmbedding_edge (j) :
    (capEmbedding j).edge = boundaryFraming attachment ∘ componentInclusion j := by
  fin_cases j <;> rfl

lemma capIndex_bijective (X : Type) :
    Bijective (fun p : Σ _ : Incidence.Cap, X => componentInclusion p.1 p.2) := by
  let g : Quad X → (Σ _ : Incidence.Cap, X) :=
    Sum.elim (@Sigma.mk Incidence.Cap (fun _ => X) 0) (Sum.elim (@Sigma.mk Incidence.Cap (fun _ => X) 1)
      (Sum.elim (@Sigma.mk Incidence.Cap (fun _ => X) 2) (@Sigma.mk Incidence.Cap (fun _ => X) 3)))
  constructor
  · apply LeftInverse.injective (g := g)
    rintro ⟨j, x⟩; fin_cases j <;> rfl
  · apply RightInverse.surjective (g := g)
    rintro (_|_|_|_) <;> rfl

def scatter : Manifold.Collars.BodyDecomposition Incidence.Cap heightSplitting.capPiece.body where
  part _ := Manifold.Collars.bodyWithBoundary capBody
  item := capEmbedding
  union := by
    conv => arg 1; ext p; rw [capEmbedding_point]
    exact capIndex_bijective _

abbrev cap := scatter.compactPiece heightSplitting.capPiece

abbrev split : Manifold.Collars.Split Incidence.Cap heightSplitting.capPiece := scatter.split

def lastIndex : Incidence.Cap → ℕ := ![3, 1, 2, 1]

abbrev EdgePairIndex (j) := Fin (lastIndex j+1)

def includeEdgePair : (j : Incidence.Cap) → EdgePairIndex j → CycleIndex
  | 0 => inl
  | 1 => inr ∘ inl
  | 2 => inr ∘ inr ∘ inl
  | 3 => inr ∘ inr ∘ inr

lemma cyclicOrder (j) : FramingOnCycle attachment j (lastIndex j) (includeEdgePair j) := by
  fin_cases j
  · exact framing_first attachment
  · exact framing_second attachment
  · exact framing_third attachment
  · exact framing_fourth attachment

lemma size (j) : CapCoordinates.size j = (lastIndex j : ℝ)+1 := by
  fin_cases j <;> norm_num [CapCoordinates.size, lastIndex]

lemma size_pos (j) : 0 < CapCoordinates.size j := by rw [size]; positivity

lemma bounds : ∀ s : Slot,
    (firstSlot (slotCap s)).val ≤ s.val ∧
    s.val - (firstSlot (slotCap s)).val < lastIndex (slotCap s)+1 := by decide

def edgePairIndex (s : Slot) : EdgePairIndex (slotCap s) :=
  ⟨s.val - (firstSlot (slotCap s)).val, (bounds s).2⟩

abbrev slotEdgePair (s) := includeEdgePair _ (edgePairIndex s)

lemma slotEdge_data : ∀ s,
    pieceAssignment.index (slotEdgePair s) = slotIndex s ∧
    pieceAssignment.matrix (slotEdgePair s) = slotBasisChange s * CapCoordinates.slotTurn s ∧
    pieceForward (slotEdgePair s) = xor (slotReversed s) (CapCoordinates.slotForward s) := by decide

lemma matchEdge_data : ∀ m,
    bandAssignment.index (slotEdgePair m) = Bars.matchIndex m ∧
    bandAssignment.matrix (slotEdgePair m) = CapCoordinates.matchTurn m ∧
    bandForward (slotEdgePair m) = CapCoordinates.matchForward m := by decide

def boundaryAngle (s : Slot) (b t : ℝ) :=
  (2 * (edgePairIndex s).val + b + (t+1)/2 : ℝ) / (2 * CapCoordinates.size (slotCap s))

def orientInterval (b : Bool) (t : ClosedBand) := if b then t else ClosedBand.neg t

lemma orientInterval_involutive (b t) : orientInterval b (orientInterval b t) = t := by
  cases b
  · exact Subtype.ext (neg_neg t.val)
  · rfl

lemma tilt_orientInterval (a b t) :
    Manifold.Collars.Cylinder.reverseInterval a (orientInterval b t) = orientInterval
      (xor a b) t := by
  cases a <;> cases b <;> first | rfl | exact Subtype.ext (neg_neg t.val)

lemma boundaryParam_eq (s b f t) :
    CapCoordinates.read s b f t = RoundedPrism.turn (boundaryAngle s b
        (orientInterval f t).val) := by
  unfold CapCoordinates.read RoundedPrism.turn boundaryAngle
  apply congrArg Circle.exp
  rw [show (edgePairIndex s).val = s.val - (firstSlot (slotCap s)).val from rfl,
    Nat.cast_sub (bounds s).1, show (orientInterval f t).val = if f then t.val else -t.val by cases f <;> rfl]
  ring

lemma angle_eq (s b) (t : ClosedBand) :
    ArcCoordinates.circleParam (lastIndex (slotCap s)) (ArcCoordinates.offset (edgePairIndex s) +
        b + ArcCoordinates.normalizedParam t) =
    RoundedPrism.turn (boundaryAngle s b t.val) := by
  unfold ArcCoordinates.circleParam ArcCoordinates.angularStep ArcCoordinates.arcCount
    ArcCoordinates.offset ArcCoordinates.index ArcCoordinates.normalizedParam RoundedPrism.turn
    boundaryAngle
  rw [size]
  apply congrArg Circle.exp
  ring

abbrev slotFace (s) := heightSplitting.slotToCap ∘ (slot s).point

abbrev matchFace (m) := heightSplitting.matchToCap ∘ (Bars.matchPipe m).point

lemma slotFace_eq (s z t) :
    slotFace s ((CapCoordinates.slotTurn s).act z, orientInterval (CapCoordinates.slotForward s)
        t) =
    (capEmbedding (slotCap s)).edge (z, RoundedPrism.turn (boundaryAngle s 0 t.val)) := by
  erw [capEmbedding_edge, comp_apply, ← angle_eq, add_zero,
    show _ = attachment.p (pieceCoord (slotEdgePair s) z t) from (cyclicOrder _).on_piece (edgePairIndex s) z t]
  rw [slotFace, comp_apply, slot_point, ← TorusMatrix.mul_act, tilt_orientInterval,
    pieceCoord, (slotEdge_data s).1, (slotEdge_data s).2.1, (slotEdge_data s).2.2]
  rfl

lemma matchFace_eq (m z t) :
    matchFace m ((CapCoordinates.matchTurn m).act z, orientInterval (CapCoordinates.matchForward m)
        t) =
    (capEmbedding (matchCap m)).edge (z, RoundedPrism.turn (boundaryAngle m 1 t.val)) := by
  erw [capEmbedding_edge, comp_apply, ← angle_eq,
    show _ = attachment.q (bandCoord (slotEdgePair m) z t) from (cyclicOrder _).on_band (edgePairIndex m) z t]
  rw [matchFace, comp_apply, Bars.pipe_point, bandCoord, (matchEdge_data m).1,
      (matchEdge_data m).2.1, (matchEdge_data m).2.2]
  rfl

def positive (j : Incidence.Cap) : Bool := CapCoordinates.slotForward (firstSlot j)

def fiberOrientation (j : Incidence.Cap) : Orientation.Field smoothTorus :=
  cond (positive j) Manifold.Orientation.torusOrientation Manifold.Orientation.torusOrientation.neg

lemma signs :
    positive = ![false, true, false, false] ∧
    ∀ j, CapCoordinates.slotTurn (firstSlot j) = 1 :=
  ⟨funext (by decide), by decide⟩

lemma positive_slotFace (s) :
    Manifold.Orientation.PreservesOrientation (Manifold.Orientation.withBand
        Manifold.Orientation.torusOrientation) heightSplitting.capPiece.outward
      (slotFace s ∘ RoundedPrism.page.inner.f) := by
  have h :
      Manifold.Orientation.PreservesOrientation heightSplitting.slotBody.orientation
        heightSplitting.capPiece.outward (heightSplitting.slotToCap ∘
          heightSplitting.slotBody.manifold.inner.f) :=
    heightSplitting.polygon.rightExteriorOrientation
  rw [show slotFace s ∘ RoundedPrism.page.inner.f =
      (heightSplitting.slotToCap ∘ heightSplitting.slotBody.manifold.inner.f) ∘ (slot s).inside
    from funext fun x => congrArg heightSplitting.slotToCap ((slot s).formula x).symm]
  exact (positive_slot s).comp h

lemma positive_turns :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
      Manifold.Orientation.circleOrientation RoundedPrism.turn :=
  (Manifold.Orientation.positive_real (f := fun x => 2*Real.pi*x)
    (by fun_prop) (fun _ => by simp; positivity)).comp Manifold.Orientation.positive_circ

lemma positive_boundaryAngle (s b) :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
      Manifold.Orientation.realOrientation (boundaryAngle s b) := by
  apply Manifold.Orientation.positive_real (by unfold boundaryAngle; fun_prop)
  intro t
  have := size_pos (slotCap s)
  unfold boundaryAngle
  simp
  positivity

def startFace (j : Incidence.Cap) (p : smoothTorus.X × Band) : ThreeTorus :=
  (p.1, RoundedPrism.turn (boundaryAngle (firstSlot j) 0 p.2.val))

lemma positive_startFace (j) :
    Manifold.Orientation.PreservesOrientation (Manifold.Orientation.rightFirst
        (fiberOrientation j) Manifold.Orientation.bandOrientation)
      (Manifold.Orientation.rightFirst (fiberOrientation j) Manifold.Orientation.circleOrientation)
        (startFace j) :=
  (Manifold.Orientation.PreservesOrientation.identity _).prod
    ((Manifold.Orientation.positive_band_val.comp (positive_boundaryAngle _ _)).comp positive_turns)

def orientBand (b : Bool) (t : Band) : Band :=
  if b then t else Band.reflect t

lemma negative_orientBand :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.bandOrientation.neg
      Manifold.Orientation.bandOrientation (orientBand false) :=
  Manifold.Orientation.positive_band_val.of_comp_left Subtype.val_injective
    (Manifold.Orientation.positive_band_val.comp
      (Manifold.Orientation.negative_real (f := fun x => -x) (by fun_prop) (fun _ => by simp))).negL

lemma positive_orientBand (j) :
    Manifold.Orientation.PreservesOrientation (Manifold.Orientation.rightFirst
        (fiberOrientation j) Manifold.Orientation.bandOrientation)
      (Manifold.Orientation.withBand Manifold.Orientation.torusOrientation)
        (Prod.map id (orientBand (positive j))) := by
  rw [Manifold.Orientation.withBand_eq]
  unfold fiberOrientation
  cases positive j
  · change Manifold.Orientation.PreservesOrientation (Manifold.Orientation.rightFirst
        Manifold.Orientation.torusOrientation.neg Manifold.Orientation.bandOrientation) _ _
    rw [Manifold.Orientation.rightFirst_neg_left, ← Manifold.Orientation.rightFirst_neg_right]
    exact (Manifold.Orientation.PreservesOrientation.identity _).prod negative_orientBand
  · exact Manifold.Orientation.PreservesOrientation.identity _

lemma start_eq (j) : (capEmbedding j).edge ∘ startFace j =
    (slotFace (firstSlot j) ∘ RoundedPrism.page.inner.f) ∘ Prod.map id
      (orientBand (positive j)) := by
  funext ⟨z, t⟩
  have e := slotFace_eq (firstSlot j) z (ClosedBand.into t)
  rw [slotCap_firstSlot, signs.2, TorusMatrix.one_act] at e
  rw [show orientInterval (CapCoordinates.slotForward (firstSlot j)) (ClosedBand.into t) =
      ClosedBand.into (orientBand (positive j) t) from by
    unfold positive
    cases CapCoordinates.slotForward (firstSlot j) <;> rfl] at e
  exact e.symm

abbrev capOrientation (j) :=
  Manifold.Orientation.rightFirst (fiberOrientation j) (Manifold.Orientation.Surface.discOrientation
      CollarWidth.thickness)

lemma capOrientation_out (j) : Orientation.boundary RoundedPrism.round (capOrientation j) =
    Manifold.Orientation.rightFirst (fiberOrientation j) Manifold.Orientation.circleOrientation := by
  rw [← Manifold.Orientation.Surface.disc_boundaryOrientation CollarWidth.thickness]
  have : SecondCountableTopology smoothTorus.X := inferInstanceAs
    (SecondCountableTopology (Circle × Circle))
  exact Manifold.Orientation.Products.boundaryOrientation_rightFirst (fiberOrientation j)
    (Manifold.Orientation.Surface.discBody CollarWidth.thickness) _

lemma preconn : PreconnectedSpace RoundedPrism.round.manifold.inner.domain.X := by
  let f := RoundedPrism.roundShell.model.symm
  exact ⟨by
    rw [← f.surjective.range_eq]
    have : PreconnectedSpace (smoothTorus.prod Manifold.Collars.InteriorModel.complexPlane).X :=
      inferInstanceAs (PreconnectedSpace ((Circle × Circle) × ℂ))
    exact isPreconnected_range f.continuous⟩

lemma positive_cap_inside (j) :
    Manifold.Orientation.PreservesOrientation (capOrientation j)
      heightSplitting.capPiece.cell.orientation (capEmbedding j).inside := by
  have h :
      Manifold.Orientation.PreservesOrientation (Manifold.Orientation.rightFirst
          (fiberOrientation j) Manifold.Orientation.bandOrientation)
        (Orientation.boundary RoundedPrism.round (capOrientation j)) (startFace j) :=
    (capOrientation_out j).symm ▸ positive_startFace j
  apply (Manifold.Orientation.Boundary.bodyMap_positive_iff_on_boundary _
      heightSplitting.capPiece.cell.toRegionOver _ (capEmbedding j) preconn
      ⟨(RoundedPrism.fiberOrigin, (0 : Band))⟩ h).mpr
  rw [start_eq]
  exact (positive_orientBand j).comp (positive_slotFace _)

lemma fiberOrientation_cap (j) : (cap j).cell.orientation = capOrientation j :=
  (positive_cap_inside j).eq_pullOrientation.symm

lemma fiberOrientation_cap_out (j) :
    (cap j).outward = Manifold.Orientation.rightFirst (fiberOrientation j) Manifold.Orientation.circleOrientation := by
  unfold Manifold.Collars.CompactPiece.outward Manifold.Collars.CompactBody.outward
  rw [fiberOrientation_cap]
  exact capOrientation_out j

local instance : SecondCountableTopology smoothTorus.X :=
  inferInstanceAs (SecondCountableTopology (Circle × Circle))

def page (j : Incidence.Cap) : Manifold.Collars.CompactPiece 2 where
  bd := RoundedPrism.ends
  cell := {
    toRegionOver := Manifold.Orientation.Products.cylinderBody smoothTorus
    compact := by infer_instance
    orientation := Manifold.Orientation.rightFirst (fiberOrientation j) Manifold.Orientation.bandOrientation }
  compact_edge := by infer_instance

def prism (j : Incidence.Cap) : Manifold.Collars.Prism (cap j) where
  page := page j
  slit := RoundedPrism.slit
  smoothCut := RoundedPrism.smoothCut
  equiv := RoundedPrism.comparison
  boundary_eq := RoundedPrism.comparison_bd
  topOrientation := by
    rw [fiberOrientation_cap_out]
    exact (Manifold.Orientation.PreservesOrientation.identity (fiberOrientation j)).prod
      ((Manifold.Orientation.positive_band_val.comp RoundedPrism.topAngle.positive).comp positive_turns)

abbrev top (j : Incidence.Cap) (z : Angles) (s : ClosedBand) : heightSplitting.capPiece.bd.X :=
  (capEmbedding j).edge ((prism j).top (z, s))

lemma top_eq (j z s) :
    top j z s = (capEmbedding j).edge (z, RoundedPrism.turn (RoundedPrism.topAngle s.val)) := rfl

abbrev central : Set ℝ := Icc (3/32) (33/32)

def centralBand {r : ℝ} (h : r ∈ central) : Band :=
  ⟨r - 9/16, by constructor <;> linarith [h.1, h.2]⟩

lemma central_small {r} (h : r ∈ central) :
    |(centralBand h).val| ≤ 15/32 := by
  rw [centralBand, abs_le]; constructor <;> dsimp <;> linarith [h.1, h.2]

lemma top_central (j z) {r : ℝ} (h : r ∈ central) :
    top j z (ClosedBand.into (centralBand h)) = (capEmbedding j).edge (z, RoundedPrism.turn r) := by
  have e : RoundedPrism.topAngle (centralBand h).val = r :=
    (RoundedPrism.arcs.middle _ (central_small h)).trans (sub_add_cancel ..)
  erw [top_eq, e]

lemma slotFace_top (s z) (t : ClosedBand) (h : boundaryAngle s 0 t.val ∈ central) :
    slotFace s ((CapCoordinates.slotTurn s).act z, orientInterval (CapCoordinates.slotForward s)
        t) =
    top (slotCap s) z (ClosedBand.into (centralBand h)) := by
  rw [slotFace_eq, top_central]

lemma size_max (j) : CapCoordinates.size j ≤ 4 := by
  fin_cases j <;> norm_num [CapCoordinates.size]

lemma edgePairIndex_max (s) :
    ((edgePairIndex s).val : ℝ) + 1 ≤ CapCoordinates.size (slotCap s) := by
  rw [size]
  exact_mod_cast (edgePairIndex s).isLt

lemma boundaryAngle_day (s) (t : ClosedBand)
    (h : s ≠ firstSlot (slotCap s) ∨ 1/2 ≤ t.val) :
    boundaryAngle s 0 t.val ∈ central := by
  have p := size_pos (slotCap s)
  constructor
  · apply (le_div_iff₀ (by positivity)).mpr
    rcases h with h|h
    · have v : 1 ≤ ((edgePairIndex s).val : ℝ) := by
        have k : (firstSlot (slotCap s)).val < s.val :=
          lt_of_le_of_ne (bounds s).1 (fun e => h <| Fin.ext e.symm)
        exact_mod_cast (show 0 < (edgePairIndex s).val from Nat.sub_pos_of_lt k)
      linarith [t.prop.1, size_max (slotCap s)]
    · linarith [size_max (slotCap s)]
  · exact (div_le_iff₀ (by positivity)).mpr (by linarith [t.prop.2, edgePairIndex_max s])

lemma angle_match (m) (t : ClosedBand) : boundaryAngle m 1 t.val ∈ central := by
  have p := size_pos (matchCap m)
  constructor
  · apply (le_div_iff₀ (by change 0 < 2 * CapCoordinates.size (matchCap m); positivity)).mpr
    linarith [t.prop.1, size_max (slotCap m)]
  · apply (div_le_iff₀ (by change 0 < 2 * CapCoordinates.size (matchCap m); positivity)).mpr
    linarith [t.prop.2, edgePairIndex_max m]

lemma matchFace_top (m z t) :
    matchFace m ((CapCoordinates.matchTurn m).act z, orientInterval (CapCoordinates.matchForward m)
        t) =
    top (matchCap m) z (ClosedBand.into (centralBand (angle_match m t))) := by
  rw [matchFace_eq, top_central]

def sgn (p : Bool) : ℤ := cond p 1 (-1)

def decomposition : CapDecomposition Bars.decomposition where
  caps := split
  prisms := prism
  position _ := Diffeomorph.refl ..
  slotCoordinates s z t := by
    rw [boundaryParam_eq]
    have e := slotFace_eq s z (orientInterval (CapCoordinates.slotForward s) t)
    rw [orientInterval_involutive] at e
    exact e
  matchCoordinates m z t := by
    rw [boundaryParam_eq]
    have e := matchFace_eq m z (orientInterval (CapCoordinates.matchForward m) t)
    rw [orientInterval_involutive] at e
    exact e
  onTop m := by
    rintro _ ⟨⟨z, t⟩, rfl⟩
    have e := matchFace_top m ((CapCoordinates.matchTurn m)⁻¹.act z)
      (orientInterval (CapCoordinates.matchForward m) t)
    rw [orientInterval_involutive, TorusMatrix.act_inv] at e
    exact ⟨_, e.symm⟩

end Decomposition.Caps

end

end OAI.Geometry.ExoticSphere
