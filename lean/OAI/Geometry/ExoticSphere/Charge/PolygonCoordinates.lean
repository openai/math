import OAI.Geometry.ExoticSphere.Charge.SlotParameters
import OAI.Geometry.ExoticSphere.Decomposition.PolygonCaps
import OAI.Geometry.ExoticSphere.Decomposition.VertexComplement
import OAI.Geometry.ExoticSphere.Excision.StackingIntervals
import OAI.Geometry.ExoticSphere.SlotActions.GeometricActions
import OAI.Geometry.Skein.TorusSlopes.SlopeLinks

/-!
Simultaneous collar placements along the polygon give the cap action and preserve the distinguished
torus classes.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 25000

namespace Charge.Polygon
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Decomposition Skein.EnhancedSewing
  Skein.VacuumPlacement Incidence Collar ExteriorAction Diagonal
open Manifold.Gluing Manifold.Cutting Manifold.TorusGluing
open Function

abbrev torusFamily (I : Type) [Finite I] := ChamberFamily.ofFamily (fun _ : I => slotCylinder)

abbrev MatchPair := (torusFamily (Fin 9)).pair (torusFamily (Fin 2))

def mergeMatches : Placement MatchPair (torusFamily factors) where
  component
    | .inl i => ⟨.inl i, .refl _⟩
    | .inr i => ⟨.inr i, .refl _⟩
  inj := by
    rintro ⟨i, x⟩ ⟨j, y⟩ e
    have : i = j := by cases i <;> cases j <;> exact congrArg Sigma.fst e
    cases this
    cases i <;> have d := sigma_mk_injective e <;> obtain rfl : x = y := d <;> rfl

lemma mergeMatches_cover : mergeMatches.Surjective := by
  rintro ⟨(i|i),x⟩
  · exact ⟨⟨.inl i, x⟩, rfl⟩
  · exact ⟨⟨.inr i, x⟩, rfl⟩

lemma collar_orientation :
    slotCylinder.inside.orientation = (Manifold.Orientation.withBand
        Manifold.Orientation.torusOrientation).neg := by
  unfold slotCylinder
  rw [Manifold.Collars.cylinder_orientation, AnnularWords.models.torus_dir',
      Manifold.Orientation.withBand_eq, Manifold.Orientation.rightFirst_neg_left]

abbrev matchBoundary := matchChamber heightSplitting

def matchComponents : Manifold.Collars.BodyDecomposition Match heightSplitting.matchPiece.body where
  part _ := Manifold.Collars.bodyWithBoundary (Cylinder.manifold smoothTorus)
  item := Bars.matchPipe
  union := Bars.pipes.bodyDecomposition.union

def matchInclusion (k : Match) : Embedding slotCylinder.neg matchBoundary where
  f := (Bars.matchPipe k).inside
  preservesOrientation := by
    change Manifold.Orientation.PreservesOrientation slotCylinder.inside.orientation.neg _ _
    rw [collar_orientation, Manifold.TangentOrientation.AtlasOrientation.neg_neg]
    exact Bars.positive_pipe k
  inj := (matchComponents.inside_embedding k).injective

lemma matchInclusion_bij :
    Bijective (fun p : Σ _ : Match, slotCylinder.neg.inside.X => (matchInclusion p.1).f p.2) :=
  matchComponents.inside_union

def inverseShift : factors → TorusMatrix
  | .inl i =>
    let p : Fin 3 × Fin 3 := finProdFinEquiv.symm i
    (Bars.matchMatrix p.1 p.2)⁻¹
  | .inr j => (matchPath (cableMatch j)).turn⁻¹

abbrev torusTurn (t : TorusMatrix) : Embedding slotCylinder slotCylinder := Skein.TorusSlopes.turn t

def matchPlacement (i : factors) : Embedding slotCylinder matchBoundary :=
  ((torusTurn (inverseShift i)).comp Diagonal.reflection).comp (matchInclusion (matchIndex i))

lemma tied_bij : Bijective matchIndex := by
  unfold Bijective Injective Surjective
  decide

lemma matchPlacement_dis : Pairwise (fun i j => Disjoint (Set.range (matchPlacement i).f)
    (Set.range (matchPlacement j).f)) := by
  intro i j h
  apply Set.disjoint_left.mpr
  rintro _ ⟨x, rfl⟩ ⟨y, k⟩
  apply h
  exact tied_bij.injective (congrArg Sigma.fst (matchInclusion_bij.injective
    (a₁ := ⟨_, _⟩) (a₂ := ⟨_, _⟩) k.symm))

def matchCover : Placement (torusFamily factors) (.one matchBoundary) :=
  .many _ _ matchPlacement matchPlacement_dis

lemma matchCover_cover : matchCover.Surjective := by
  rintro ⟨⟨⟩, y⟩
  obtain ⟨⟨k, x⟩, rfl⟩ := matchInclusion_bij.surjective y
  obtain ⟨i, rfl⟩ := tied_bij.surjective k
  have r : Surjective Diagonal.reflection.f :=
    (TorusCollar.into_into AnnularWords.models).surjective
  obtain ⟨x, rfl⟩ := r x
  obtain ⟨x, rfl⟩ := Skein.TorusSlopes.turn_surjective (inverseShift i) x
  exact ⟨⟨i, x⟩, rfl⟩

def combinedCover := mergeMatches.seq matchCover

lemma combinedCover_cover : combinedCover.Surjective := mergeMatches_cover.seq matchCover_cover

abbrev slotBoundary := (slotChamber heightSplitting).neg

def slotPlacement (s : Slot) : Embedding slotCylinder slotBoundary where
  f := (Seams.slot s).inside
  preservesOrientation := by
    rw [collar_orientation]
    exact (Seams.positive_slot s).neg
  inj := (Seams.slots.inside_embedding s).injective

def slotDiagram : SlotEmbedding AnnularWords.models Seams.decomposition where
  site := slotPlacement
  chart s z w := (Seams.slot s).formula (z, w)

def slotCover : Placement (torusFamily Slot) (.one slotBoundary) where
  component s := ⟨(), slotPlacement s⟩
  inj := by
    rintro ⟨i, x⟩ ⟨j, y⟩ e
    have := sigma_mk_injective e
    exact Seams.slots.inside_union.injective this

abbrev reflectedHeight (t : TorusMatrix) (w : Band) :=
  reverseBand (Skein.TorusSlopes.signedHeight t w)

lemma matchPlacement_chart (i) (x : slotCylinder.inside.X) :
    matchBoundary.interiorInclusion ((matchPlacement i).f x) =
      (Bars.matchPipe (matchIndex i)).point
        ((inverseShift i).act x.1, ClosedBand.into (reflectedHeight (inverseShift i) x.2)) :=
  (Bars.matchPipe _).formula _

lemma slotPlacement_chart (s : Slot) (x : slotCylinder.inside.X) :
    slotBoundary.interiorInclusion ((slotPlacement s).f x) =
      (Seams.slot s).point (x.1, ClosedBand.into x.2) :=
  (Seams.slot s).formula x

end Charge.Polygon

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 25000

namespace Charge.Polygon
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Decomposition Skein.EnhancedSewing
  Skein.VacuumPlacement Incidence Collar ExteriorAction Diagonal
open Manifold.Gluing Manifold.Cutting Manifold.TorusGluing
open Function

def pull (c : Excision.ChamberOverlap.IntervalRescaling) : Embedding slotCylinder slotCylinder :=
  c.slabRescaling AnnularWords.models.torus

lemma pull_angle (c : Excision.ChamberOverlap.IntervalRescaling) (x) : ((pull c).f x).1 = x.1 := c.first _ _

lemma pull_val (c : Excision.ChamberOverlap.IntervalRescaling) (x) :
    ((pull c).f x).2.val = c.m * x.2.val + c.b :=
  c.value _ _

variable {I : Type} [Finite I]

def rescalePose (p : I → Embedding slotCylinder slotCylinder) :
    Placement (torusFamily I) (torusFamily I) where
  component i := ⟨i, p i⟩
  inj := by
    rintro ⟨i, x⟩ ⟨j, y⟩ e
    obtain rfl : i = j := congrArg Sigma.fst e
    have := sigma_mk_injective e
    cases (p i).inj this
    rfl

def rescale (p : I → Excision.ChamberOverlap.IntervalRescaling) := rescalePose (fun i => pull (p i))

lemma rescale_sway (p : I → Excision.ChamberOverlap.IntervalRescaling) :
    (Placement.id (torusFamily I)).Isotopic (rescale p) := by
  have H (i : I) : Manifold.Collars.InteriorCuts.Isotopic (.refl _) (pull (p i)) :=
    Excision.ChamberOverlap.isotopic_of_ambientIsotopy ((p i).isotopy AnnularWords.models.torus)
  choose f h k g using H
  refine ⟨fun t => rescalePose (f · t), ?_, ?_, fun i => ⟨i, f i, fun _ => rfl, g i⟩⟩
  · exact congrArg rescalePose (funext h)
  · exact congrArg rescalePose (funext k)

lemma pull_sway (c : Excision.ChamberOverlap.IntervalRescaling) :
    (Placement.id (.one slotCylinder)).Isotopic (.one _ _ (pull c)) :=
  rescale_sway (fun _ : Unit => c)

structure AffineTurn where
  turn : TorusMatrix
  rescale : Excision.ChamberOverlap.IntervalRescaling

def AffineTurn.embedding (f : AffineTurn) : Embedding slotCylinder slotCylinder :=
  (torusTurn f.turn).comp (pull f.rescale)

lemma AffineTurn.angle (f : AffineTurn) (x) : (f.embedding.f x).1 = f.turn.act x.1 :=
  rfl

lemma AffineTurn.value (f : AffineTurn) (x) :
    (f.embedding.f x).2.val = f.rescale.m * (f.turn.det * x.2.val) + f.rescale.b :=
  pull_val f.rescale ((torusTurn _).f x)

end Charge.Polygon

end

end OAI.Geometry.ExoticSphere

/-! Coordinates into the negative cap pages. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 25000

namespace Charge.Polygon
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Decomposition Skein.EnhancedSewing
  Skein.VacuumPlacement Incidence Collar ExteriorAction Diagonal
open Manifold.Gluing Manifold.Cutting Manifold.TorusGluing
open Function

def capCoordinates (j : Incidence.Cap) : TorusMatrix :=
  if Caps.positive j then 1 else ⟨1, 0, 0, -1, rfl⟩

lemma capCoordinates_pos (j : Incidence.Cap) :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.torusOrientation
      (Caps.fiberOrientation j) (capCoordinates j).act := by
  unfold Caps.fiberOrientation capCoordinates
  cases Caps.positive j
  · exact Manifold.Orientation.negative_turn (by decide)
  · exact Manifold.Orientation.positive_turn (by decide)

def capEmbedding (j : Incidence.Cap) : Embedding slotCylinder (Caps.page j).toCollaredPiece.neg where
  f := Prod.map (capCoordinates j).act id
  preservesOrientation := by
    rw [collar_orientation, Manifold.Orientation.withBand_eq]
    exact ((capCoordinates_pos j).prod (Manifold.Orientation.PreservesOrientation.identity
          Manifold.Orientation.bandOrientation)).neg
  inj := (capCoordinates j).diffeomorph.injective.prodMap injective_id

lemma capEmbedding_surjective (j : Incidence.Cap) : Surjective (capEmbedding j).f :=
  (capCoordinates j).diffeomorph.surjective.prodMap surjective_id

/-- Into actual top, convenient across the central band. -/
def capPoint (j : Incidence.Cap) (x : slotCylinder.inside.X) :=
  Caps.top j ((capCoordinates j).act x.1) (ClosedBand.into x.2)

def radialScale (s : Slot) (b m c : ℝ) (mPos : 0 < m)
    (h : ∀ t : ClosedBand, Caps.boundaryAngle s b (m * t.val + c) ∈ Caps.central) :
    Excision.ChamberOverlap.IntervalRescaling where
  m := m / (4 * CapCoordinates.size (slotCap s))
  b := Caps.boundaryAngle s b c - 9/16
  pos := by have := Caps.size_pos (slotCap s); positivity
  lo := by
    have l := (h ⟨-1, le_rfl, by norm_num⟩).1
    suffices -1 ≤ Caps.boundaryAngle s b (m * -1 + c) - 9/16 from
      this.trans_eq (by unfold Caps.boundaryAngle; ring)
    linarith
  hi := by
    have u := (h ⟨1, by norm_num, le_rfl⟩).2
    suffices Caps.boundaryAngle s b (m * 1 + c) - 9/16 ≤ 1 from
      le_of_eq_of_le (by unfold Caps.boundaryAngle; ring) this
    linarith

lemma radialScale_value (s b m c k h x) :
    (radialScale s b m c k h).m * x + (radialScale s b m c k h).b =
      Caps.boundaryAngle s b (m*x+c) - 9/16 := by
  dsimp [radialScale, Caps.boundaryAngle]
  ring

lemma sign_spin (b : Bool) (t : ClosedBand) :
    (Caps.orientInterval b t).val = Caps.sgn b * t.val := by
  cases b <;> simp [Caps.orientInterval, Caps.sgn, ClosedBand.neg]

def matchChart (i : factors) : AffineTurn where
  turn := (capCoordinates (capIndex i))⁻¹ * (CapCoordinates.matchTurn (matchIndex i))⁻¹ * inverseShift i
  rescale := radialScale (matchIndex i) 1 1 0 (by norm_num)
    (fun t => by simpa only [one_mul, add_zero] using Caps.angle_match _ t)

lemma matchChart_sign :
    ∀ i, (matchChart i).turn.det =
      Caps.sgn (CapCoordinates.matchForward (matchIndex i)) * -(inverseShift i).det := by decide

lemma matchChart_angle (i) (x) :
    (CapCoordinates.matchTurn (matchIndex i)).act
      ((capCoordinates (capIndex i)).act ((matchChart i).embedding.f x).1) =
    (inverseShift i).act x.1 := by
  rw [AffineTurn.angle]
  dsimp [matchChart]
  rw [TorusMatrix.mul_act, TorusMatrix.mul_act, TorusMatrix.act_inv, TorusMatrix.act_inv]

lemma matchChart_alignment (i : factors) (x : slotCylinder.inside.X) :
    capPoint (capIndex i) ((matchChart i).embedding.f x) =
      heightSplitting.matchToCap (matchBoundary.interiorInclusion ((matchPlacement i).f x)) ∧
    |((matchChart i).embedding.f x).2.val| ≤ 15/32 := by
  let b := CapCoordinates.matchForward (matchIndex i)
  let t := Caps.orientInterval b (ClosedBand.into (reflectedHeight (inverseShift i) x.2))
  have ht : t.val = (matchChart i).turn.det * x.2.val := by
    unfold t
    rw [sign_spin, matchChart_sign]
    push_cast
    change Caps.sgn b * -(↑(inverseShift i).det * x.2.val) = _
    unfold b
    ring
  have hp := Caps.angle_match (matchIndex i) t
  have y : ((matchChart i).embedding.f x).2 = Caps.centralBand hp := by
    apply Subtype.ext
    rw [AffineTurn.value, ← ht]
    dsimp only [matchChart, Caps.centralBand]
    rw [radialScale_value, one_mul, add_zero]
  constructor
  · rw [capPoint, y, matchPlacement_chart, ← matchChart_angle]
    exact (Caps.matchFace_top _ _ t).symm.trans (by
      unfold t b
      rw [Caps.orientInterval_involutive]; rfl)
  · rw [y]; exact Caps.central_small hp

private lemma slot_phase_central (s : Slot) (t : ClosedBand) :
    Caps.boundaryAngle s 0 (1/8 * t.val + 3/4) ∈ Caps.central :=
  Caps.boundaryAngle_day s ⟨_, by constructor <;> linarith [t.prop.1, t.prop.2]⟩
    (.inr (by dsimp; linarith [t.prop.1]))

def slotChart (s : Slot) : AffineTurn where
  turn := (capCoordinates (slotCap s))⁻¹ * (CapCoordinates.slotTurn s)⁻¹
  rescale := radialScale s 0 (1/8) (3/4) (by norm_num) (slot_phase_central s)

lemma slotChart_sign :
    ∀ s, (slotChart s).turn.det = Caps.sgn (CapCoordinates.slotForward s) := by decide

lemma slotChart_angle (s) (x) :
    (CapCoordinates.slotTurn s).act
      ((capCoordinates (slotCap s)).act ((slotChart s).embedding.f x).1) = x.1 := by
  rw [AffineTurn.angle]
  dsimp [slotChart]
  rw [TorusMatrix.mul_act, TorusMatrix.act_inv, TorusMatrix.act_inv]

def slotScale (s : Slot) : Excision.ChamberOverlap.IntervalRescaling where
  m := 1/8
  b := Caps.sgn (CapCoordinates.slotForward s) * (3/4)
  pos := by norm_num
  lo := by cases CapCoordinates.slotForward s <;> norm_num [Caps.sgn]
  hi := by cases CapCoordinates.slotForward s <;> norm_num [Caps.sgn]

lemma slotChart_alignment (s : Slot) (x : slotCylinder.inside.X) :
    capPoint (slotCap s) ((slotChart s).embedding.f x) =
      heightSplitting.slotToCap (slotBoundary.interiorInclusion ((slotPlacement s).f
            ((pull (slotScale s)).f x))) ∧
    |((slotChart s).embedding.f x).2.val| ≤ 15/32 := by
  let b := CapCoordinates.slotForward s
  let t := Caps.orientInterval b (ClosedBand.into ((pull (slotScale s)).f x).2)
  have ht : t.val = 1/8 * ((slotChart s).turn.det * x.2.val) + 3/4 := by
    unfold t
    rw [sign_spin, slotChart_sign]
    erw [pull_val]
    dsimp [slotScale, b]
    cases CapCoordinates.slotForward s <;> simp [Caps.sgn]
    ring
  have hp : Caps.boundaryAngle s 0 t.val ∈ Caps.central := by
    rw [ht]
    exact slot_phase_central s (ClosedBand.into (Skein.TorusSlopes.signedHeight
          (slotChart s).turn x.2))
  have y : ((slotChart s).embedding.f x).2 = Caps.centralBand hp := by
    apply Subtype.ext
    rw [AffineTurn.value]
    dsimp only [slotChart, Caps.centralBand]
    rw [radialScale_value, ht]; rfl
  constructor
  · rw [capPoint, y, slotPlacement_chart, pull_angle, ← slotChart_angle s x]
    exact (Caps.slotFace_top _ _ t hp).symm.trans (by
      unfold t b
      rw [Caps.orientInterval_involutive]; rfl)
  · rw [y]; exact Caps.central_small hp

end Charge.Polygon

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000

namespace Charge.Polygon
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Decomposition Skein.EnhancedSewing
  Skein.VacuumPlacement Incidence Collar ExteriorAction Diagonal
open Manifold.Gluing Manifold.Cutting Manifold.TorusGluing
open Function

private lemma match_injective :
    Injective (heightSplitting.matchToCap ∘ matchBoundary.interiorInclusion) :=
  heightSplitting.polygon.cut.right.roundedEquiv.boundaryMap.injective.comp
    (heightSplitting.polygon.cut.right.gluing.pushout.closed_left.injective.comp
      matchBoundary.interiorInclusion_embedding.injective)

private lemma slot_injective :
    Injective (heightSplitting.slotToCap ∘ slotBoundary.interiorInclusion) :=
  heightSplitting.polygon.cut.right.roundedEquiv.boundaryMap.injective.comp
    (heightSplitting.polygon.cut.right.gluing.pushout.closed_right.injective.comp
      slotBoundary.interiorInclusion_embedding.injective)

private lemma match_ne_slot (x y) :
    heightSplitting.matchToCap (matchBoundary.interiorInclusion x) ≠ heightSplitting.slotToCap
      (slotBoundary.interiorInclusion y) := by
  intro e
  have g := heightSplitting.polygon.cut.right.roundedEquiv.boundaryMap.injective e
  have k := (heightSplitting.polygon.cut.right.gluing.pushout.mem_right_iff _).mp ⟨_, g.symm⟩
  exact (heightSplitting.matchPiece.body.mem_inner_iff _).mp ⟨x, rfl⟩ k

private abbrev capBoundaryMap :
    (torusFamily Incidence.Cap).TotalSpace → heightSplitting.capPiece.bd.X :=
  fun x => capPoint x.1 x.2

def matchesIntoCaps : Placement (torusFamily factors) (torusFamily Incidence.Cap) where
  component i := ⟨capIndex i, (matchChart i).embedding⟩
  inj := by
    rintro ⟨i, x⟩ ⟨j, y⟩ e
    have h := match_injective ((matchChart_alignment i x).1.symm.trans
      ((congrArg capBoundaryMap e).trans (matchChart_alignment j y).1))
    exact matchCover.inj (congrArg (fun z => (⟨(), z⟩ :
            (ChamberFamily.one matchBoundary).TotalSpace)) h)

def mergedIntoCaps := mergeMatches.seq matchesIntoCaps

def slotsIntoCaps : Placement (torusFamily Slot) (torusFamily Incidence.Cap) where
  component i := ⟨slotCap i, (slotChart i).embedding⟩
  inj := by
    rintro ⟨i, x⟩ ⟨j, y⟩ e
    have h := slot_injective ((slotChart_alignment i x).1.symm.trans
      ((congrArg capBoundaryMap e).trans (slotChart_alignment j y).1))
    exact ((rescale slotScale).seq slotCover).inj
      (congrArg (fun z => (⟨(), z⟩ : (ChamberFamily.one slotBoundary).TotalSpace)) h)

private lemma separated :
    Disjoint (Set.range mergedIntoCaps.pt) (Set.range slotsIntoCaps.pt) := by
  have h : Disjoint (Set.range matchesIntoCaps.pt) (Set.range slotsIntoCaps.pt) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨⟨i, x⟩, rfl⟩ ⟨⟨j, y⟩, e⟩
    exact match_ne_slot _ _ ((matchChart_alignment i x).1.symm.trans
      ((congrArg capBoundaryMap e.symm).trans (slotChart_alignment j y).1))
  exact h.mono_left (Set.range_comp_subset_range mergeMatches.pt matchesIntoCaps.pt)

def jointPlacement := mergedIntoCaps.join slotsIntoCaps separated

open OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass
variable {R : PhasedCategories} (S : AlgebraAction R .lifted) {E : Morita.DGAlgebra}
variable {m : ParameterLocalization (SlotAlgebra R) E}

def Invariant (m : ParameterLocalization (SlotAlgebra R) E) : Prop :=
  ∀ t, (pushforward R (torusTurn t)).algebraMap m.t₀ = m.t₀

include S

lemma pull_eq (c : Excision.ChamberOverlap.IntervalRescaling) :
    pushforward R (pull c) = Morita.AlgebraMorphismClass.id _ :=
  (pushforward_sway S (.refl _) _ (pull_sway c)).symm.trans (pushforward_id S _)

lemma AffineTurn.eq (f : AffineTurn) :
    pushforward R f.embedding = pushforward R (torusTurn f.turn) := by
  rw [embedding, ← pushforward_seq S, pull_eq S, Morita.AlgebraMorphismClass.comp_id]

def AffineTurn.traceTurn (f : AffineTurn) (h : Invariant m) : MatchedIso m m where
  raw := pushforward R f.embedding
  pinned := by rw [f.eq S]; exact h _
  iso := by
    rw [f.eq S]
    exact pushforward_cover S _ (Skein.TorusSlopes.turn_surjective _)

abbrev torusFactor (R) := VacuumData.one R .lifted slotCylinder

abbrev torusFactors (R) (I : Type) [Fintype I] :=
  VacuumData.ofFamily R .lifted (fun _ : I => slotCylinder)

abbrev matchFactors (R) := (torusFactors R (Fin 9)).pair (torusFactors R (Fin 2))

abbrev capFactors (R) := torusFactors R Incidence.Cap

abbrev jointFactors (R) := (matchFactors R).pair (torusFactors R Slot)

lemma map_factor {I : Type} [Fintype I] (i : I) :
    S.mapAlgebra (torusFactor R) (torusFactors R I) (Placement.inclusion (torusFamily I) i) =
    (Morita.includePowerFactor (SlotAlgebra R) i).algebraClass :=
  S.ofFamily_inclusion (fun _ => slotCylinder) i

def matchInclusionPose (i : factors) : Placement (.one slotCylinder) MatchPair :=
  match i with
  | .inl i => Placement.inclusion MatchPair (.inl i)
  | .inr i => Placement.inclusion MatchPair (.inr i)

attribute [local irreducible] Morita.QuasiFunctor.algebraClass Morita.includeFactor
  Morita.includeLeft Morita.includeRight pushforward Morita.AlgebraMorphismClass.comp
private lemma map_composite (X Y Z : VacuumData R .lifted)
    (p : Placement X.chamberFamily Y.chamberFamily)
    (q : Placement Y.chamberFamily Z.chamberFamily)
    {f : Morita.AlgebraMorphism X.algebra Y.algebra} {g : Morita.AlgebraMorphism Y.algebra
        Z.algebra}
    (h : S.mapAlgebra X Y p = f.algebraClass) (k : S.mapAlgebra Y Z q = g.algebraClass) :
    S.mapAlgebra X Z (p.seq q) = (f.compose g).algebraClass := by
  rw [S.seq X Y Z, h, k, ofMorphism_comp]

lemma map_match (i : factors) :
    S.mapAlgebra (torusFactor R) (matchFactors R) (matchInclusionPose i) =
      (factorInclusion _ i).algebraClass := by
  cases i with
  | inl i =>
    have := map_composite S (torusFactor R) (torusFactors R (Fin 9)) (matchFactors R)
      _ _ (map_factor S i) (S.inl (torusFactors R (Fin 9)) (torusFactors R (Fin 2)))
    exact this
  | inr i =>
    have := map_composite S (torusFactor R) (torusFactors R (Fin 2)) (matchFactors R)
      _ _ (map_factor S i) (S.inr (torusFactors R (Fin 9)) (torusFactors R (Fin 2)))
    exact this

def jointMap :
    Morita.AlgebraMorphismClass (jointTensor (SlotAlgebra R)) (Morita.tensorPower
        (SlotAlgebra R) Incidence.Cap) :=
  S.mapAlgebra (jointFactors R) (capFactors R) jointPlacement

lemma jointMap_matches :
    (Morita.includeLeft _ _).algebraClass ≫ₜ jointMap S =
      S.mapAlgebra (matchFactors R) (capFactors R) mergedIntoCaps := by
  erw [jointMap, ← S.inl (matchFactors R) (torusFactors R Slot), ← S.seq]; rfl

lemma jointMap_slots :
    (Morita.includeRight _ _).algebraClass ≫ₜ jointMap S =
      S.mapAlgebra (torusFactors R Slot) (capFactors R) slotsIntoCaps := by
  erw [jointMap, ← S.inr (matchFactors R) (torusFactors R Slot), ← S.seq]; rfl

def ofPlacements (h : Invariant m) : JointAction m where
  jointMap := jointMap S
  matchTurn i := (matchChart i).traceTurn S h
  slotTurn i := (slotChart i).traceTurn S h
  match_eq i := by
    change _ = pushforward R (matchChart i).embedding ≫ₜ _
    erw [jointMap_matches, ← map_match S, ← map_factor S, pushforward_one S, ← S.seq, ← S.seq]
    cases i <;> rfl
  slot_eq i := by
    change _ = pushforward R (slotChart i).embedding ≫ₜ _
    erw [jointMap_slots, ← map_factor S, ← map_factor S, pushforward_one S, ← S.seq, ← S.seq]
    rfl

end Charge.Polygon

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 25000

namespace Charge.Polygon
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Decomposition Skein.EnhancedSewing
  Skein.VacuumPlacement Incidence Collar ExteriorAction Diagonal
open Manifold.Gluing Manifold.Cutting Manifold.TorusGluing
open Function

open SlotActions OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass
variable {R : PhasedCategories} (S : AlgebraAction R .lifted)
variable {H : Morita.PerfectHulls} {b : CylinderOps} {pin : Morita.DegreeZeroClass (SlotAlgebra R)
    ()}
variable (w : AnnularAction H b pin)

def matchingAction (c : CentralParameter w) (h : Invariant (localization w c))
    (f : Morita.FractionCalculus) :
    MatchingAction w.parameter :=
  (ofPlacements S h).matchingAction f

variable {r : HeightSplitting} {P : SeamDecomposition r} {m : PlacementData AnnularWords.models P}
variable {j : ForgetPhase R AnnularWords.models P} (s : PhasedActions H b pin m j)

lemma torusTurn_eq (t) : torusTurn t = m.turn t := by
  apply Manifold.Collars.OrientedEmbedding.ext_fun
  funext ⟨z, w⟩
  exact Prod.ext (m.chart t z w).1.symm (Subtype.ext (m.chart t z w).2.symm)

lemma invariant (c : CentralParameter s.slotLocalization) :
    Invariant (localization s.slotLocalization c) := by
  intro t
  have a := s.lit.turnUnitEnd_post t s.lit.raw.t
  rw [s.lit.raw.turnUnitEnd_t, s.mark_agrees] at a
  rw [torusTurn_eq (m := m)]
  change (pushforward R _).onCohomology (localization s.slotLocalization c).t₀.val =
    (localization s.slotLocalization c).t₀.val
  rw [pushforward, ofMorphism_onCohomology, dry_pin]
  exact a.symm

end Charge.Polygon

end

end OAI.Geometry.ExoticSphere
