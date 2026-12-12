import OAI.Geometry.Skein.AttachmentRescaling
import OAI.Geometry.Skein.SeamAction.IncidenceOperations
import OAI.Geometry.Skein.SeamNormalization.CupCapFactorization

/-!
Uniform rescaling near a cut permits cup and cylinder insertions on either side of the seam.
-/

namespace OAI.Geometry.Skein.SeamNormalization

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder BallGerm CylinderMovie
open OAI.Geometry.Skein.CupCap hiding constantParam
open scoped ContDiff

variable {K : BallOperations} {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}

open Collar SeamGrammar CylinderReparam

namespace Depth
variable (d : Depth)

def cut : OpenUnit := ⟨1 - 8*d.val/3, by constructor <;> linarith [d.pos, d.lt_quarter]⟩

lemma cut_keeps {W : CollaredRegion} {x : W.surface.X} {t : Band} {b : Bool}
    (hz : W.slot (x, t) ∈ W.fixedCore d.cut)
    (hb : ∀ s, W.anchor x s → s = b) :
    d.val ≤ (deep b t).val := by
  have h : -d.cut.val < toward b t := by
    rcases (CollaredRegion.fixedCore_slot ..).mp hz with ⟨s,hs,h⟩|h
    · rw [← hb s hs]
      linarith [d.cut.2.1]
    · obtain ⟨l, r⟩ := abs_lt.mp h
      cases b
      · exact neg_lt_neg r
      exact l
  cases b
  · rw [deep_false, contractProfile_apply, halfProfile_apply, endpoint]
    change -(1 - 8*_ /3) < -t.val at h
    linarith
  rw [deep_true, contractProfile_apply, halfProfile_apply, endpoint]
  change -(1 - 8*_ /3) < t.val at h
  linarith

lemma foot_west (t : Band) :
    d.compression.bandMap (centralPair.l.bandMap t) =
    (halfProfile false).bandMap ((d.step false).intervalProfile.bandMap t) :=
  congrArg (fun u : CollarProfile => u.bandMap t) d.hemi_insertionProfile_west.symm

lemma foot_east (t : Band) :
    d.compression.bandMap (centralPair.r.bandMap t) =
    (halfProfile true).bandMap ((d.step true).intervalProfile.bandMap t) :=
  congrArg (fun u : CollarProfile => u.bandMap t) d.hemi_insertionProfile_east.symm

end Depth

lemma nearZero_cut (k : OpenUnit) :
    ∀ᶠ d in nearZero, k ≤ d.cut := by
  have e : (0:ℝ) < 3 * (1 - k.val) / 8 := by linarith [k.2.2]
  filter_upwards [nearZero_lt e] with d hd
  change k.val ≤ 1 - 8*d.val/3
  linarith

variable {a : BoundaryColor h}

def AdmitsRescaling (d : Depth) (x : ClosedExpression a) : Prop :=
  ∀ {j : Embedding a.region a.region}, FixesCore a.region d.cut j.ambient.f →
    ∃ y, TransportsInputs x y j.ambient.f ∧ HasConstantLift x y

lemma admitsRescaling (x : ClosedExpression a) : ∀ᶠ d in nearZero, AdmitsRescaling d x := by
  obtain ⟨k, hk⟩ := StandardOutsideCore.exists_k (a := a.boundaryData) (decoratedTangle x.wire)
  filter_upwards [nearZero_cut k] with d hd j hj
  exact muffled hk (hj.mono (CollaredRegion.fixedCore_mono hd))

end

end OAI.Geometry.Skein.SeamNormalization

namespace OAI.Geometry.Skein.SeamNormalization

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder BallGerm CylinderMovie
open OAI.Geometry.Skein.CupCap hiding constantParam
open scoped ContDiff

variable {K : BallOperations} {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}

open Collar CylinderReparam OAI.CategoryTheory.DG Manifold.Cutting.ProperCut

variable [HasMovieOperations] [IntervalOperations]
variable {p q : SurfacePoints h Y} {W : BoundaryColor h} {σ : EnhancedSewing.Seam W.site Y}
  {d : Depth}
variable {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat} {A : CylinderAlgebra h}
  {T : MovieEvaluation K E}
variable {x y : MarkedObject E W} {a : MarkedObject E (intervalColor p q)}
  {a' : MarkedObject E (intervalColor q p)}

theorem lower_cup (D : SkeinPresentation K A) (C : T.DualityData a a')
    {s : SmoothCutoff} (ha : Covers s a.configuration.flat) {b} (hb : SweepLift s d b)
    (t : UnaryExpression (intervalColor p p) W)
    (slot : t.uno.embedding.f = (narrowEmbedding σ d).f)
    (h : ProductNearSeam σ p d.val (decoratedTangle x.wire))
    (hx : HasConstantLift x.closedExpression
        (t.act (MarkedObject.identityObject E p).closedExpression))
    (hy : t.act (a.join a' centralPair).closedExpression = y.closedExpression) :
    ∃ F : WireMovie K x.wire y.wire, SeamMovie σ a.configuration d b F ∧
      T.evaluatedArrow x y F = (BarGluing.BundledDGHom.put C.adj.η).map (E.map t.erased) := by
  obtain ⟨f, hf⟩ := h.exists_cylinderInsertion

  let G := castEnds (placeUnary f (cupSmoothCutoff K a.configuration centralPair ha)) hf.unit rfl
  have sx :
      HasConstantLift x.closedExpression ((MarkedObject.identityObject E p).one
          t).closedExpression := hx
  have p :=
    (C.cup centralPair ha).by_plant t (placeUnary_spec f
        (cupSmoothCutoff K a.configuration centralPair ha))
    (hf.slot.trans slot.symm) hf.phase (constantDecoration (boundaryOfBeads p)) (by rw [hf.unit, sx.tags.1])
  have g : T.EvaluatesTo x y G.val _ :=
    MovieEvaluation.EvaluatesTo.soften D sx (p.closedExpression rfl hy)
  have pt : SeamMovie σ a.configuration d _ G := hf.seamMovie h ha
  obtain ⟨F, hF⟩ := pt.exists_seamMovie_of_sweepLift (SweepLift.cup s d) hb
  have r := g.via (pt.eval_eq (SweepLift.cup s d) hF hb)
  let H := castEnds F rfl r.ends.2.symm
  exact ⟨H, ⟨hF.marks, hF.hasProfile, hF.out⟩, MovieEvaluation.EvaluatesTo.eq r⟩

end

end OAI.Geometry.Skein.SeamNormalization

namespace OAI.Geometry.Skein.SeamNormalization.CylinderAction

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Function
open EnhancedSewing PhasedTangle Collar SeamAction SeamGrammar
open _root_.CategoryTheory OAI.CategoryTheory.DG

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {w : PhasedSite h}
  {σ : EnhancedSewing.Seam w Y} (c : σ.Split)
variable {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat} {p q r : SurfacePoints h Y}

variable (d : Depth)

lemma slim (b : Bool) :
    FixesCore c.cutWindow d.cut (c.interiorShift (d.step b)) := by
  intro z hz
  by_cases e : z ∈ range (c.slot b)
  · obtain ⟨⟨x, t⟩, rfl⟩ := e
    rw [(c.interiorShift_reparametrizes _).slot, SideAttachment.profiles_self]
    have h := d.cut_keeps (b := b) hz (fun s h => ((c.cutAnchor_face ..).mp h).symm)
    exact congrArg (fun u => c.slot b (x, u)) (d.sideProfile_fixedDeep b t h)
  exact (c.interiorShift_reparametrizes _).fixes (SideAttachment.profiles_opposite _) e

lemma small_hatch :
    c.interiorShift (d.quarter.step true) ∘ c.cylinderInclusion (d.step true) =
      c.cylinderInclusion (d.step true) := by
  funext ⟨x, t⟩
  unfold Seam.Split.cylinderInclusion
  simp only [comp_apply, Prod.map_apply, id_eq, (c.interiorShift_reparametrizes _).slot,
      SideAttachment.profiles_self]
  exact congrArg (fun u => c.slot true (x, u)) (d.quarter.sideProfile_fixedDeep true _
      (d.insertionProfile_deep t))

lemma small_inset :
    c.interiorShift (d.quarter.step true) ∘ c.interiorShift (d.step true) =
      c.interiorShift (d.step true) := by
  funext z
  by_cases e : z ∈ range (c.slot true)
  · obtain ⟨⟨x, t⟩, rfl⟩ := e
    simp only [comp_apply, (c.interiorShift_reparametrizes _).slot, SideAttachment.profiles_self]
    exact congrArg (fun u => c.slot true (x, u)) (d.quarter.sideProfile_fixedDeep true _
        (d.sideProfile_deep t))
  rw [comp_apply, (c.interiorShift_reparametrizes (d.step true)).fixes
      (SideAttachment.profiles_opposite _) e]
  exact (c.interiorShift_reparametrizes _).fixes (SideAttachment.profiles_opposite _) e

lemma offsetMap_inset :
    c.interiorShift d.offsetInsertion = c.interiorShift (d.step true) := c.interiorShift_same rfl

variable (x : MarkedObject E (c.cutColor p p))
variable (a : MarkedObject E (intervalColor p q)) (b : MarkedObject E (intervalColor q p))

def insertLeft := c.actLeft b x (d.step true)

def insertTwice := c.actLeft a (insertLeft c d x b) (d.quarter.step true)

def insertBoth := c.actRight a (insertLeft c d x b) (d.step false)

def offsetMap := (c.leftOperation p p p d.offsetInsertion).right x.closedExpression

lemma offsetMap_cross (u : MarkedObject E (intervalColor p p)) :
    u.one (offsetMap c d x) = c.actLeft u x d.offsetInsertion :=
  MarkedObject.ext (BinaryExpression.right_act ..)

def unitImage := (MarkedObject.identityObject E p).one (offsetMap c d x)

lemma compress (hx : AdmitsRescaling d x.closedExpression) :
    HasConstantLift x.closedExpression (unitImage c d x).closedExpression := by
  obtain ⟨y, ty, sy⟩ := hx (slim c d true)
  suffices (unitImage c d x).closedExpression = y by rwa [this]
  refine Expression.ext_steps fun l => ?_
  rw [unitImage, offsetMap_cross, c.steps_actLeft, MarkedObject.steps_identityObject, empty_union,
      offsetMap_inset]
  exact (ty l id).symm

lemma offsetMap_end :
    (a.join b offsetPair).one (offsetMap c d x) = insertTwice c d x a b := by
  refine MarkedObject.ext (Expression.ext_steps fun l => ?_)
  have left : c.cylinderInclusion d.offsetInsertion ∘ Prod.map id offsetPair.l.bandMap =
      c.cylinderInclusion (d.quarter.step true) :=
    funext fun z => congrArg (fun t => c.slot true (z.1, t)) (d.offsetInsertion_front z.2)
  have right : c.cylinderInclusion d.offsetInsertion ∘ Prod.map id offsetPair.r.bandMap =
      c.cylinderInclusion (d.step true) :=
    funext fun z => congrArg (fun t => c.slot true (z.1, t)) (d.offsetInsertion_back z.2)
  simp only [offsetMap_cross, insertTwice, insertLeft, c.steps_actLeft, MarkedObject.steps_join,
      id_comp]
  erw [left, right, small_hatch, small_inset, offsetMap_inset, union_assoc]

def closingMap := (c.clipOperation p p d.clip).right x.closedExpression

def insertionBand := σ.narrowBand ∘ Prod.map id d.compression.bandMap

lemma closingMap_slot : (closingMap c d x).uno.embedding.f = insertionBand (σ := σ) d := by
  rw [closingMap, BinaryExpression.right_e]
  exact (c.clipOperation_respectsRelations ..).narrowBand_reparam

def shiftBoth : Embedding c.cutWindow c.cutWindow :=
  (c.shift (d.step true)).seq (c.shift (d.step false))

lemma shiftBoth_slim : FixesCore c.cutWindow d.cut (shiftBoth c d).ambient.f := by
  intro z hz
  change c.interiorShift (d.step false) (c.interiorShift (d.step true) z) = _
  rw [slim c d true hz]
  exact slim c d false hz

lemma pushes_shiftBoth : c.GluesProfiles (c.join.f ∘ (shiftBoth c d).ambient.f) d.clip.profiles :=
  have r : d.sideProfile = (d.step false).profiles * (d.step true).profiles := by funext b; cases b <;> rfl
  c.gluesProfiles_join.comp (r.symm ▸ (c.interiorShift_reparametrizes _).comp (c.interiorShift_reparametrizes _))

lemma closingMap_steps (z : ClosedExpression (intervalColor p p)) (l) :
    Expression.restrictionsAlong ((closingMap c d x).act z) l id =
      Expression.restrictionsAlong z l (insertionBand (σ := σ) d) ∪
        Expression.restrictionsAlong x.closedExpression l (c.join.f ∘
          (shiftBoth c d).ambient.f) := by
  have h := c.realizeClip_both p p d.clip
  rw [closingMap, BinaryExpression.right_act, (c.clipOperation p p d.clip).steps _ _
      (c.realizeClip ..)
    rfl (h.mem _) (h.mem _), h.legs.reparametrization.unique (pushes_shiftBoth c d), h.legs.narrowBand_reparam]
  rfl

lemma closingMap_start (hx : AdmitsRescaling d x.closedExpression) :
    HasConstantLift (c.closeObject x).closedExpression ((closingMap c d x).act
        (MarkedObject.identityObject E p).closedExpression) := by
  obtain ⟨y, ty, sy⟩ := hx (shiftBoth_slim c d)
  suffices (closingMap c d x).act (MarkedObject.identityObject E p).closedExpression =
      (c.closeOperation p).act y by
    rw [this]
    exact sy.act _
  refine Expression.ext_steps fun l => ?_
  rw [closingMap_steps, MarkedObject.steps_identityObject, empty_union, c.steps_close]
  exact (ty l _).symm

lemma insertionBand_left :
    insertionBand (σ := σ) d ∘ Prod.map id centralPair.l.bandMap =
      c.join.f ∘ c.cylinderInclusion (d.step false) := by
  funext ⟨x, t⟩
  exact (congrArg (fun y => σ.narrowBand (x, y)) (d.foot_west t)).trans (c.join_face_slot ..).symm

lemma insertionBand_right :
    insertionBand (σ := σ) d ∘ Prod.map id centralPair.r.bandMap =
      c.join.f ∘ (c.interiorShift (d.step false) ∘ c.cylinderInclusion (d.step true)) := by
  rw [c.interiorShift_cylinderInclusion _ _ (by decide)]
  funext ⟨x, t⟩
  exact (congrArg (fun y => σ.narrowBand (x, y)) (d.foot_east t)).trans (c.join_face_slot ..).symm

lemma closingMap_end :
    (closingMap c d x).act (a.join b centralPair).closedExpression =
      (c.closeObject (insertBoth c d x a b)).closedExpression := by
  refine Expression.ext_steps fun l => ?_
  rw [closingMap_steps, MarkedObject.steps_join, c.steps_closeObject, insertBoth, insertLeft,
      c.steps_actRight, c.steps_actLeft]
  erw [insertionBand_left c, insertionBand_right c, union_assoc]
  rfl

end

end OAI.Geometry.Skein.SeamNormalization.CylinderAction

namespace OAI.Geometry.Skein.SeamNormalization.CylinderAction

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Function
open EnhancedSewing PhasedTangle Collar SeamAction SeamGrammar
open _root_.CategoryTheory OAI.CategoryTheory.DG

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {w : PhasedSite h}
  {σ : EnhancedSewing.Seam w Y} (c : σ.Split)
variable {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat} {p q r : SurfacePoints h Y}

open Skein FramedFamily BallGerm Cylinder CylinderReparam CylinderMovie Manifold.Cutting.ProperCut

variable {d : Depth} {x : MarkedObject E (c.cutColor p p)}

lemma under (hx : AdmitsRescaling d x.closedExpression) :
    gaugePull Y.cylinder.inside.toOpenManifold (narrowEmbedding σ d).f 1
      (decoratedTangle (c.closeObject x).wire).field =
    (constantDecoration (boundaryOfBeads p)).field := by
  let t := closingMap c d x
  let u := MarkedObject.identityObject E p
  have sx : HasConstantLift (c.closeObject x).closedExpression (u.one t).closedExpression :=
    closingMap_start c d x hx
  rw [show (narrowEmbedding σ d).f = t.uno.embedding.f from (closingMap_slot c d x).symm, sx.tags.1]
  exact (phasedUnary t.uno).pull_insert (fun _ => decoratedTangle u.wire) ()

lemma productNearSeam (hx : AdmitsRescaling d x.closedExpression) :
    ProductNearSeam σ p (3*d.val/4) (decoratedTangle (c.closeObject x).wire) := by
  intro z hz
  obtain ⟨z, rfl⟩ := d.opening_mem.mpr hz
  have e := place_here (d.opening Y) z
  refine (gaugePull_cancel (g := 1) e.bij.2).mp ?_
  refine (pullField_comp e.smoothAt (band_here' σ _).smoothAt _).trans ?_
  refine (congrFun (under c hx) z).trans ?_
  exact (pullField_comp (bandIncl_here z).smoothAt smoothAt_fst _).trans
    (pullField_comp e.smoothAt smoothAt_fst _).symm

lemma productNearSeam_some (x : MarkedObject E (c.cutColor p p)) :
    ∃ r, 0 < r ∧ ProductNearSeam σ p r (decoratedTangle (c.closeObject x).wire) := by
  obtain ⟨d, h⟩ := (admitsRescaling x.closedExpression).exists
  exact ⟨_, by linarith [d.pos], productNearSeam c h⟩

variable [HasMovieOperations] [IntervalOperations]
variable {K : BallOperations} {A : CylinderAlgebra h} {T : MovieEvaluation K E}
variable {a : MarkedObject E (intervalColor p q)} {b : MarkedObject E (intervalColor q p)}

variable (d x) (C : T.DualityData a b)

def unitValue := (BarGluing.BundledDGHom.put C.adj.η).map (E.map (offsetMap c d x).erased)

lemma exists_placedCup :
    ∃ F : WireMovie K (unitImage c d x).wire (insertTwice c d x a b).wire,
      UnaryPlaced (phasedUnary (offsetMap c d x).uno) (CupCap.cupMovie K a.configuration
          offsetPair).val F.val ∧
      T.evaluatedArrow (unitImage c d x) (insertTwice c d x a b) F = unitValue c d x C := by
  obtain ⟨G, e, v⟩ := C.cupExpression offsetPair
  have h := T.baton_plant (offsetMap c d x) _ _ G
  rw [v] at h
  rw [← offsetMap_end]
  exact ⟨_, e ▸ placeUnary_spec _ G, h⟩

variable {d x}

lemma offsetMap_evaluation (D : SkeinPresentation K A) (hx : AdmitsRescaling d x.closedExpression) :
    ∃ F : WireMovie K x.wire (insertTwice c d x a b).wire,
      F.val.labeledGerms = [] ∧ T.evaluatedArrow x (insertTwice c d x a b) F =
        unitValue c d x C := by
  obtain ⟨F, hF, e⟩ := exists_placedCup c d x C
  obtain ⟨G, g, r⟩ := MovieEvaluation.EvaluatesTo.soften D (compress c d x hx) (T.evaluatesTo _ _ F)
  exact ⟨G, by rw [g, hF.pins]; rfl, r.trans e⟩

lemma exists_insertionMovie (D : SkeinPresentation K A) (hx : AdmitsRescaling d x.closedExpression)
    (hy : ProductNearSeam σ p d.val (decoratedTangle (c.closeObject x).wire))
    {s : CupCap.SmoothCutoff} (ha : CupCap.Covers s a.configuration.flat)
    {z} (hz : SweepLift s d z) :
    ∃ F : WireMovie K (c.closeObject x).wire (c.closeObject (insertBoth c d x a b)).wire,
      SeamMovie σ a.configuration d z F ∧
      T.evaluatedArrow (c.closeObject x) (c.closeObject (insertBoth c d x a b)) F =
        (unitValue c d x C).map (E.map (c.closeOperation p).erased) := by
  have e :
      termArrow (x := ctx⟦intervalColor p p⟧) (c := σ.ambient) (closingMap c d x).expression.erase =
        termArrow (c := c.cutColor p p) (offsetMap c d x).expression.erase ≫ termArrow (c.closeOperation p).expression.erase :=
    c.clip_right_erased ..
  rw [unitValue, ← BarGluing.BundledDGHom.map_comp, ← E.map_comp]
  simp only [← e]
  exact lower_cup D C ha hz _ (closingMap_slot c d x) hy (closingMap_start c d x hx)
    (closingMap_end ..)

end

end OAI.Geometry.Skein.SeamNormalization.CylinderAction

namespace OAI.Geometry.Skein.SeamAction

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set
open EnhancedSewing Collar SeamGrammar OAI.CategoryTheory.DG _root_.CategoryTheory

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {d : SplitSeam.{0}}

namespace CutAction
open OAI.CategoryTheory.DG.SplitSeam OAI.CategoryTheory.DG.SplitSeam.Slot

variable {p q : d.Node} {i : d.West} {j : d.East} (R : CutAction h Y d)
variable (x : d.WestMark i p) (y : d.EastMark j q) (a : d.canJoin i j)

private def nullaryTerm (k : d.Key) : SubstitutionSystem.Term ctx⟦⟧ k.slot :=
  d.keyColors.key k ctx⟦⟧

private lemma normalizedTerm_nullaryTerm (k : d.Key) :
    R.rename.normalizedTerm (nullaryTerm k) = R.values k :=
  (R.placementSystem.interpret_key _ k _).trans (Inset.weakenClosed_nil _)

private lemma attachAndGlue_factor :
    appendConstants (arrow p q) (nullaryTerm (.west x)) (nullaryTerm (.east y)) ≫
      (ElementaryLayouts.attachAndGlue p q a).underlying =
    (appendConstant (arrow p q) (nullaryTerm (.east y)) ≫ (actEast j p q).underlying) ≫
      (prependConstant (nullaryTerm (.west x)) (east j p) ≫ (join p a).underlying) :=
  SplitSeam.ext_arrow (Fin.cases rfl (fun i => Fin.elim0 i))

lemma collarWidth_factor (c : ClosingLayout) (s : SideAttachment true) :
    appendConstants (intervalColor (R.eye p) (R.eye q)) (R.values (.west x)) (R.values (.east y)) ≫
      termArrow (R.layout (ElementaryLayouts.collarWidth p q a c)).erase =
    (appendConstant (intervalColor (R.eye p) (R.eye q)) (R.values (.east y)) ≫
      termArrow (c := (R.east j).east (R.eye p))
        ((R.east j).rightInsertion (R.eye p) (R.eye q) s).erase) ≫
    (prependConstant (R.values (.west x)) ((R.east j).east (R.eye p)) ≫
      termArrow (c := (R.cutting a).wholeContext h) ((R.cutting a).join (R.eye p)).erase) := by
  have e := congrArg R.rename.functor.map (attachAndGlue_factor x y a)
  simp only [Functor.map_comp, SubstitutionMap.map_appendConstants,
      SubstitutionMap.map_appendConstant, SubstitutionMap.map_prependConstant,
    normalizedTerm_nullaryTerm] at e
  erw [R.map_layout (ElementaryLayouts.collarWidth p q a c), R.map_enterE p q j s,
      R.map_enterZ] at e
  exact e

end CutAction

namespace Cutting

variable {P Q : BoundaryPiece Y} (S : Cutting P Q) (c : ClosingLayout)
variable {p q : SurfacePoints h Y}

private abbrev sidesCompatible : (S.splitDiagram h).canJoin () () := trivial

private abbrev collarLayout (p q : SurfacePoints h Y) :=
  ElementaryLayouts.collarWidth (d := S.splitDiagram h) p q S.sidesCompatible c

def placements (p q : SurfacePoints h Y) :
    Placement ctx⟦intervalColor p q, P.west p, Q.east q⟧.color (S.wholeContext h) :=
  (S.cutAction h).layout (S.collarLayout c p q)

lemma uses_placements (p q : SurfacePoints h Y) (i) :
    i ∈ (S.placements c p q).used :=
  (S.cutAction h).layout_mem (S.collarLayout c p q) i

variable (x : ClosedExpression (P.west p)) (y : ClosedExpression (Q.east q))

def attachBoth : UnaryExpression (intervalColor p q) (S.wholeContext h) :=
  TernaryPlacement.fill x y (S.placements c p q) (S.uses_placements c p q)

lemma erased_attachBoth (s : SideAttachment true) :
    termArrow (x := ctx⟦intervalColor p q⟧) (c := S.wholeContext h)
      (S.attachBoth c x y).expression.erase =
    termArrow (c := Q.east p) ((Q.rightAttachment p q s).right y).expression.erase ≫
      termArrow ((S.pair p).left x).expression.erase := by
  rw [attachBoth, TernaryPlacement.erased_fill, BinaryExpression.erased_right,
      BinaryExpression.erased_left]
  exact @CutAction.collarWidth_factor h Y (S.splitDiagram h) p q () ()
    (S.cutAction h) x y S.sidesCompatible c s

abbrev contact (z : Y.X × Band) :=
  S.window.slot (z.1, c.intervalProfile.bandMap z.2)

abbrev inPlacements (p q : SurfacePoints h Y) (i : Fin 3) :=
  ((S.placements c p q).leg (S.uses_placements c p q i)).ambient.f

lemma contact_eq (p q : SurfacePoints h Y) :
    S.inPlacements c p q 0 = S.contact c :=
  funext fun z => (S.cutAction h).layout_slot (S.collarLayout c p q) (0 : Fin 3) z.1 z.2

lemma attachBoth_slot :
    (S.attachBoth c x y).uno.embedding.f = S.contact c := by
  rw [attachBoth, TernaryPlacement.slot]
  exact S.contact_eq c p q

structure FixedOnSeam (P : BoundaryPiece Y) (c : ClosingLayout) (b : Bool)
    (g : (P.sideChamber b).inside.X → (P.sideChamber b).inside.X) : Prop where
  core {z} : z ∈ (P.window b).core → g z = z
  seam (x t) : ∃ u, g ((P.window b).slot (x, t)) = (P.window b).slot (x, u) ∧
    (c.profiles b).bandMap t = (halfProfile b).bandMap u

lemma fixedOnSeam {b} {s : SideAttachment b} {l g}
    (loads : AttachmentLaws P s l g)
    (slot : ∀ t, (c.profiles b).bandMap t = (halfProfile b).bandMap (s.profile.bandMap t)) :
    FixedOnSeam P c b g.f :=
  ⟨loads.core, fun x t => ⟨_, loads.slot x t, slot t⟩⟩

variable {g : (P.sideChamber false).inside.X → (P.sideChamber false).inside.X}
variable {f : (Q.sideChamber true).inside.X → (Q.sideChamber true).inside.X}

lemma cinchL (p q : SurfacePoints h Y) (hg : FixedOnSeam P c false g) :
    S.inPlacements c p q 1 = (S.insert false).f ∘ g := by
  let R := S.cutAction h
  funext z
  rw [Function.comp_apply]
  by_cases e : z ∈ range (P.window false).slot
  · obtain ⟨⟨x, t⟩, rfl⟩ := e
    obtain ⟨u, hu, v⟩ := hg.seam x t
    erw [hu, S.insert_slot]
    rw [← v]
    exact R.layout_slot (S.collarLayout c p q) (1 : Fin 3) x t
  rw [hg.core e]
  exact congrArg Subtype.val (R.corePoint_inj _
    ((R.layout_corePoint (S.collarLayout c p q) (1 : Fin 3) ⟨z, e⟩).symm.trans
      (R.corePointL S.sidesCompatible ⟨z, e⟩).symm))

lemma cinchR (p q : SurfacePoints h Y) (hf : FixedOnSeam Q c true f) :
    S.inPlacements c p q 2 = (S.insert true).f ∘ f := by
  let R := S.cutAction h
  funext z
  rw [Function.comp_apply]
  by_cases e : z ∈ range (Q.window true).slot
  · obtain ⟨⟨x, t⟩, rfl⟩ := e
    obtain ⟨u, hu, v⟩ := hf.seam x t
    erw [hu, S.insert_slot]
    rw [← v]
    exact R.layout_slot (S.collarLayout c p q) (2 : Fin 3) x t
  rw [hf.core e]
  exact congrArg Subtype.val (R.corePoint_inj _
    ((R.layout_corePoint (S.collarLayout c p q) (2 : Fin 3) ⟨z, e⟩).symm.trans
      (R.corePointR S.sidesCompatible ⟨z, e⟩).symm))

variable {Z : Type}

lemma attachBoth_steps (hg : FixedOnSeam P c false g) (hf : FixedOnSeam Q c true f)
    (z : ClosedExpression (intervalColor p q)) (l) :
    Expression.restrictionsAlong ((S.attachBoth c x y).act z) l id =
      Expression.restrictionsAlong z l (S.contact c) ∪
      Expression.restrictionsAlong x l ((S.insert false).f ∘ g) ∪
      Expression.restrictionsAlong y l ((S.insert true).f ∘ f) := by
  rw [← S.contact_eq c p q, ← S.cinchL c p q hg, ← S.cinchR c p q hf]
  exact TernaryPlacement.steps x y _ _ z l id

lemma pair_steps (y : ClosedExpression (Q.east p)) (l) (f : _ → Z) :
    Expression.restrictionsAlong ((S.pair p).act x y) l f =
      Expression.restrictionsAlong x l (f ∘ (S.insert false).f) ∪
      Expression.restrictionsAlong y l (f ∘ (S.insert true).f) :=
  (S.pair p).steps x y (S.join p) rfl trivial trivial l f

end Cutting

end

end OAI.Geometry.Skein.SeamAction

namespace OAI.Geometry.Skein

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function
open Skein EnhancedSewing PhasedTangle Collar SeamAction CylinderMovie CylinderReparam
open OAI.CategoryTheory.DG Manifold.Cutting.ProperCut

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {P Q : BoundaryPiece Y}
  {d : SeamNormalization.Depth}
variable {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat} {p q : SurfacePoints h Y}
variable {K : BallOperations}

namespace SeamAction

lemma AttachmentLaws.slim {b} {l g} (h : AttachmentLaws P (d.step b) l g) :
    FixesCore (P.window b) d.cut g.f := by
  intro z hz
  by_cases e : z ∈ range (P.window b).slot
  · obtain ⟨⟨x, t⟩, rfl⟩ := e
    rw [h.slot]
    exact congrArg (fun u => (P.window b).slot (x, u))
      (d.sideProfile_fixedDeep b t (d.cut_keeps hz (fun _ => id)))
  exact h.core e

namespace Attaches

variable {b : Bool} {r s : SurfacePoints h Y}
variable {t : Placement ctx⟦intervalColor p q, P.markedBoundary b r⟧.color (P.markedBoundary b s)}
variable (ht : Attaches P (d.step b) t)

abbrev cylinderMap := (t.leg (ht.mem 0)).ambient.f

abbrev pieceMap := (t.leg (ht.mem 1)).ambient.f

lemma cinched : Cutting.FixedOnSeam P d.clip b ht.pieceMap :=
  Cutting.fixedOnSeam _ ht.legs (fun _ => rfl)

lemma soft {x : ClosedExpression (P.markedBoundary b r)}
    (hx : SeamNormalization.AdmitsRescaling d x) :
    ∃ y, TransportsInputs x y ht.pieceMap ∧ HasConstantLift x y :=
  hx ht.legs.slim

lemma steps_left (x : MarkedObject E (P.markedBoundary b r))
    (a : MarkedObject E (intervalColor p q))
    {Z : Type} (l) (f : _ → Z) :
    Expression.restrictionsAlong (x.one (ht.reversalComponent.left
          a.closedExpression)).closedExpression l f =
      Expression.restrictionsAlong a.closedExpression l (f ∘ ht.cylinderMap) ∪
        Expression.restrictionsAlong x.closedExpression l (f ∘ ht.pieceMap) := by
  change Expression.restrictionsAlong ((ht.reversalComponent.left a.closedExpression).act
      x.closedExpression) l f = _
  rw [BinaryExpression.left_act]
  exact ht.reversalComponent.steps _ _ t rfl (ht.mem 0) (ht.mem 1) l f

end Attaches

namespace Cutting

variable (S : Cutting P Q)
variable (x : MarkedObject E (P.west p)) (y : MarkedObject E (Q.east p))

lemma steps_both (l) :
    Expression.restrictionsAlong (S.both x y).closedExpression l id =
      Expression.restrictionsAlong x.closedExpression l (S.insert false).f ∪
        Expression.restrictionsAlong y.closedExpression l (S.insert true).f :=
  S.pair_steps x.closedExpression y.closedExpression l id

lemma attachBoth_start (hx : SeamNormalization.AdmitsRescaling d x.closedExpression)
    (hy : SeamNormalization.AdmitsRescaling d y.closedExpression) :
    HasConstantLift (S.both x y).closedExpression
      ((S.attachBoth d.clip x.closedExpression y.closedExpression).act
        (MarkedObject.identityObject E p).closedExpression) := by
  have w := P.westAttaches p p (d.step false)
  have e := Q.eastAttaches p p (d.step true)
  obtain ⟨x', tx, sx⟩ := w.soft hx
  obtain ⟨y', ty, sy⟩ := e.soft hy
  suffices (S.attachBoth d.clip x.closedExpression y.closedExpression).act
      (MarkedObject.identityObject E p).closedExpression = (S.pair p).act x' y' by
    rw [this]
    exact sx.double sy (S.pair p)
  refine Expression.ext_steps (fun l => ?_)
  rw [S.attachBoth_steps d.clip _ _ w.cinched e.cinched, S.pair_steps,
    tx, ty, MarkedObject.steps_identityObject, empty_union]
  rfl

lemma attachBoth_end (a : MarkedObject E (intervalColor p q))
    (a' : MarkedObject E (intervalColor q p)) (d : SeamNormalization.Depth) :
    (S.attachBoth d.clip x.closedExpression y.closedExpression).act
      (a.join a' SeamNormalization.centralPair).closedExpression =
      (S.both (x.one (P.attachWest a d)) (y.one (Q.attachEast a' d))).closedExpression := by
  have w := P.westAttaches p q (d.step false)
  have e := Q.eastAttaches q p (d.step true)
  refine Expression.ext_steps (fun l => ?_)
  rw [S.attachBoth_steps d.clip _ _ w.cinched e.cinched,
    MarkedObject.steps_join, S.steps_both]
  erw [w.steps_left x a, e.steps_left y a']

  have left : S.contact d.clip ∘ Prod.map id SeamNormalization.centralPair.l.bandMap =
      (S.insert false).f ∘ w.cylinderMap := by
    funext ⟨u, t⟩
    erw [comp_apply, comp_apply, Attaches.cylinderMap, w.legs.left, S.insert_slot, ← d.foot_west]
    rfl
  have right : S.contact d.clip ∘ Prod.map id SeamNormalization.centralPair.r.bandMap =
      (S.insert true).f ∘ e.cylinderMap := by
    funext ⟨u, t⟩
    erw [comp_apply, comp_apply, Attaches.cylinderMap, e.legs.left, S.insert_slot, ← d.foot_east]
    rfl
  rw [left, right, union_assoc, union_assoc, union_left_comm
      (Expression.restrictionsAlong a'.closedExpression l _), union_assoc]

lemma through_both :
    ∀ᶠ d in SeamNormalization.nearZero, SeamNormalization.ProductNearSeam (S.seam h) p d.val
      (decoratedTangle (S.both x y).wire) := by
  obtain ⟨u, k⟩ := gluingSystem_rigid.collar S.split p x.wire y.wire
  filter_upwards [SeamNormalization.nearZero_lt u.2.1] with d hd z hz
  exact k _ _ (hz.trans hd)

end Cutting
end SeamAction

theorem Collar.MovieEvaluation.hasSeamEvaluation [HasMovieOperations] [IntervalOperations]
    {A : CylinderAlgebra h}
    (S : SkeinPresentation K A) (T : MovieEvaluation K E) :
    T.HasSeamEvaluation := by
  intro Y P Q Z p q x y
  filter_upwards [SeamNormalization.admitsRescaling x.closedExpression,
      SeamNormalization.admitsRescaling y.closedExpression, Z.through_both x y] with d hx hy hxy
  intro a a' C s ha b hb x' y'
  let t := Z.attachBoth d.clip x.closedExpression y.closedExpression
  have e : termArrow t.expression.erase = Z.inclusion x y d :=
    Z.erased_attachBoth d.clip _ _ (d.step true)
  simp only [← e]
  exact SeamNormalization.lower_cup S C ha hb t (Z.attachBoth_slot ..)
    hxy (Z.attachBoth_start x y hx hy) (Z.attachBoth_end x y a a' d)

end

end OAI.Geometry.Skein
