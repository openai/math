import OAI.Geometry.ExoticSphere.Annulus.SeamEvaluation
import OAI.Geometry.Skein.CylinderMovie.FrameEnds

/-!
Compatible paired classes lift to a coherent family realizing the given cap coefficients.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Annulus.CapPairing
open Manifold.Gluing Manifold.Cutting Set Function
open Skein.TangleCategory Skein.EnhancedSewing Skein.FramedFamily
open Skein.PhasedTangle hiding CollarDomain
open Skein.Cylinder
open Skein.Collar Skein.SeamGrammar

variable {Y : Manifold.Collars.OrientedManifold 2}

open _root_.CategoryTheory OAI.CategoryTheory.DG
variable {E : SplitDiagram (TermContext (BoundaryColor .bare)) DGCat}
  {p q r : SurfacePoints .bare Y}
open Skein.SeamAction Skein.SpatialAlgebra OAI.CategoryTheory.DG.BarGluing

variable {F : GlobalDiagram .bare} (S : ComparisonSpan F E)

open MeridianTrace

variable {I : Type}

section

variable {A M : DGCat}
    (r s : A ⟶ M) (k : I → A.Obj) (u : I → BundledDGHom M)

def CompatibleEnds : Prop :=
  ∀ i, (u i).src = r.obj (k i) ∧ (u i).dst = s.obj (k i)

def indexedClass (h : CapPairing.CompatibleEnds r s k u) : MarkedArrowPair I :=
  ⟨A, M, r, s, k, fun i => (u i).atEnds (h i).1 (h i).2⟩

lemma indexedClass_eq {r' s' : A ⟶ M} {k' : I → A.Obj}
    (er : r = r') (es : s = s') (ek : k = k')
    (h : CapPairing.CompatibleEnds r s k u) (h' : CapPairing.CompatibleEnds r' s' k' u) :
    indexedClass r s k u h = indexedClass r' s' k' u h' := by
  subst r' s' k'; rfl

lemma coeff_eq (h : CapPairing.CompatibleEnds r s k u) (i) :
    BundledDGHom.put ((indexedClass r s k u h).classAt i) = u i :=
  BundledDGHom.put_atEnds ..

end

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

private lemma line_one {A B : DGCat} (f : A ⟶ B) (x : A.Obj) :
    mapAt f rfl rfl (A.bundled.one x) = B.bundled.one (f.obj x) :=
  BundledDGHom.put_injective ((BundledDGHom.put_mapAt ..).trans (BundledDGHom.map_one f x))

theorem indexedClass_equivalent {A M A' M' : DGCat}
    {r s : A ⟶ M} {k : I → A.Obj} {u : I → BundledDGHom M}
    {r' s' : A' ⟶ M'} {k' : I → A'.Obj} {u' : I → BundledDGHom M'}
    {h : CapPairing.CompatibleEnds r s k u} {h' : CapPairing.CompatibleEnds r' s' k' u'}
    (a : A ⟶ A') (m : M ⟶ M') (ha : WeakEq a) (hm : WeakEq m)
    (hr : r ≫ m = a ≫ r') (hs : s ≫ m = a ≫ s')
    (hk : ∀ i, a.obj (k i) = k' i)
    (hu : ∀ i, (u i).map m = u' i) :
    (indexedClass r s k u h).Equivalent (indexedClass r' s' k' u' h') := by
  obtain rfl : a.obj ∘ k = k' := funext hk
  let p : MarkedArrowPair.CommutativeSquare (indexedClass r s k u h) (indexedClass r' s' _ u' h') :=
    ⟨a, m, hr, hs⟩
  refine Relation.EqvGen.rel _ _ ⟨⟨p, ha, hm,
    (fun _ => DGCat.HCategory.toIso (CategoryTheory.Iso.refl _)), ?_⟩⟩
  intro i
  change mapAt _ rfl rfl (A'.bundled.one _) ⋄ _ =
    _ ⋄ mapAt _ rfl rfl (A'.bundled.one _)
  rw [CapPairing.line_one, CapPairing.line_one, Morita.id_cohomComp, Morita.cohomComp_id]
  apply BundledDGHom.put_injective
  refine (BundledDGHom.put_mapAt _ m _ _).trans ?_
  rw [coeff_eq, coeff_eq, hu]

theorem exists_local_lift {a : BoundaryColor .bare} {x y : MarkedObject E a} {u v}
    (h : ComparesClass S x y u v) :
    ∃ z : BarGluing.DGHom (S.closedFiber a).toCategory x.closedExpression y.closedExpression,
      (BundledDGHom.put z).map (S.toGeometric a) = u ∧ (BundledDGHom.put z).map (S.toClasses a) =
        v := by
  obtain ⟨j, rfl, rfl⟩ := h
  obtain ⟨z, rfl⟩ :=
    ((quasi_iff_total _).mp ((S.dk_toGeometric a).1.on x.wire_eq y.wire_eq)).2 j
  rw [S.transferHomology_pin]
  exact ⟨z, (BundledDGHom.put_mapAt ..).symm, (BundledDGHom.put_mapAt ..).symm⟩

theorem equivalent_of_local {a b : BoundaryColor .bare} (r s : UnaryExpression a b)
    (k : I → MarkedObject E a)
    {u : I → BundledDGHom (raw F b)} {v : I → BundledDGHom (CapPairing.label E b)}
    {h : CapPairing.CompatibleEnds (Skein.SpatialAlgebra.phasedUnary F r.uno)
        (Skein.SpatialAlgebra.phasedUnary F s.uno) (fun i => (k i).wire) u}
    {h' : CapPairing.CompatibleEnds (E.map r.erased) (E.map s.erased) (fun i => (k i).label) v}
    (g : ∀ i, ComparesClass S ((k i).one r) ((k i).one s) (u i) (v i)) :
    (indexedClass _ _ _ _ h).Equivalent (indexedClass _ _ _ _ h') := by
  choose z zu zv using fun i => exists_local_lift S (g i)
  let m :=
    indexedClass (S.unaryMap r) (S.unaryMap s) (fun i => (k i).closedExpression)
      (fun i => BundledDGHom.put (z i))
    (fun _ => ⟨rfl, rfl⟩)
  refine Relation.EqvGen.trans _ m _ (.symm _ _ ?_) ?_

  · exact indexedClass_equivalent (S.toGeometric a) (S.toGeometric b) (S.dk_toGeometric _).morita
      (S.dk_toGeometric _).morita
      (S.unaryMap_toGeometric _) (S.unaryMap_toGeometric _) (fun i => (k i).wire_eq) zu
  · exact indexedClass_equivalent (S.toClasses a) (S.toClasses b) (S.dk_toClasses _).morita
      (S.dk_toClasses _).morita
      (S.unaryMap_toClasses _) (S.unaryMap_toClasses _) (fun i => (k i).label_eq) zv

namespace CapData

variable (s : CapData E p q)

def PairedDegree (a : MarkedObject E (intervalColor p q))
    (v : BundledDGHom (CapPairing.label E (chamber p q))) :=
  RespectsIdentification S (s.attachWest a) (s.attachEast a) v (BundledDGHom.one _ a.label)

lemma PairedDegree.exists_paired_comparison {a : MarkedObject E (intervalColor p q)} {v}
    (h : s.PairedDegree S a v) :
    ∃ u, ComparesClass S (a.one s.westChamberExpression) (a.one s.eastChamberExpression) u v ∧
      ComparesClass S (a.one s.westActionExpression) (a.one s.eastActionExpression) (u.map (identify F p q).hom)
        (BundledDGHom.one _ a.label) := by
  rw [attachWest_chamber, attachWest_action, attachEast_chamber, attachEast_action]
  exact h

lemma indexedClass_coherent (k : I → MarkedObject E (intervalColor p q))
    {v : I → BundledDGHom (CapPairing.label E (chamber p q))}
    {h : CapPairing.CompatibleEnds (E.map s.westChamberExpression.erased) (E.map s.eastChamberExpression.erased)
      (fun i => (k i).label) v}
    (g : ∀ i, s.PairedDegree S (k i) (v i)) :
    (indexedClass _ _ _ _ h).EquivalentToTrivial := by
  choose u h₁ h₂ using fun i => PairedDegree.exists_paired_comparison S s (g i)
  let r :=
    indexedClass (Skein.SpatialAlgebra.phasedUnary F s.westChamberExpression.uno)
      (Skein.SpatialAlgebra.phasedUnary F s.eastChamberExpression.uno)
    (fun i => (k i).wire) u (fun i => ⟨(h₁ i).ends.1, (h₁ i).ends.2.1⟩)
  let d := identify F p q
  let a :=
    indexedClass (Skein.SpatialAlgebra.phasedUnary F s.westActionExpression.uno)
      (Skein.SpatialAlgebra.phasedUnary F s.eastActionExpression.uno)
    (fun i => (k i).wire) (fun i => (u i).map d.hom)
    (fun i => ⟨(h₂ i).ends.1, (h₂ i).ends.2.1⟩)
  let e := indexedClass (E.map s.westActionExpression.erased) (E.map s.eastActionExpression.erased)
    (fun i => (k i).label) (fun i => BundledDGHom.one _ (k i).label)
    (fun i => (h₂ i).ends.2.2)
  refine ⟨_, fun i => (k i).label, .trans _ r _ (.symm _ _ (equivalent_of_local S _ _ k h₁))
    (.trans _ a _ ?_ (.trans _ e _ (equivalent_of_local S _ _ k h₂) ?_))⟩
  · exact indexedClass_equivalent (𝟙 _) d.hom (WeakEq.id _) (WeakEq.iso _)
      ((s.start.west_comp_identify F q s.westStep).trans (Category.id_comp _).symm)
      ((s.y.east_comp_identify F p s.eastStep).trans (Category.id_comp _).symm)
      (fun _ => rfl) (fun _ => rfl)
  · dsimp only [e]
    rw [indexedClass_eq _ _ (fun i => (k i).label) (fun i => BundledDGHom.one _ (k i).label)
        s.map_westActionExpression s.map_eastActionExpression rfl _ (fun _ => ⟨rfl, rfl⟩)]
    exact Relation.EqvGen.refl _

theorem coherent_of_compatible (k : I → MarkedObject E (intervalColor p q))
    {r t : CapPairing.label E (intervalColor p q) ⟶ CapPairing.label E (chamber p q)}
    {key : I → (CapPairing.label E (intervalColor p q)).Obj}
    {hit : ∀ i, (CapPairing.label E (chamber p q)).bundled.cohomology (r.obj (key i))
        (t.obj (key i))}
    (hr : r = E.map s.westChamberExpression.erased)
    (ht : t = E.map s.eastChamberExpression.erased)
    (hk : ∀ i, key i = (k i).label)
    (g : ∀ i, s.PairedDegree S (k i) (BundledDGHom.put (hit i))) :
    (MarkedArrowPair.mk _ _ r t key hit).EquivalentToTrivial := by
  have e : key = fun i => (k i).label := funext hk
  subst r t key
  exact s.indexedClass_coherent S k (h := fun _ => ⟨rfl, rfl⟩) g

end CapData
end Annulus.CapPairing

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Annulus.CapPairing
open Manifold.Gluing Manifold.Cutting Set Function
open Skein.TangleCategory Skein.EnhancedSewing Skein.FramedFamily
open Skein.PhasedTangle hiding CollarDomain
open Skein.Cylinder
open Skein.Collar Skein.SeamGrammar

variable {Y : Manifold.Collars.OrientedManifold 2}

open _root_.CategoryTheory OAI.CategoryTheory.DG
variable {E : SplitDiagram (TermContext (BoundaryColor .bare)) DGCat}
open Skein.SeamAction Skein.SpatialAlgebra OAI.CategoryTheory.DG.BarGluing

open MeridianTrace

open Skein.CouponArray OAI.CategoryTheory.DG.Seam.Color
variable {p q : (seamColors Y).Node}
variable {F : GlobalDiagram .bare} (S : ComparisonSpan F E)

namespace CapData
variable (s : CapData E p q)
    {x : (CapPairing.label E (chamber p p)).Obj} (hx : s.start.chamber.label = x)

def comparison : InsertionPair (seamDiagram E Y) p q x s.y.chamber.label where
  insertSourceBimodule := hold (intervalColor p q) s.start.chamber
  insertTargetBimodule := hold (intervalColor p q) s.y.chamber
  insertSourceBimodule_split := by rw [←hx]; exact hold_peel ..
  insertTargetBimodule_split := hold_peel ..

lemma comparison_attachWest : (s.comparison hx).gluedHom.rightAction = E.map s.westChamberExpression.erased := by
  change hold _ _ ≫ _ = _
  rw [seamDiagram_right _ _ _ s.westStep]
  exact hold_second ..

lemma comparison_attachEast : (s.comparison hx).gluedHom.leftAction = E.map s.eastChamberExpression.erased := by
  change hold _ _ ≫ _ = _
  rw [seamDiagram_left _ _ _ s.eastStep]
  exact hold_second ..

variable {a : MarkedObject E (intervalColor p q)} {b : MarkedObject E (intervalColor q p)}

def combine (f : BundledDGHom (CapPairing.label E (chamber p p)))
    (g : BundledDGHom (CapPairing.label E (chamber q q))) :=
  (f.map (E.map ((meridianSplit Y).closeOperation p).erased)).compTotal
    (g.map (E.map ((meridianSplit Y).closeOperation q).erased))

theorem corresponds_combine
    {f : BundledDGHom (CapPairing.label E (chamber p p))} {g : BundledDGHom
        (CapPairing.label E (chamber q q))}
    {d e} (pf : f.Homogeneous (0, d)) (pg : g.Homogeneous (0, e))
    (fl : f.src = s.start.chamber.label)
    (fr : f.dst = (s.x.below s.d a b).chamber.label)
    (gl : g.src = (s.x.above s.d a b).chamber.label)
    (gr : g.dst = s.y.chamber.label) :
    Corresponds (join E Y) (s.comparison hx).gluedHom a.mark
      (s.composeCoefficients a f g) (combine f g) := by
  unfold composeCoefficients combine
  rw [← leftInsertion_right p p q a s.westStep, ← leftInsertion_left p q q a s.eastStep, ← join_leg,
      ← join_leg]
  let m := s.x.mate s.d b
  refine corresponds _ _ _ m.chamber.label pf pg (fl.trans hx) gr ?_ ?_ ?_ ?_ ?_
  · rw [leftInsertion_left p q p a s.eastStep, fr]
    exact (congrArg MarkedObject.label (compatibleEndsL (east p q p s.eastStep) a m.chamber)).symm
  · rw [leftInsertion_right q p q a s.westStep, gl]
    exact (congrArg MarkedObject.label (compatibleEndsL (west q p q s.westStep) a m.chamber)).symm
  · subst x; exact holds_pin ..
  · exact holds_pin ..
  · rw [leftInsertion_right p p q a s.westStep, leftInsertion_left p q q a s.eastStep, fr, gl]
    change ((s.x.below s.d a b).chamber.one ((west p p q s.westStep).left
          a.closedExpression)).label =
      ((s.x.above s.d a b).chamber.one ((east p q q s.eastStep).left a.closedExpression)).label
    rw [compatibleEndsL, compatibleEndsL]
    exact congrArg (fun n => n.chamber.label) (PairedLabel.left_right a a m s.eastStep
        s.westStep).symm

def RepresentsCap (a : MarkedObject E (intervalColor p q))
    (z : BundledDGHom (CapPairing.label E (seam Y).ambient)) :
    Prop :=
  ∃ hit, s.PairedDegree S a hit ∧ Corresponds (join E Y) (s.comparison hx).gluedHom a.mark hit z

theorem compatible_combine (j : (markedAction E Y).Adj a.mark b.mark)
    {g : BundledDGHom (CapPairing.label E (chamber q q))} {e}
    (pg : g.Homogeneous (0, e))
    (hg : RespectsIdentification S (s.x.above s.d a b) s.y g (BundledDGHom.put j.ε)) :
    RepresentsCap S s hx a (combine (s.transportCap j) g) := by
  have pf : (s.transportCap j).Homogeneous (0, j.degree) :=
    BundledDGHom.Homogeneous.map (a := BundledDGHom.put j.η) j.grη _
  have f := (s.lift S j).ends
  exact ⟨_, s.triangle S j hg,
    s.corresponds_combine hx pf pg f.1 f.2.1 hg.ends.1 hg.ends.2.1⟩

theorem exists_compatible_lift {I : Type} (k : I → MarkedObject E (intervalColor p q))
    (z : I → CategoryTheory.BigradedDG.Morita.Cohomology ((s.comparison hx).gluedHom.joinedHom
          (join E Y)))
    (h : ∀ i, RepresentsCap S s hx (k i) (BundledDGHom.put (z i))) :
    let key i := (seamDiagram E Y).seamAction.generator (k i).mark
    ∃ hit,
      (instrument (s.comparison hx).gluedHom I key hit).EquivalentToTrivial ∧
      ∀ i, RepresentsClass (join E Y) (s.comparison hx).gluedHom (key i) (hit i) (z i) := by
  intro key
  have hall (i) :
      ∃ hit, RepresentsClass (join E Y) (s.comparison hx).gluedHom (key i) hit (z i) ∧
        s.PairedDegree S (k i) (BundledDGHom.put hit) := by
    obtain ⟨b, w, hit, sheet, t, rfl, he⟩ := h i
    have e : sheet = z i := BundledDGHom.put_injective he
    subst sheet
    exact ⟨_, t, w⟩
  choose hit good mir using hall
  exact ⟨hit, s.coherent_of_compatible S k (s.comparison_attachWest hx) (s.comparison_attachEast hx)
    (fun i => seamDiagram_mark (k i)) mir, good⟩

end CapData
end Annulus.CapPairing

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Annulus.CapPairing
open Manifold.Gluing Manifold.Cutting Set Function
open Skein.TangleCategory Skein.EnhancedSewing Skein.FramedFamily
open Skein.PhasedTangle hiding CollarDomain
open Skein.Cylinder
open Skein.Collar Skein.SeamGrammar

variable {Y : Manifold.Collars.OrientedManifold 2}

open _root_.CategoryTheory OAI.CategoryTheory.DG
variable {E : SplitDiagram (TermContext (BoundaryColor .bare)) DGCat} {p q : SurfacePoints .bare Y}
open Skein.SeamAction Skein.SpatialAlgebra OAI.CategoryTheory.DG.BarGluing

open MeridianTrace

open Skein Skein.BallGerm Skein.CylinderMovie
variable {D : PhasePair} {R : D.Reflection}
variable {K : BallOperations} {r : FilmEvaluation K R.diskAction}
variable [HasMovieOperations]

def RespectsDegree (S : ComparisonSpan (D.globalDiagram .bare) E) (T : MovieEvaluation K E)
    (P : GradedEvaluation r) :=
  ∀ {i} (x y : MarkedObject E i) (F : WireMovie K x.wire y.wire),
    S.transferHomology x y (P.evaluate F) = T.evaluate x y F

variable {S : ComparisonSpan (D.globalDiagram .bare) E} {T : MovieEvaluation K E}
  {P : GradedEvaluation r}
    (h : RespectsDegree S T P)

abbrev degree (P : GradedEvaluation r) {s : PhasedSite .bare} {x y : EnhancedSewing.PhasedTangle s}
    (F : WireMovie K x y) : BundledDGHom (phasedFiber (D.globalDiagram .bare) s).toCategory :=
  BundledDGHom.put (P.evaluate F)

private lemma exists_pushed_path {s t : PhasedSite .bare} {x y : EnhancedSewing.PhasedTangle s}
    (i : UnaryOp s t) (F : WireMovie K x y) {u v}
    (l : i.obj x = u) (rr : i.obj y = v) :
    ∃ G : WireMovie K u v, UnaryPlaced (PhasedTangle.phasedUnary i) F.val G.val ∧
      CapPairing.degree P G = (CapPairing.degree P F).map (SpatialAlgebra.phasedUnary _ i) := by
  subst u v
  refine ⟨_, placeUnary_spec (PhasedTangle.phasedUnary i) F, ?_⟩
  rw [BundledDGHom.map_arrow]
  exact congrArg BundledDGHom.put (P.placeUnary i F)

include h
lemma comparesClass {i} (x y : MarkedObject E i) (F : WireMovie K x.wire y.wire) :
    ComparesClass S x y (CapPairing.degree P F) (T.evaluatedArrow x y F) :=
  ⟨_, rfl, congrArg BundledDGHom.put (h x y F).symm⟩

omit [HasMovieOperations] h in
lemma PairedLabel.obj_wire (x : PairedLabel E p q) :
    (asChamber p q).obj x.action.wire = x.chamber.wire := by
  rw [← x.mirror]; rfl

lemma exists_lift_of_unmarked (x y : PairedLabel E p q)
    (F : WireMovie K x.action.wire y.action.wire)
    (pins : F.val.labeledGerms = []) :
    ∃ G : WireMovie K x.chamber.wire y.chamber.wire,
      G.val.labeledGerms = [] ∧ G.val.field = F.val.field ∧
      RespectsIdentification S x y (T.evaluatedArrow x.chamber y.chamber G)
        (T.evaluatedArrow x.action y.action F) := by
  obtain ⟨G, w, e⟩ := exists_pushed_path (P := P) (asChamber p q) F x.obj_wire y.obj_wire
  refine ⟨G, by rw [w.pins, pins]; rfl, (gaugePull_id _).symm.trans w.field, _, comparesClass h _ _ G, ?_⟩
  change CapPairing.degree P G = (CapPairing.degree P F).map (identify _ _ _).inv at e
  rw [e, ←BundledDGHom.map_comp, CategoryTheory.Iso.inv_hom_id, BundledDGHom.map_id]
  exact comparesClass h _ _ _

namespace CapData
open Skein.CupCap
variable [CylinderReparam.IntervalOperations] {a : MarkedObject E (intervalColor p q)}
  {b : MarkedObject E (intervalColor q p)}
variable (s : CapData E p q) (C : T.DualityData a b)
    {v : SmoothCutoff} (ha : CupCap.Covers v a.configuration.flat)

include ha in
lemma exists_unmarked_path :
    ∃ G : WireMovie K (s.x.above s.d a b).chamber.wire s.y.chamber.wire,
      G.val.labeledGerms = [] ∧
      G.val.field = SeamNormalization.render a.configuration (v.capFlow s.d.capFork) ∧
      RespectsIdentification S (s.x.above s.d a b) s.y (T.evaluatedArrow _ _ G)
        (BundledDGHom.put C.adj.ε) := by
  have hr : T.EvaluatesTo (s.x.above s.d a b).action s.y.action
      (capSmoothCutoff K a.configuration s.d.capFork ha).val (BundledDGHom.put C.adj.ε) := by
    rw [PairedLabel.above_cap _ _ _ _ s.x_action_eq_identity, s.y_action_eq_identity]
    exact C.cap ..
  obtain ⟨F, hF, e⟩ := hr
  obtain ⟨G, g, payPen, gf⟩ := exists_lift_of_unmarked h _ _ F (by rw [hF]; rfl)
  rw [e] at gf
  exact ⟨G, g, by rw [payPen, hF]; rfl, gf⟩

omit [CylinderReparam.IntervalOperations] h in
private lemma realizes_meridian {i j : PairedLabel E q q}
    (G : WireMovie K i.chamber.wire j.chamber.wire)
    (pins : G.val.labeledGerms = []) :
    SeamNormalization.LocalMovie (atlas Y).join (decoratedTangle
        ((meridianSplit Y).closeObject j.chamber).wire) G.val.field
      (mapWire ((meridianSplit Y).closeOperation q).uno G).val := by
  have hg := placeUnary_spec (PhasedTangle.phasedUnary ((meridianSplit Y).closeOperation q).uno) G
  have map := (meridianSplit Y).closeOperation_leg q
  constructor
  · exact hg.pins.trans (by rw [pins]; rfl)
  · rw [show (atlas Y).join.f = _ from map.symm]
    exact hg.field
  · intro z hz t
    exact hg.out (decoratedTangle j.chamber.wire) (show z ∉ range ((meridianSplit Y).closeOperation q).uno.embedding.f by rw [map]; exact hz)

omit [CylinderReparam.IntervalOperations] h in
lemma plain_mono {i} (x y : MarkedObject E i) (F : WireMovie K x.wire y.wire)
    (hf : F.val.labeledGerms = []) :
    (T.evaluatedArrow x y F).Homogeneous (0, (CylinderMovie.degree F).2) := by
  have hz : (CylinderMovie.degree F).1 = 0 := by simp [CylinderMovie.degree,GermDiagram.degree,hf,CylinderMovie.boundaryShift]
  rw [← hz]; exact T.degree ..

omit [CylinderReparam.IntervalOperations] h in
private lemma class_concat {i} (x y z : MarkedObject E i) (F : WireMovie K x.wire y.wire)
    (G : WireMovie K y.wire z.wire) (H : WireMovie K x.wire z.wire)
    (e : classOf (splice H (idle K (decoratedTangle x.wire))) = classOf (splice G F)) :
    T.evaluatedArrow x z H = (T.evaluatedArrow x y F).compTotal (T.evaluatedArrow y z G) := by
  have e₁ :
      T.evaluatedArrow x z (splice H (idle K (decoratedTangle x.wire))) =
        T.evaluatedArrow x z H := by
    rw [T.baton_splice x x z H _, T.baton_idle]
    exact BundledDGHom.one_compTotal (T.evaluatedArrow x z H)
  rw [← e₁, ← T.baton_splice, MovieEvaluation.evaluatedArrow, MovieEvaluation.evaluatedArrow,
      ← T.linear_classOf, ← T.linear_classOf, e]

include C in
theorem compatible_of_path {x} (hx : s.start.chamber.label = x)
    {A : CylinderAlgebra .bare} (std : SkeinPresentation K A)
    (sl : SeamNormalization.AdmitsRescaling s.d s.x.chamber.closedExpression)
    (th : SeamNormalization.ProductNearSeam (seam Y) p s.d.val
        (decoratedTangle ((meridianSplit Y).closeObject s.x.chamber).wire))
    (H : WireMovie K ((meridianSplit Y).closeObject s.x.chamber).wire
        ((meridianSplit Y).closeObject s.y.chamber).wire)
    (hw : SeamNormalization.CircularMovie (atlas Y) a.configuration H) :
    RepresentsCap S s hx a (T.evaluatedArrow _ _ H) := by
  obtain ⟨v, ha⟩ := covers_some a.configuration.flat
  obtain ⟨G, hg, hp, st⟩ := exists_unmarked_path h s C ha
  have stage := realizes_meridian G hg
  rw [hp] at stage
  obtain ⟨F, hf, price⟩ :=
    SeamNormalization.CylinderAction.exists_insertionMovie (meridianSplit Y) C std sl th ha
      (SeamNormalization.SweepLift.cup ..)
  obtain ⟨_, pay⟩ := hw.factor_after_idle ha (SeamNormalization.SweepLift.cup ..) hf
    (G := mapWire ((meridianSplit Y).closeOperation q).uno G) stage
  rw [class_concat _ ((meridianSplit Y).closeObject (s.x.above s.d a b).chamber)
      ((meridianSplit Y).closeObject s.y.chamber)
      F (mapWire ((meridianSplit Y).closeOperation q).uno G) H pay]
  erw [price, T.baton_plant ((meridianSplit Y).closeOperation q) _ _ G]
  exact compatible_combine S s hx C.adj (plain_mono _ _ G hg) st

end CapData

end Annulus.CapPairing

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Annulus.CapPairing
open Manifold.Gluing Manifold.Cutting Set Function
open Skein.TangleCategory Skein.EnhancedSewing Skein.FramedFamily
open Skein.PhasedTangle hiding CollarDomain
open Skein.Cylinder
open Skein.Collar Skein.SeamGrammar

variable {Y : Manifold.Collars.OrientedManifold 2}

open _root_.CategoryTheory OAI.CategoryTheory.DG
variable {E : SplitDiagram (TermContext (BoundaryColor .bare)) DGCat}
  {p q r : Skein.TangleCategory.Configuration Y}
open Skein.SeamAction Skein.SpatialAlgebra OAI.CategoryTheory.DG.BarGluing

open MeridianTrace

def node (p : Skein.TangleCategory.Configuration Y) : (seamColors Y).Node :=
  show SurfacePoints .bare Y from
    { points := p
      phase := 1
      compatiblePhase := ⟨fun _ => rfl, fun _ _ _ => continuousWithinAt_const, by simp⟩
      compactSupport := by simp
      emptyDecidable := Classical.dec _ }

abbrev sideAct (p q : Skein.TangleCategory.Configuration Y) := intervalColor (node p) (node q)

lemma spanSite_eq : unphased (spanSite Y p q) = site (sideAct p q).site :=
  Background.unphased_ext (ends_p (node p) (node q)).symm

def pathWire (a : CylinderTangle p q) : PhasedTangle (sideAct p q).site :=
  basedTangle _ ((unphasedDecoratedTangle _ a).retag spanSite_eq)

def pathOfWire (w : PhasedTangle (sideAct p q).site) : CylinderTangle p q :=
  Undecorated.retag spanSite_eq.symm w.tangle

private lemma uniq {s : PhasedSite .bare} (x y : PhasedTangle s) (e : x.tangle.w = y.tangle.w) :
    x = y :=
  PhasedTangle.ext e ((x.compatiblePhase.bare_eq_one rfl).trans
      (y.compatiblePhase.bare_eq_one rfl).symm)

lemma pathWire_surj : Surjective (pathWire (p := p) (q := q)) :=
  fun w => ⟨pathOfWire w, uniq _ _ rfl⟩

variable {F : GlobalDiagram .bare}

private lemma actual_retag {M : Manifold.Collars.CollaredPiece 2}
    {b c : Skein.PhasedTangle.Background .bare M} (e : b = c) :
    (actual F c).restrict (fun x => (unphasedDecoratedTangle b x).retag e) =
    (actual F b).restrict (unphasedDecoratedTangle b) := by cases e; rfl

lemma venue_eq :
    (phasedFiber F (sideAct p q).site).restrict pathWire = bareFiber F (spanSite Y p q) :=
  actual_retag spanSite_eq

variable (E) in
def pathLabel (a : CylinderTangle p q) : MarkedObject E (sideAct p q) :=
  .ofWire E _ (pathWire a)

variable (E) in
abbrev markedPath (a : CylinderTangle p q) :=
  (seamDiagram E Y).seamAction.generator (pathLabel E a).mark

lemma join_eq_stack (T : TangleOperations) (a : CylinderTangle p q) (b : CylinderTangle q r) :
    ((pathLabel E a).join (pathLabel E b) .half).wire =
      pathWire ((T.stack p q r).obj a b) := by
  change (stackUnaryExpression (node p) (node q) (node r) _).two.obj (pathWire a) (pathWire b) = _
  rw [stackUnaryExpression_half]
  obtain ⟨l, right⟩ := labelOperations.stack_maps (node p) (node q) (node r)
  let f := labelOperations.stack (node p) (node q) (node r)
  let w := f.obj (pathWire a) (pathWire b)
  have h : Stacked a b (pathOfWire w) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [← l]; exact f.underlying.innerL ..
    · rw [← right]; exact f.underlying.innerR ..
    · intro x
      exact (labelOperations.mid (node p) _ _ (pathWire a).tangle (pathWire b).tangle x).trans
        (congrFun (labelOperations.through (node q)).1 _)
  rw [← pushEndpoint_unique h ((T.stack_eq p q r).2.2 a b)]
  exact uniq _ _ rfl

variable (S : ComparisonSpan F E)
include S

lemma pathLabel_unit (T : TangleOperations) (p : Skein.TangleCategory.Configuration Y) :
    (CapPairing.label E (sideAct p p)).bundled.Isomorphic
      ((seamDiagram E Y).seamAction.generator (.unit (node p))) (markedPath E (T.unit p)) := by
  rw [seamDiagram_pin, MarkedObject.identityObject_pin E (p := node p), markedPath,
      seamDiagram_mark]
  exact S.like_of_wire _ _ (uniq _ _ ((labelOperations.through (node p)).1.trans (T.isUnit p).symm))

lemma pathLabel_duo (T : TangleOperations) (a : CylinderTangle p q) (b : CylinderTangle q r) :
    (CapPairing.label E (sideAct p r)).bundled.Isomorphic
      ((seamDiagram E Y).seamAction.composite (pathLabel E a).mark (pathLabel E b).mark)
      (markedPath E ((T.stack p q r).obj a b)) := by
  rw [seamDiagram_duo, MarkedObject.composite_eq_join_label _ _ .half, markedPath, seamDiagram_mark]
  exact S.like_of_wire _ _ (join_eq_stack T a b)

theorem cast_list (p q : Skein.TangleCategory.Configuration Y) :
    (CapPairing.label E (sideAct p q)).bundled.Generates (markedPath E (p := p) (q := q)) ∧
      ∃ i : CategoryTheory.BigradedDG.Morita.QuasiFunctor (bareFiber F (spanSite Y p q))
        (CapPairing.label E (sideAct p q)).bundled.underlying (markedPath E (p := p) (q := q)),
          i.FullyFaithful := by
  have e : markedPath E (p := p) (q := q) = fun a : CylinderTangle p q => (pathLabel E a).label :=
    funext fun a => seamDiagram_mark _
  rw [e, ←venue_eq]
  obtain ⟨i, hi, -⟩ := S.exists_fullyFaithful_lift (pathLabel E (p := p) (q := q))
  exact ⟨S.generates_of_wire _ pathWire_surj, i, hi⟩

end Annulus.CapPairing

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Annulus.CapPairing
open Manifold.Gluing Manifold.Cutting Set Function
open Skein.TangleCategory Skein.EnhancedSewing Skein.FramedFamily
open Skein.PhasedTangle hiding CollarDomain
open Skein.Cylinder
open Skein.Collar Skein.SeamGrammar

variable {Y : Manifold.Collars.OrientedManifold 2}

open _root_.CategoryTheory OAI.CategoryTheory.DG
variable {E : SplitDiagram (TermContext (BoundaryColor .bare)) DGCat}
  {p q r : Skein.TangleCategory.Configuration Y}
open Skein.SeamAction Skein.SpatialAlgebra OAI.CategoryTheory.DG.BarGluing

open MeridianTrace

variable (E p)

def identityLabel : PairedLabel E (node p) (node p) where
  action := .identityObject E _
  chamber := .ofWire E _ ((asChamber _ _).obj (MarkedObject.identityObject E (node p)).wire)
  mirror := rfl

lemma thread_pen :
    (decoratedTangle (meridianWire p)).field =
      gaugePull (meridianSmooth Y) Prod.fst 1 (boundaryOfBeads (node p)).field := by
  rw [gaugePull_one]
  rfl

lemma thread_through (r : ℝ) :
    Skein.SeamNormalization.ProductNearSeam (seam Y) (node p) r
      (decoratedTangle (meridianWire p)) := by
  intro z _
  rw [thread_pen]
  exact pullField_comp (Skein.SeamNormalization.band_here' (seam Y) z).smoothAt smoothAt_fst
    (boundaryOfBeads (node p)).field

abbrev liftedLabel := (meridianSplit Y).closeObject (identityLabel E p).chamber

lemma liftedLabel_wire : (liftedLabel E p).wire = meridianWire p := by
  let w := (liftedLabel E p).wire
  refine PhasedTangle.ext (funext fun z => ?_) (w.compatiblePhase.bare_eq_one rfl)
  by_cases hz : z ∈ range (meridianSplit Y).join.f
  · obtain ⟨x, rfl⟩ := hz
    have h := place_here (meridianSplit Y).join x
    have e :=
      ((meridianSplit Y).closeOperation (node p)).uno.underlying.inner
        (identityLabel E p).chamber.wire.tangle
    apply h.cancel.mp
    refine Eq.trans ?_ (h.smoothAt.pullFrame_comp smoothAt_fst p.w).symm
    refine Eq.trans ?_ (congrFun (labelOperations.through (node p)).1 x)
    rw [← (meridianSplit Y).closeOperation_leg (node p)]
    exact congrFun e x
  · rw [(meridianSplit Y).complement, mem_compl_iff, not_not] at hz
    obtain ⟨x, rfl⟩ := hz
    obtain ⟨r, hr, h⟩ :=
      Skein.SeamNormalization.CylinderAction.productNearSeam_some (meridianSplit Y)
        (identityLabel E p).chamber
    have u : |(0 : Band).val| < r := by change |(0 : ℝ)| < r; rwa [abs_zero]
    apply (Skein.SeamNormalization.band_here' (seam Y) (x, 0)).cancel.mp
    exact congrArg Fiber.frame ((h _ u).trans (thread_through p r _ u).symm)

abbrev chamberLabel := (identityLabel E p).chamber.label

abbrev includedLabel := (SplitDiagram.leg (join E Y) (node p)).obj (chamberLabel E p)

def seamLabel : MarkedObject E (seam Y).ambient :=
  ((liftedLabel E p).rewire (meridianWire p) (liftedLabel_wire E p)).relabel (includedLabel E p) (by
    rw [includedLabel, join_leg]; rfl)

lemma seamLabel_eq : seamLabel E p = liftedLabel E p :=
  MarkedObject.ext rfl

def collarDepth : Skein.SeamNormalization.Depth :=
  (Skein.SeamNormalization.admitsRescaling
      ((identityLabel E p).chamber.closedExpression)).exists.choose

lemma collarDepth_slack :
    Skein.SeamNormalization.AdmitsRescaling (collarDepth E p)
      (identityLabel E p).chamber.closedExpression :=
  (Skein.SeamNormalization.admitsRescaling _).exists.choose_spec

variable (q)

def canonicalCapData : CapData E (node p) (node q) :=
  ⟨collarDepth E p, identityLabel E p, identityLabel E q, rfl, rfl⟩

lemma canonicalCapData_start :
    (canonicalCapData E p q).start.chamber.label = chamberLabel E p := by
  rw [CapData.start, PairedLabel.shifted_w]
  exact (Skein.SeamNormalization.CylinderAction.compress (meridianSplit Y) _ _
      (collarDepth_slack E p)).tags.2.symm

def seamComparison :
    InsertionPair (seamDiagram E Y) (node p) (node q) (chamberLabel E p) (chamberLabel E q) :=
  (canonicalCapData E p q).comparison (canonicalCapData_start E p q)

end Annulus.CapPairing

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Annulus.CapPairing
open Manifold.Gluing Manifold.Cutting Set Function
open Skein.TangleCategory Skein.EnhancedSewing Skein.FramedFamily
open Skein.PhasedTangle hiding CollarDomain
open Skein.Cylinder
open Skein.Collar Skein.SeamGrammar

variable {Y : Manifold.Collars.OrientedManifold 2}

open _root_.CategoryTheory OAI.CategoryTheory.DG
variable {E : SplitDiagram (TermContext (BoundaryColor .bare)) DGCat}
  {p q : Skein.TangleCategory.Configuration Y}
open Skein.SeamAction Skein.SpatialAlgebra OAI.CategoryTheory.DG.BarGluing

open MeridianTrace

open Skein Skein.BallGerm Skein.CylinderMovie
variable {D : PhasePair} {R : D.Reflection}
variable {K : BallOperations} {r : FilmEvaluation K R.diskAction}
variable [HasMovieOperations]

omit [HasMovieOperations] in
lemma wraps {E : SplitDiagram (TermContext (BoundaryColor .bare)) DGCat} (a : CylinderTangle p q)
    (F : WireMovie K (meridianWire p) (meridianWire q))
    (h : RepresentsGerms F.val (sheet K a).toPhasedDiagram) :
    SeamNormalization.CircularMovie (atlas Y) (pathLabel E a).configuration F := by
  have emp : (sheet K a).diagram.list = [] := rfl
  have pen :
      F.val.field = gaugePull (meridianCylinder Y) (B := TangleCategory.cylinder Y)
        (meridianProjection Y) 1 (pathLabel E a).configuration.field := by
    rw [gaugePull_one]
    exact funext fun z => h.field (by simp [Filling.exterior, emp])
  constructor
  · rw [← h.labeledGerms, emp]; rfl
  · rw [pen]
    exact funext fun _ => pullField_comp (sample_smooth (place_here (atlas Y).band _).smoothAt)
      (smooth_meridianProjection Y _) (pathLabel E a).configuration.field
  · rw [pen]
    exact funext fun _ => pullField_comp (sample_smooth (place_here (atlas Y).join _).smoothAt)
      (smooth_meridianProjection Y _) (pathLabel E a).configuration.field

variable [CylinderReparam.IntervalOperations]
variable {S : ComparisonSpan (D.globalDiagram .bare) E} {T : MovieEvaluation K E}
  {P : GradedEvaluation r}
    (h : RespectsDegree S T P)
    (ht : T.HasDuals)
    {A : CylinderAlgebra .bare} (std : SkeinPresentation K A)
include h ht std

private lemma compatible_path {x y} (a : CylinderTangle p q)
    (lx : x = liftedLabel E p) (ly : y = liftedLabel E q)
    (F : WireMovie K x.wire y.wire)
    (hw : SeamNormalization.CircularMovie (atlas Y) (pathLabel E a).configuration F) :
    CapData.RepresentsCap S (canonicalCapData E p q) (canonicalCapData_start E p q) (pathLabel E a)
      (T.evaluatedArrow x y F) := by
  subst x y
  let b := MarkedObject.ofWire E (sideAct q p) (labelOperations.bar (pathLabel E a).wire)
  obtain ⟨C⟩ := ht (pathLabel E a) b rfl
  refine CapData.compatible_of_path h (canonicalCapData E p q) C _ std
    (collarDepth_slack E p) ?_ F hw
  change SeamNormalization.ProductNearSeam _ _ _ (decoratedTangle (liftedLabel E p).wire)
  rw [liftedLabel_wire]
  exact thread_through p _

lemma compatible_coefficient [BallRealization] (a : CylinderTangle p q) :
    CapData.RepresentsCap S (canonicalCapData E p q) (canonicalCapData_start E p q) (pathLabel E a)
      (BundledDGHom.put (S.transferHomology (seamLabel E p) (seamLabel E q)
        (sheetValue (K := K) (R := R.diskAction) (Y := Y) (p := p) (q := q) r a))) := by
  obtain ⟨F, hF⟩ := (moviePresentation K (meridianWire p) (meridianWire q)).to_generator (sheet K a)
  rw [sheetValue, ← P.via F _ hF, h]
  exact compatible_path h ht std a (seamLabel_eq ..) (seamLabel_eq ..) F (wraps a F hF)

end Annulus.CapPairing

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Annulus.CapPairing
open Manifold.Gluing Manifold.Cutting Set Function
open Skein.TangleCategory Skein.EnhancedSewing Skein.FramedFamily
open Skein.PhasedTangle hiding CollarDomain
open Skein.Cylinder
open Skein.Collar Skein.SeamGrammar

variable {Y : Manifold.Collars.OrientedManifold 2}

open _root_.CategoryTheory OAI.CategoryTheory.DG
variable {E : SplitDiagram (TermContext (BoundaryColor .bare)) DGCat}
  {p q : Skein.TangleCategory.Configuration Y}
open Skein.SeamAction Skein.SpatialAlgebra OAI.CategoryTheory.DG.BarGluing

open MeridianTrace

open Skein Skein.BallGerm Skein.CylinderMovie
variable {D : PhasePair} {R : D.Reflection}
variable {K : BallOperations} {r : FilmEvaluation K R.diskAction}

open Skein.SignedDisk (DiskTangle)

variable (z : SatisfiesExcision E)

def seamSystem : CyclicPresentation where
  indexing := seamColors Manifold.Collars.planeDisk
  diagram := seamDiagram E Manifold.Collars.planeDisk
  segal := z.segal.pull _
  rigid := z.rigid _
  target := CapPairing.label E (seam Manifold.Collars.planeDisk).ambient
  cocone := join E Manifold.Collars.planeDisk
  colim := z.excises _
  node p := node p.config
  markedArrow a := (pathLabel E a).mark
  throughObject p := chamberLabel E p.config
  insertionPair p q := seamComparison E p.config q.config

variable (S : ComparisonSpan (D.globalDiagram .bare) E)

def anchored (U : TangleOperations) : (seamSystem z).RealizesActions U D.places where
  place p q := (cast_list S p.config q.config).2.choose
  ff p q := (cast_list S p.config q.config).2.choose_spec
  gen p q := (cast_list S p.config q.config).1
  unit p := pathLabel_unit S U p.config
  composite_iso_stack a b := pathLabel_duo S U a b

def bound : (seamSystem z).RealizesJoin R.diskAction where
  link := (S.exists_fullyFaithful_lift (fun p : Skein.SignedDisk.OrderedConfig => seamLabel E p.config)).choose
  ff := (S.exists_fullyFaithful_lift (fun p : Skein.SignedDisk.OrderedConfig => seamLabel E p.config)).choose_spec.1

lemma bound_link {p q : Skein.SignedDisk.OrderedConfig} (v) :
    (bound (R := R) z S).link.mapCohomology (i := p) (i' := q) v =
      S.transferHomology (seamLabel E p.config) (seamLabel E q.config) v :=
  (S.exists_fullyFaithful_lift (fun p : Skein.SignedDisk.OrderedConfig => seamLabel E p.config)).choose_spec.2 v

variable [HasMovieOperations] [CylinderReparam.IntervalOperations] [BallRealization]
    {T : MovieEvaluation K E} {P : GradedEvaluation r}
    (h : RespectsDegree S T P)
    (ht : T.HasDuals)
    {A : CylinderAlgebra .bare} (std : SkeinPresentation K A)

def strung :
    (seamSystem z).RealizesSheets r (bound z S) := by
  let b := bound (R := R) z S
  have facts := fun (p q : Skein.SignedDisk.OrderedConfig) =>
    CapData.exists_compatible_lift S (canonicalCapData E p.config q.config) (canonicalCapData_start E p.config q.config)
      (fun a : DiskTangle p q => pathLabel E a)
      (fun a => b.link.mapCohomology (i := p) (i' := q)
        (sheetValue (K := K) (R := R.diskAction) (Y := Manifold.Collars.planeDisk) (p := p.config) (q := q.config) r a))
      (fun a => by
        dsimp only [b]
        rw [bound_link]
        exact compatible_coefficient h ht std a)
  exact {
    hit := (facts _ _).choose
    equivalentToTrivial p q := (facts p q).choose_spec.1
    representsClass := (facts _ _).choose_spec.2
  }

def pairedComparison (U : TangleOperations) : MeridianModel U D.places r where
  cyclicPresentation := seamSystem z
  realizesActions := anchored z S U
  bound := bound z S
  realizesSheets := strung z S h ht std

end Annulus.CapPairing

end

end OAI.Geometry.ExoticSphere
