import OAI.Geometry.ExoticSphere.Annulus.CornerRealization
import OAI.Geometry.ExoticSphere.Excision.SeamBalance

/-!
Compare placement on a disk with stacking on a plate to verify the cohomological comparison
criterion for cuts.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Annulus.ParallelCores.PlanarLines

open Skein.SignedDisk Decomposition Skein.EnhancedSewing Skein.TangleCategory Skein.SpatialAlgebra
  Skein.PhasedTangle Skein.Cylinder Disk.Matching
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.MarkedDG _root_.CategoryTheory Category
  MonoidalCategory
open OAI.Algebra.BigradedComplex Skein.SignedDisk.Generators Skein.SignedDisk.WebSector
  Skein.SignedDisk.TangleCategory

variable {F : GlobalDiagram .bare} {s : IsLocal F} {p q r : OrderedConfig}
variable {K : Skein.BallOperations} {T : TangleOperations} {V : TangleAction K T webSector}

namespace DiskReadout

lemma free_change {I : Type} {A : CategoryTheory.BigradedDG.Morita.IndexedCategory I} {i j}
    (x : A.cohomHom i j) (hx : CategoryTheory.BigradedDG.Morita.Homogeneous 0 x)
    (u : CategoryTheory.BigradedDG.Morita.IsInvertible x) : Nonempty
      (CategoryTheory.BigradedDG.Morita.CohomologyIso A i j) := by
  obtain ⟨y, h, k⟩ := u
  refine ⟨⟨x, hx, y, ?_, h, k⟩⟩
  let f : CategoryTheory.BigradedDG.Morita.CohomologyMap (A.homComplex j i) (A.homComplex j j) :=
    ⟨A.mul x, fun _ _ g => by simpa only [zero_add] using hx.mul g⟩
  have k' : Function.LeftInverse (A.mul y) f := fun z =>
    (CategoryTheory.BigradedDG.Morita.cohomComp_assoc y x z).symm.trans (by rw [k, CategoryTheory.BigradedDG.Morita.id_cohomComp])
  exact f.reflects_degree k'.injective (h.symm ▸ A.one_degree j)

lemma image_iso_web [MovieMap.FramingLaws] (g : FramingComparison V) (P : GeneratorData)
    (u : DiskTangle p q) (glaze : PlanarProjection u.w) (x : PlanarCords p q)
      (h : RepresentsColorings (cord u) x) :
    IsoObjects (WebCategory (boundaryGauge p) (boundaryGauge q)) (V.obj u) (webObj x) := by
  obtain ⟨m, j⟩ := (planarProjection_iff u).mp glaze
  obtain ⟨turn⟩ := (P.planar _ m).2 x h
  have z := (tangleEquiv u).hasBlackboardEnds.framingIndex_zero (fun _ e => (j _ e).1) m.1
  have gr := g.gr_shiftMap u
  rw [z, neg_zero] at gr
  obtain ⟨green⟩ := free_change _ gr (g.inv_shiftMap u)
  exact ⟨green.symm.trans ((MovieMap.reduceIso turn).trans
        (CategoryTheory.TwistedComplex.componentIso ResolutionCube.reduceBase x).iso.symm)⟩

variable (G : DiskComparison V s.places)

abbrev diskCategory (F : GlobalDiagram .bare) (p q : OrderedConfig) :=
  (bareFiber F (Skein.SignedDisk.BoundarySite p q)).indexed

abbrev enterDisk (F : GlobalDiagram .bare) (p q) : diskCategory F p q ⟶ ChannelOf F p q :=
  strict (enterBareFiber F _)

def webModel (p q) :
    PlanarLines.WebModel (diskCategory F p q) (boundaryDegree p.boundaryList)
      (boundaryDegree q.boundaryList) :=
  ⟨(G.embed p q).markedMap, (qff_marked _).mpr (G.fullyFaithful p q)⟩

def tangleWebModel (p q) :
    PlanarLines.WebModel (ChannelOf F p q) (boundaryGauge p) (boundaryGauge q) :=
  (DiskReadout.webModel G p q).pre (qff_of_iso (inv (enterDisk F p q)))

lemma tangleWebModel_comparison (p q) :
    enterDisk F p q ≫ (tangleWebModel G p q).comparison = (DiskReadout.webModel G p q).comparison :=
  IsIso.hom_inv_id_assoc _ _

lemma tangleWebModel_line [MovieMap.FramingLaws] (g : FramingComparison V) (P : GeneratorData)
    (u : DiskTangle p q) (glaze : PlanarProjection u.w) (x : PlanarCords p q)
      (h : RepresentsColorings (cord u) x) :
    (tangleWebModel G p q).models (toBoundaryTangle u) x := by
  change IsoObjects _ ((enterDisk F p q ≫ (tangleWebModel G p q).comparison).obj u) _
  rw [tangleWebModel_comparison]
  exact image_iso_web g P u glaze x h

lemma via_naturallyIso {I J : Type} {A : CategoryTheory.BigradedDG.Morita.IndexedCategory I}
    {B : CategoryTheory.BigradedDG.Morita.IndexedCategory J} {f g : I → J}
    {a : CategoryTheory.BigradedDG.Morita.QuasiFunctor A B f}
      {b : CategoryTheory.BigradedDG.Morita.QuasiFunctor A B g}
    (t : ∀ i, CategoryTheory.BigradedDG.Morita.CohomologyIso B (f i) (g i))
    (v : a.Comparison b (fun i => (t i).val)) :
    NaturallyIso a.markedMap b.markedMap :=
  NaturallyIso.via (p := fun i => ArrowUnit.ofIso (t i)) (comparison_marked.mpr ⟨t, fun _ => rfl,
        ⟨v⟩⟩)

lemma move_iso {S : Sector} {V : TangleAction K T S} (G : DiskComparison V s.places)
    {p q r t i j : OrderedConfig} (m : Composition V.juxtaposition p q r t i j) :
    NaturallyIso (s.bareBinary m.actual ≫ (G.embed i j).markedMap)
      (((G.embed p q).markedMap ⊗ₘ (G.embed r t).markedMap) ≫
       (CategoryTheory.BigradedDG.Morita.toQuasiFunctor (m.functor S)).markedMap) := by
  have h :=
    via_naturallyIso (fun u : DiskTangle p q × DiskTangle r t => V.chainIso m u.1 u.2)
      (G.respectsLayout m)
  erw [marked_comp, marked_box, marked_comp, IsLocal.places_two] at h
  exact h.symm

lemma webModel_compatibleWithStack (p q r) :
    CompatibleWithStack (DiskReadout.webModel G p q) (DiskReadout.webModel G q r)
      (DiskReadout.webModel G p r)
      (s.bareBinary (cylinderOperations.stack p.config q.config r.config)) := by
  obtain rfl := cylinderOperations_unique T cylinderOperations
  have h := move_iso G (.stack p q r)
  exact h

lemma pre_iso_naturallyIso {A B C : MarkedDG} {f g : B ⟶ C} (u : A ⟶ B) [IsIso u]
    (h : NaturallyIso (u ≫ f) (u ≫ g)) : NaturallyIso f g := by
  simpa using h.pre (inv u)

lemma compatibleWithStack (p q r) :
    CompatibleWithStack (tangleWebModel G p q) (tangleWebModel G q r) (tangleWebModel G p r)
      (stackObject s p.config q.config r.config) := by
  apply pre_iso_naturallyIso (enterDisk F p q ⊗ₘ enterDisk F q r)
  have e : _ ≫ enterDisk F p r =
      (enterDisk F p q ⊗ₘ enterDisk F q r) ≫ stackObject s p.config q.config r.config :=
    s.bareBinary_enter _
  rw [← assoc, ← e, assoc, tangleWebModel_comparison, ← assoc (_ ⊗ₘ _),
    tensorHom_comp_tensorHom, tangleWebModel_comparison, tangleWebModel_comparison]
  exact webModel_compatibleWithStack G p q r

def diskCalibration [MovieMap.FramingLaws] (g : FramingComparison V) (P : GeneratorData)
    (w : PlacementLaws s) : DiskCalibration s where
  placementLaws := w
  pool := P
  webModel := tangleWebModel G
  pack := compatibleWithStack G
  line := tangleWebModel_line G g P

end DiskReadout
end Annulus.ParallelCores.PlanarLines

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Annulus.ParallelCores.PlanarLines
open Manifold.Gluing Manifold.Cutting Set
open _root_.CategoryTheory Category OAI.CategoryTheory.DG OAI.CategoryTheory.DG.MarkedDG
  Skein.SpatialAlgebra
open Decomposition Skein.TangleCategory Skein.EnhancedSewing Skein.PhasedTangle Skein.Collar
  Skein.SeamGrammar Skein.Cylinder PageCuts

namespace PlateAction

structure PairedStrips where
  l : CollarProfile
  r : CollarProfile
  t : Band
  west : l (-1) = -1
  east : r 1 = 1
  hi : l 1 = t.val
  lo : r (-1) = t.val

abbrev X := cylinder Manifold.Collars.planeDisk

abbrev G := Frame X

abbrev PairedStrips.pair (P : PairedStrips) : VerticalStack.Pair :=
  ⟨P.l, P.r, separation⟩
where
  separation : P.l.Before P.r := P.hi.le.trans P.lo.ge

abbrev PairedStrips.stripProfile (P : PairedStrips) (e : Bool) : CollarProfile := cond e P.l P.r

abbrev thickenStrip (s : CollarProfile) : X.X → X.X := Prod.map id s.bandMap

abbrev PairedStrips.patch (P : PairedStrips) (e : Bool) := thickenStrip (P.stripProfile e)

private lemma agree {s : CollarProfile} {x y : G}
    (h : pullFrame X (thickenStrip s) x = pullFrame X (thickenStrip s) y)
    {u : Band} (v : Manifold.Collars.planeDisk.X) (hu : u ∈ range s.bandMap) :
    x (v, u) = y (v, u) := by
  obtain ⟨u, rfl⟩ := hu
  have f : Skein.FramedFamily.LocalDiffeoAt X X (thickenStrip s) (v, u) :=
    ((Manifold.Orientation.PreservesOrientation.identity Manifold.Collars.planeDisk.orientation).prod s.bandMap_pos).regular _
  exact f.cancel.mp (congrFun h _)

lemma PairedStrips.uniq (P : PairedStrips) (e : Bool) {x y : G}
    (he : pullFrame X (P.patch e) x = pullFrame X (P.patch e) y)
    (hne : pullFrame X (P.patch (!e)) x = pullFrame X (P.patch (!e)) y)
    (ht : ∀ v, x (v, P.t) = y (v, P.t)) :
    x = y := by
  have h (d : Bool) : pullFrame X (P.patch d) x = pullFrame X (P.patch d) y := by
    cases e <;> cases d <;> assumption
  funext ⟨v, u⟩
  rcases lt_trichotomy u P.t with k | rfl | k
  · apply agree (s := P.l) (h true)
    rw [CollarProfile.range_bandMap, P.west, P.hi]
    exact ⟨u.prop.1, k⟩
  · exact ht v
  · apply agree (s := P.r) (h false)
    rw [CollarProfile.range_bandMap, P.lo, P.east]
    exact ⟨k, u.prop.2⟩

abbrev constantFrame (q : Skein.TangleCategory.Configuration Manifold.Collars.planeDisk) : G :=
  pullFrame X (B := Manifold.Collars.planeDisk.toOpenManifold) Prod.fst q.w

variable {F : GlobalDiagram .bare} {a b : Skein.PhasedTangle.Background .bare
    Manifold.Collars.planeDisk.cylinder}
variable {P : PairedStrips} {e : Bool} {q : Skein.TangleCategory.Configuration
    Manifold.Collars.planeDisk} {w : G}
variable {E : SplitDiagram (TermContext (BoundaryColor .bare)) DGCat}

structure CompatiblePlacement (P : PairedStrips) (e : Bool)
    (q : Skein.TangleCategory.Configuration Manifold.Collars.planeDisk) (w : G)
    (f : TangleCategory F a ⟶ TangleCategory F b) : Prop where
  slot : ∃ u, pushFunctor F u = f ∧ (u.placements ()).f = P.patch e
  fills (x) : pullFrame X (P.patch (!e)) (f.obj x).tangle.w = w
  constantFrame_eq (x v) : (f.obj x).tangle.w (v, P.t) = constantFrame q (v, P.t)

open Skein.CylinderMovie

lemma CompatiblePlacement.uniq {f g : TangleCategory F a ⟶ TangleCategory F b}
    (Ff : CompatiblePlacement P e q w f) (Gg : CompatiblePlacement P e q w g) : f = g := by
  obtain ⟨u, rfl, L⟩ := Ff.slot
  obtain ⟨v, rfl, R⟩ := Gg.slot
  have read (k : Skein.PhasedTangle.Unary a b) (l : (k.placements ()).f = P.patch e) (x) :
      pullFrame X (P.patch e) (applyUnary k x).tangle.w = x.tangle.w :=
    l ▸ congrArg Field.frame (k.pull_insert (fun _ => x) ())
  have h (x) : applyUnary u x = applyUnary v x :=
    act_eq (P.uniq e
      ((read u L x).trans (read v R x).symm)
      ((Ff.fills x).trans (Gg.fills x).symm)
      (fun z => (Ff.constantFrame_eq x z).trans (Gg.constantFrame_eq x z).symm))
  refine congrArg (pushFunctor F) (Insertion.unphased_ext (fun _ => L.trans R.symm) ?_)
  funext x
  exact (u.underlying_insert (fun i => unphasedDecoratedTangle a (x i))).symm.trans
    ((congrArg DecoratedTangle.tangle (h (unphasedDecoratedTangle a (x ())))).trans (v.underlying_insert _))

lemma CompatiblePlacement.front {a' : Skein.PhasedTangle.Background .bare
      Manifold.Collars.planeDisk.cylinder} {f : TangleCategory F a ⟶ TangleCategory F b}
    (h : CompatiblePlacement P e q w f) (k : a' = a) :
    CompatiblePlacement P e q w (pushFunctor F (retag k) ≫ f) := by
  subst a'; rw [show retag (a := a) rfl = selfOp a from rfl, pushFunctor_self, id_comp]
  exact h

lemma CompatiblePlacement.after {b' : Skein.PhasedTangle.Background .bare
      Manifold.Collars.planeDisk.cylinder} {f : TangleCategory F a ⟶ TangleCategory F b}
    (h : CompatiblePlacement P e q w f) (k : b = b') :
    CompatiblePlacement P e q w (f ≫ pushFunctor F (retag k)) := by
  subst b'; rw [show retag (a := b) rfl = selfOp b from rfl, pushFunctor_self, comp_id]
  exact h

lemma mono_erase (s : ComparisonSpan F E) {a b : BoundaryColor .bare} {t v : UnaryExpression a b}
    (e : t.gluingComparison = v.gluingComparison) :
    NaturallyIso (actualFunctor F t) (actualFunctor F v) := by
  obtain ⟨f, d, u, -⟩ := exists_unaryComparisonFamily s
  apply naturallyIso_cancel (d a)
  refine (u t).symm.trans ?_
  have k : printedFunctor E t = printedFunctor E v := by
    unfold UnaryExpression.gluingComparison at e; simp only [printedFunctor, e]
  rw [k]; exact u v

section
variable {A B C : BoundaryColor .bare} (t : BinaryExpression A B C)
variable (F : GlobalDiagram .bare)

lemma legL (z : ClosedExpression B) :
    ((Skein.PhasedTangle.phasedUnary (t.right z).uno).placements ()) = t.two.leftEmbedding :=
      t.right_e z

lemma legR (z : ClosedExpression A) :
    ((Skein.PhasedTangle.phasedUnary (t.left z).uno).placements ()) = t.two.rightEmbedding :=
      t.left_e z

lemma fillL (z : ClosedExpression B) (x) :
    (actualFunctor F (t.right z)).obj x = decoratedTangle (t.two.obj (basedTangle _ x) z.wire) :=
  congrArg decoratedTangle (t.right_obj z (basedTangle _ x))

lemma fillR (z : ClosedExpression A) (x) :
    (actualFunctor F (t.left z)).obj x = decoratedTangle (t.two.obj z.wire (basedTangle _ x)) :=
  congrArg decoratedTangle (t.left_obj z (basedTangle _ x))

end

section
variable (p q r : SurfacePoints .bare Manifold.Collars.planeDisk) (P : PairedStrips)

abbrev pair := stackUnaryExpression p q r P.pair

lemma stackL : (PlateAction.pair p q r P).two.leftEmbedding.f = P.patch true := by
  rw [(PlateAction.pair p q r P).two_l _ ((stackPlacement p q r P.pair).has
        (stackPlacement_mem ..))]
  exact stackPlacement_l ..

lemma stackR : (PlateAction.pair p q r P).two.rightEmbedding.f = P.patch false := by
  rw [(PlateAction.pair p q r P).two_r _ ((stackPlacement p q r P.pair).has
        (stackPlacement_mem ..))]
  exact stackPlacement_r ..

lemma stackReading : GapLabels (PlateAction.pair p q r P).expression id q P.t := by
  apply (canonicalLabels .bare Manifold.Collars.planeDisk).realization.labels_at_gaps
    (VerticalStack.stackSchedule p q r P.pair) () P.t 1 _ q rfl
  exact ⟨fun _ => P.hi.le, fun _ => P.lo.ge, rfl⟩

lemma stackMid (x y v) :
    ((PlateAction.pair p q r P).two.obj x y).tangle.w (v, P.t) = constantFrame q.points
      (v, P.t) := by
  have e := congrArg Fiber.frame ((stackReading p q r P).two_field x y v)
  change pullFrame X id _ _ = _ at e
  rwa [Skein.FramedFamily.pullFrame_id] at e

lemma leftPlacement (z : ClosedExpression (intervalColor q r)) :
    CompatiblePlacement P true q.points z.wire.tangle.w (actualFunctor F
        ((PlateAction.pair p q r P).right z)) where
  slot := ⟨_, rfl, by rw [legL, stackL]⟩
  fills x := by
    rw [fillL]
    exact (stackR p q r P) ▸ ((PlateAction.pair p q r P).two.underlying.innerR ..)
  constantFrame_eq x v := by rw [fillL]; exact stackMid ..

lemma rightPlacement (z : ClosedExpression (intervalColor p q)) :
    CompatiblePlacement P false q.points z.wire.tangle.w (actualFunctor F
        ((PlateAction.pair p q r P).left z)) where
  slot := ⟨_, rfl, by rw [legR, stackR]⟩
  fills x := by
    rw [fillR]
    exact (stackL p q r P) ▸ ((PlateAction.pair p q r P).two.underlying.innerL ..)
  constantFrame_eq x v := by rw [fillR]; exact stackMid ..

variable (Q : PairedStrips)

lemma signal :
    (PlateAction.pair p q r P).expression.erase = (PlateAction.pair p q r Q).expression.erase :=
  (stackPlacement_equivalent ..).erase_eq

lemma bendL (s : ComparisonSpan F E) (z : ClosedExpression (intervalColor q r)) :
    NaturallyIso (actualFunctor F ((PlateAction.pair p q r P).right z))
      (actualFunctor F ((PlateAction.pair p q r Q).right z)) := by
  apply mono_erase s
  rw [UnaryExpression.gluingComparison, UnaryExpression.gluingComparison,
      BinaryExpression.erased_right, BinaryExpression.erased_right, signal p q r P Q]

lemma bendR (s : ComparisonSpan F E) (z : ClosedExpression (intervalColor p q)) :
    NaturallyIso (actualFunctor F ((PlateAction.pair p q r P).left z))
      (actualFunctor F ((PlateAction.pair p q r Q).left z)) := by
  apply mono_erase s
  rw [UnaryExpression.gluingComparison, UnaryExpression.gluingComparison,
      BinaryExpression.erased_left, BinaryExpression.erased_left, signal p q r P Q]

end

lemma stub_of_cell (p q : SurfacePoints .bare Manifold.Collars.planeDisk)
    (y : DecoratedTangle (Boundary.bare p.points q.points).signature) :
    ∃ z : ClosedExpression (intervalColor p q), z.wire.tangle.w = y.tangle.w := by
  let x : DecoratedTangle (intervalColor p q).background := y.retag (boundary_sig_eq p q).symm
  obtain ⟨z, r⟩ := ClosedExpression.wire_surj (intervalColor p q) (basedTangle _ x)
  exact ⟨z, by rw [r]; rfl⟩

lemma compatiblePlacement_cmpL {p q r : SurfacePoints .bare Manifold.Collars.planeDisk}
    (s : ComparisonSpan F E)
    (y : DecoratedTangle (Boundary.bare q.points r.points).signature)
    {f g : actualCategory F (intervalColor p q) ⟶ EdgeCategory F p.points r.points}
      {Q : PairedStrips}
    (h : CompatiblePlacement P true q.points y.tangle.w f)
      (k : CompatiblePlacement Q true q.points y.tangle.w g) :
    NaturallyIso f g := by
  obtain ⟨z, e⟩ := stub_of_cell q r y
  rw [← e] at h k
  rw [h.uniq ((leftPlacement p q r _ z).after (boundary_sig_eq p r)),
      k.uniq ((leftPlacement p q r _ z).after (boundary_sig_eq p r))]
  exact (bendL p q r P Q s z).post _

lemma compatiblePlacement_cmpR {p q r : SurfacePoints .bare Manifold.Collars.planeDisk}
    (s : ComparisonSpan F E)
    (y : DecoratedTangle (Boundary.bare p.points q.points).signature)
    {f g : actualCategory F (intervalColor q r) ⟶ EdgeCategory F p.points r.points}
      {Q : PairedStrips}
    (h : CompatiblePlacement P false q.points y.tangle.w f)
      (k : CompatiblePlacement Q false q.points y.tangle.w g) :
    NaturallyIso f g := by
  obtain ⟨z, e⟩ := stub_of_cell p q y
  rw [← e] at h k
  rw [h.uniq ((rightPlacement p q r _ z).after (boundary_sig_eq p r)),
      k.uniq ((rightPlacement p q r _ z).after (boundary_sig_eq p r))]
  exact (bendR p q r P Q s z).post _

section
open Skein.CylinderReparam.OrderedPair

def halves : PairedStrips where
  l := (forkStrips half).lowerProfile
  r := (forkStrips half).upperProfile
  t := 0
  west := by change half.l.f (-1) = _; norm_num [half_l]
  east := by change half.r.f 1 = _; norm_num [half_r]
  hi := by change half.l.f 1 = 0; norm_num [half_l]
  lo := by change half.r.f (-1) = 0; norm_num [half_r]

lemma halves_l : halves.patch true = Prod.map id leftHalf := by
  rw [← half_l_endpoint]; rfl

lemma halves_r : halves.patch false = Prod.map id rightHalf := by
  rw [← half_r_endpoint]; rfl

variable (s : IsLocal F) (p q r : Skein.TangleCategory.Configuration Manifold.Collars.planeDisk)

lemma portionL (y : BoundaryTangle q r) :
    CompatiblePlacement halves true q y.tangle.w
      (MarkedDG.factorL _ y ≫ stackObject s p q r) := by
  erw [stackObject, s.pair_slotL (stackMatching p q r)]
  obtain ⟨l, -, a⟩ := cylinderOperations.stack_eq p q r
  refine ⟨⟨_, rfl, l.trans halves_l.symm⟩, fun x => ?_, fun x => (a x.tangle y.tangle).2.2⟩
  rw [Bool.not_true, halves_r]
  exact (a x.tangle y.tangle).2.1

lemma portionR (x : BoundaryTangle p q) :
    CompatiblePlacement halves false q x.tangle.w
      (MarkedDG.factorR x _ ≫ stackObject s p q r) := by
  erw [stackObject, s.pair_slotR (stackMatching p q r)]
  obtain ⟨-, r', a⟩ := cylinderOperations.stack_eq p q r
  refine ⟨⟨_, rfl, r'.trans halves_r.symm⟩, fun y => ?_, fun y => (a x.tangle y.tangle).2.2⟩
  rw [Bool.not_false, halves_l]
  exact (a x.tangle y.tangle).1

end

theorem help_actionFunctor (s : IsLocal F) (sp : ComparisonSpan F E)
    (b : Bool → Skein.TangleCategory.Configuration Manifold.Collars.planeDisk) (e ν μ : Bool)
    (y : (OneSidedCategory F e (b (inRow e ν μ))).Obj)
    {f : actualCategory F (boundaryChamber (b ν) (b μ)) ⟶ OneSidedCategory F e (b (outRow e ν μ))}
    (h : CompatiblePlacement P e (b (inRow e ν μ)) y.tangle.w f) :
    NaturallyIso f (retagFunctor F (endpointConfiguration (b ν)) (endpointConfiguration (b μ)) ≫
        actionFunctor s b e ν μ y) := by
  cases e
  · exact compatiblePlacement_cmpR (p := endpointConfiguration
        (emptyConfig Manifold.Collars.planeDisk)) (q := endpointConfiguration (b ν))
      (r := endpointConfiguration (b μ))
      sp y h ((portionR s (emptyConfig Manifold.Collars.planeDisk) (b ν) (b μ) y).front (boundary_sig_eq ..))
  · exact compatiblePlacement_cmpL (r := endpointConfiguration
        (emptyConfig Manifold.Collars.planeDisk)) (p := endpointConfiguration (b ν))
      (q := endpointConfiguration (b μ))
      sp y h ((portionL s (b ν) (b μ) (emptyConfig Manifold.Collars.planeDisk) y).front (boundary_sig_eq ..))

open Skein.SeamAction Skein.SeamGrammar.AttachmentProfiles

def PairedStrips.flip (P : PairedStrips) : PairedStrips where
  l := P.r.reversal
  r := P.l.reversal
  t := Band.reflect P.t
  west := by rw [CollarProfile.reversal_neg,P.east]
  east := by rw [CollarProfile.reversal_apply,P.west,neg_neg]
  hi := by rw [CollarProfile.reversal_apply,P.lo]; rfl
  lo := by rw [CollarProfile.reversal_neg,P.hi]; rfl

def leftProfile : Manifold.Collars.IncreasingDiffeo := .affine (1/4) (-(3/4)) (by norm_num)

def seamCompression : Manifold.Collars.IncreasingDiffeo :=
  (.translate 1 : Manifold.Collars.IncreasingDiffeo).trans (compression.trans (.translate (-1)))

lemma leftProfile_apply (x) : leftProfile x = 1/4 * x + -(3/4) := rfl

lemma seamCompression_apply (x) : seamCompression x = compression (x+1) + -1 := rfl

lemma seamCompression_west : seamCompression (-1) = -(1/2) := by
  rw [seamCompression_apply, neg_add_cancel, compression_low]; norm_num

lemma seamCompression_east : seamCompression 1 = 1 := by
  rw [seamCompression_apply, compression_high _ (by norm_num)]; norm_num

def leftStrip : PairedStrips where
  l := ⟨leftProfile, by norm_num [leftProfile_apply], by norm_num [leftProfile_apply]⟩
  r := ⟨seamCompression, by norm_num [seamCompression_west], seamCompression_east.le⟩
  t := ⟨-(1/2), by norm_num⟩
  west := by change leftProfile (-1) = _; norm_num [leftProfile_apply]
  east := seamCompression_east
  hi := by change leftProfile 1 = -(1/2); norm_num [leftProfile_apply]
  lo := seamCompression_west

def endStrip (e : Bool) : PairedStrips := cond e leftStrip leftStrip.flip

variable (e)

def level (x : Band) : ℝ := cond e (x.val+1) (-x.val+1)

lemma level_pos (x) : 0 < level e x := by
  cases e <;> simp only [level, cond] <;> linarith [x.prop.1, x.prop.2]

lemma level_inj : Function.Injective (level e) := by
  intro x y h
  apply Subtype.ext
  cases e <;> simp only [level, cond] at h <;> linarith

lemma level_seamX (t) : level e (seamX e t) = t.val := by
  cases e <;> simp [level, seamX]

lemma lip_act (x) : seamX e (collarTime e x) = ((endStrip e).stripProfile e).bandMap x := by
  apply Subtype.ext
  cases e
  · change 1-(1-x.val)/4 = -leftProfile (-x.val)
    rw [leftProfile_apply]; ring
  · change -1+(1+x.val)/4 = leftProfile x.val
    rw [leftProfile_apply]; ring

lemma lift_body (x) :
    level e (((endStrip e).stripProfile (!e)).bandMap x) = compression (level e x) := by
  cases e
  · change - -seamCompression (-x.val) + 1 = compression (-x.val+1)
    rw [seamCompression_apply]; ring
  · change seamCompression x.val + 1 = compression (x.val+1)
    rw [seamCompression_apply]; ring

abbrev seamSlot : X.X → X.X := ((standardPage e Manifold.Collars.planeDisk).window e).slot

lemma seamSlot_apply (v x) : seamSlot e (v, x) = (v, seamX e (deep e x)) :=
  congrFun (standardPage_rise ..) _

lemma tip (v) :
    seamSlot e (v, contact e) = (v, (endStrip e).t) := by
  rw [seamSlot_apply, AttachmentProfiles.boundary]
  refine Prod.ext rfl (Subtype.ext ?_)
  cases e
  · change (1 : ℝ)-1/2 = - -(1/2)
    norm_num
  · change (-1 : ℝ)+1/2 = -(1/2)
    norm_num

lemma core_level {v x} (h : (v, x) ∉ range (seamSlot e)) : 3/4 ≤ level e x := by
  by_contra! k
  let t : OpenUnit := ⟨level e x, level_pos .., k.trans (by norm_num)⟩
  obtain ⟨y,g⟩ : t ∈ range (deep e) := by rw [range_deep]; exact k
  exact h ⟨(v, y), by
    rw [seamSlot_apply, g]; exact Prod.ext rfl (level_inj _ (level_seamX _ t))⟩

lemma lip_load {l r} (h : AttachmentLaws (standardPage e Manifold.Collars.planeDisk)
      (sideAttachment e) l r) :
    l.f = (endStrip e).patch e := by
  funext ⟨v, x⟩
  rw [h.left]
  change seamSlot e _ = _
  rw [seamSlot_apply, intervalColor_deep, lip_act]; rfl

lemma lift_load {l r} (h : AttachmentLaws (standardPage e Manifold.Collars.planeDisk)
      (sideAttachment e) l r) :
    r.f = (endStrip e).patch (!e) := by
  funext z
  by_cases k : z ∈ range (seamSlot e)
  · obtain ⟨⟨v, x⟩, rfl⟩ := k
    rw [h.slot]
    change seamSlot e _ = _
    rw [seamSlot_apply, seamSlot_apply, ←depth_deep]
    exact Prod.ext rfl (level_inj _ <| by
      erw [level_seamX, lift_body, level_seamX]; rfl)
  · obtain ⟨v, x⟩ := z
    rw [h.core k]
    exact Prod.ext rfl (level_inj _ <| by
      erw [lift_body, compression_high _ (core_level e k)])

private def pool (Y : Manifold.Collars.OrientedManifold 2) (b : BoundaryPiece Y) : CutFamily Y where
  West := Unit
  East := Unit
  west _ := b
  east _ := b
  compatible _ _ := False
  cutting := False.elim

private lemma westReading {Y : Manifold.Collars.OrientedManifold 2} (b : BoundaryPiece Y)
    (p q : SurfacePoints .bare Y) :
    GapLabels (b.leftAttachment p q (sideAttachment false)).expression
      (b.window false).slot p (contact false) := by
  refine ((pool Y b).cutAction .bare).placementSystem.labels_at_gaps
    (ElementaryLayouts.attachWest (d := (pool Y b).splitDiagram .bare) p q () (sideAttachment false)) () (contact false) 1 ?_ p rfl
  exact ⟨fun _ => west_contact.1, fun _ => west_contact.2, rfl⟩

private lemma eastReading {Y : Manifold.Collars.OrientedManifold 2} (b : BoundaryPiece Y)
    (p q : SurfacePoints .bare Y) :
    GapLabels (b.rightAttachment p q (sideAttachment true)).expression
      (b.window true).slot q (contact true) := by
  refine ((pool Y b).cutAction .bare).placementSystem.labels_at_gaps
    (ElementaryLayouts.attachEast (d := (pool Y b).splitDiagram .bare) p q () (sideAttachment true)) () (contact true) 1 ?_ q rfl
  exact ⟨fun _ => east_contact.1, fun _ => east_contact.2, rfl⟩

section
variable (bar : Bool → Skein.TangleCategory.Configuration Manifold.Collars.planeDisk) (ν μ : Bool)

abbrev actionPlacement := chamberAction sideAttachment bar e ν μ

lemma loaded :
    AttachmentLaws (standardPage e Manifold.Collars.planeDisk) (sideAttachment e)
      (actionPlacement e bar ν μ).two.leftEmbedding
      (actionPlacement e bar ν μ).two.rightEmbedding := by
  cases e
  · exact (BoundaryPiece.westAttaches ..).two
  · exact (BoundaryPiece.eastAttaches ..).two

lemma reading :
    GapLabels (actionPlacement e bar ν μ).expression (seamSlot e) (endpointConfiguration
        (bar (inRow e ν μ))) (contact e) := by
  cases e
  · exact westReading ..
  · exact eastReading ..

lemma agreesAtOverlap (x y v) :
    ((actionPlacement e bar ν μ).two.obj x y).tangle.w (v, (endStrip e).t) =
      constantFrame (bar (inRow e ν μ)) (v, (endStrip e).t) := by
  have h : Skein.FramedFamily.LocalDiffeoAt X X (seamSlot e) (v, contact e) :=
    (reading e bar ν μ).localDiffeo v
  have k : Prod.fst ∘ seamSlot e = Prod.fst := by
    funext ⟨v, x⟩; rw [Function.comp_apply, seamSlot_apply]
  rw [← PlateAction.tip e]
  apply h.cancel.mp
  rw [constantFrame, h.smoothAt.pullFrame_comp Skein.FramedFamily.smoothAt_fst, k]
  exact congrArg Fiber.frame ((reading e bar ν μ).two_field x y v)

abbrev endInsertion (p : Skein.TangleCategory.Configuration Manifold.Collars.planeDisk) :=
  endpointUnary e (endpointConfiguration p)

variable (z : ClosedExpression (endSite e (bar (inRow e ν μ))))

lemma end_placement_compatible :
    CompatiblePlacement (endStrip e) e (bar (inRow e ν μ)) z.wire.tangle.w
      (actualFunctor F ((actionPlacement e bar ν μ).right z) ≫ pushFunctor F
          (endInsertion e _)) where
  slot := by
    refine ⟨_, pushFunctor_nest .., ?_⟩
    rw [nest_e, legL]
    exact lip_load e (loaded e bar ν μ)
  fills x := by
    rw [MarkedDG.comp_obj, Function.comp_apply, fillL]
    erw [← lift_load e (loaded e bar ν μ)]
    exact (actionPlacement e bar ν μ).two.underlying.innerR ..
  constantFrame_eq x v := by
    rw [MarkedDG.comp_obj, Function.comp_apply, fillL]
    exact agreesAtOverlap e bar ν μ (basedTangle _ x) z.wire v

private lemma retag_frame {a b : Skein.PhasedTangle.Background .bare
      Manifold.Collars.planeDisk.cylinder} (h : a = b) (x) :
    (applyUnary (retag h) x).tangle.w = x.tangle.w := by subst b; rfl

lemma endFunctor_onFrame (p : Skein.TangleCategory.Configuration Manifold.Collars.planeDisk) (x) :
    ((endFunctor F e p).obj x).tangle.w = x.tangle.w :=
  retag_frame (end_site_eq e p) (applyUnary (endInsertion e p) x)

lemma stack_placement_compatible :
    CompatiblePlacement (endStrip e) e (bar (inRow e ν μ)) ((endFunctor F e _).obj
        (decoratedTangle z.wire)).tangle.w
      (actualFunctor F ((actionPlacement e bar ν μ).right z) ≫ endFunctor F e _) := by
  rw [endFunctor_onFrame, endFunctor, endPlacement, pushFunctor_nest, ← assoc]
  exact (end_placement_compatible e bar ν μ z).after _

end

theorem comparisonWithStack (s : IsLocal F) (p : ComparisonSpan F E) :
    ComparisonWithStack s sideAttachment :=
  fun bar e ν μ z =>
  help_actionFunctor s p bar e ν μ _ (stack_placement_compatible e bar ν μ z)

end PlateAction

theorem plateComparisonCriterion_of_diskCalibration [BarBaseChange] {S : PhasePair}
    (R : S.Reflection)
    {E : SplitDiagram (TermContext (BoundaryColor .bare)) DGCat}
    (p : ComparisonSpan (S.globalDiagram .bare) E) (b : CornerBaseChange E)
    (Q : DiskCalibration (S.isLocal .bare)) :
    PlateComparisonCriterion R.diskAction :=
  plateComparisonCriterion_comparisonWithStack R p b Q (PlateAction.comparisonWithStack _ p)

lemma corner_valid [BarGluing.HasBarGluing]
    {E : SplitDiagram (TermContext (BoundaryColor .bare)) DGCat}
    (h : Skein.SeamAction.ExcisionLaws E) : CornerBaseChange E := by
  intro Y P Q S p q x y
  exact h.bc S.cutFamily ⟨(), (), fun _ => trivial⟩ x y

lemma placementLaws {h : PhaseMode} {F : GlobalDiagram h} {s : IsLocal F}
    (c : CoverGeneratedLocal F) (b : s.FullyFaithfulPlacements) :
    PlacementLaws s where
  fullyFaithfulPlacements := b
  lift m full a :=
    (DisjointPlacements.boundary_bijective (m := m) fun y => mem_iUnion.mp (full y)).surjective a
  total m full a := c.flag s m a (fun y => mem_iUnion.mp (full y))
  plate_dkEquivalence _ _ := c.stream s _ _

end Annulus.ParallelCores.PlanarLines

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Annulus.ParallelCores.PlanarLines

attribute [local instance] Skein.CylinderMovie.hasMovieOperations
  Skein.BallGerm.isotopyAndCompression Skein.BallGerm.ballRealization
  Skein.CylinderReparam.intervalActions
attribute [local instance] Skein.SignedDisk.Writhe.framingLaws
attribute [local irreducible] Excision.Chamber.chamberExtension Excision.Chamber.enhancedModel

def diskCalibration : DiskCalibration (Excision.Chamber.chamberPair.isLocal .bare) :=
  DiskReadout.diskCalibration (V := Skein.SignedDisk.tangleCategories.tangleAction)
    (s := Excision.Chamber.chamberPair.isLocal .bare)
    Excision.Chamber.chamberExtension.diskModel
      Skein.SignedDisk.markedRealization.toFramingComparison
      Skein.SignedDisk.Generators.generatorData
    (placementLaws (Excision.Chamber.chamberExtension.covered .bare)
        (Excision.Chamber.chamberExtension.diskActionLaws .bare).fullyFaithfulPlacements)

theorem plateComparisonCriterion : PlateComparisonCriterion Excision.phaseLift.phased :=
  plateComparisonCriterion_of_diskCalibration Excision.Chamber.reflection
    (Excision.Chamber.enhancedModel.comparisonSpan .bare)
    (corner_valid (Excision.Seam.rigidSegal .bare)) diskCalibration

end Annulus.ParallelCores.PlanarLines

end

end OAI.Geometry.ExoticSphere
