import OAI.Geometry.Skein.WeightedTangle.Realization.PotentialDiagrams
import OAI.Geometry.Skein.WeightedTangle.Realization.TwistSymmetries

/-!
The potential on a diagram of weighted sites induces a twisted realization and compatible maps of
its collision transport and retraction.
-/

namespace OAI.Geometry.Skein.WeightedTangle.Realization

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false
set_option genInjectivity false

open Manifold.Gluing Set Function FramedFamily
open PhasedTangle hiding ordinaryUnary CompatibleAt

open OAI.CategoryTheory.DG _root_.CategoryTheory Category PortAction SpatialAlgebra
open OAI.CategoryTheory.DG.BarGluing OAI.CategoryTheory.DG.SimplicialCurvature
open OAI.CategoryTheory.DG.CoherentSections hiding Component

attribute [local instance] DGCat.relativeDK

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism}
  {F G H : GlobalDiagram .bare}

lemma projectStep {n : ℕ} (t : Fin n → SiteFamily P) (j : Q ⟶ P) :
    Realization.project.totalMap.map (Families.step t j) =
      Index.step (Realization.project.totalMap.obj (Families.inputContext t)) j :=
  Index.ext rfl fun i => (Realization.project.map _).variable_eq (Families.bundleSites
      (fun k => (t k).pull j)) i

lemma projectFace (d : RealizationHypotheses G) (s : SiteFamily P) (p : P) :
    face d.evaluator s p =
      G.map (Index.active_step (Realization.project.totalMap.obj (Families.oneSite s))
          (Topology.Prism.const Topology.Prism.unit p)) := by
  change G.map (Realization.project.strictOnSlots.preservesSlots.active
      (Families.active_here _ p)) = _
  simp only [Families.restrictAt, projectStep]

namespace RealizationHypotheses

variable (d : RealizationHypotheses G)

lemma fullyFaithfulFaces : FullyFaithfulFaces d.evaluator := by
  intro P s p
  rw [projectFace]
  exact (d.stepEquivalences _ _).1

include d in
lemma hasFiniteRealization [EvaluationPrinciple.{1}] : Nonempty (FiniteRealization G) := by
  have eval {M : Manifold.Collars.CollaredPiece 2} {s : Site M}
      (x : ClosedTerm d.labelFamily True s) :
      ∃ y, x.HasFiniteFibers True → Nonempty (EvaluationCertificate d.identity x y) := by
    by_cases h : x.HasFiniteFibers True
    · obtain ⟨y, k⟩ := has_evaluationCertificate d.identity x h
      exact ⟨y, fun _ => k⟩
    obtain ⟨y, _⟩ :=
      (d.completeSegal.completeAtUnary (x := Realization.project.totalMap.obj (oneSite s))
      (show Nat.card (Fin 1) = 1 by simp)).zero
    exact ⟨y, fun e => (h e).elim⟩
  let E : TermEvaluation d.evaluator d.labelFamily := ⟨fun x => (eval x).choose⟩
  obtain ⟨q, o, _⟩ := EvaluationPrinciple.realize d.identity E
    (fun x h => Classical.choice ((eval x).choose_spec h))
  obtain ⟨dry, apt⟩ := EvaluationPrinciple.restrictedTransport d.fullyFaithfulFaces q
  exact ⟨d, E, q, o, dry, apt⟩

end RealizationHypotheses

namespace FiniteRealization

variable (d : FiniteRealization G)

lemma resolvedTangleUnderlyingComparison :
    PullbackAction.ResolvedTangle d.underlyingComparison.interpretationMap :=
  fun _ _ => bijective_id

lemma admitsExtension :
    ∃ D : RestrictedTransport d.underlying.interpretation False,
      PreservesRestrictedTransport d.underlyingComparison D d.finiteTransport :=
  ⟨_, PullbackAction.law d.resolvedTangleUnderlyingComparison d.finiteTransport
      (d.forgetfulLabels.holdsHasFiniteFibers False True)⟩

lemma labelSurjective : LabelSurjective d.underlying.interpretation := by
  intro M s x
  refine ⟨x, ?_⟩
  change (categoryAt _ _).bundled.Isomorphic _ (d.evaluation.eval (d.forgetfulLabels.closedTerm _))
  rw [d.forgetfulLabels.atom]
  exact ⟨(d.labelIso.isoFromTo _).iso⟩

end FiniteRealization

variable {n : ℕ}

lemma uniformZero {L : Fin 0 → Manifold.Collars.CollaredPiece 2} {s : Site M} {t : ∀ i, Site (L i)}
    {X : Labels} {S : SectionSystem SiteContexts} {E : TermEvaluation S X}
      (q : OperationEvaluation E True)
    (A : StationaryOp t s) (x : ∀ i, ClosedTerm X True (t i))
    (e f : S.LiftedObject (inputContext t)) (u : ∀ i, BundledGrassmannHom (categoryAt S (t i))) :
    q.opIso A x e u = q.opIso A x f u := by
  obtain ⟨b, rfl, rfl, _⟩ := lift_inputs S t e f u (fun i => i.elim0) (fun i => i.elim0)
  have h (e) : E.Up True x e u := ⟨fun i => i.elim0, fun i => i.elim0⟩
  have leg := q.stable A b (h _) (h _) (fun i => i.elim0)
  rw [S.send_arrowVal b (A.active (fun i => i.elim0)), S.blank b
      (inferInstanceAs (IsEmpty (Fin 0))),
    BundledGrassmannHom.map_one] at leg
  have tr : (q.opIso A x (S.dst b) u).src = _ := leg.topRight
  change _ = (S.activeMap (A.active (fun i => i.elim0))).obj (S.objectVal (S.src b)) at tr
  have w := leg.w
  rwa [BundledGrassmannHom.compTotal_one, ← tr, BundledGrassmannHom.one_compTotal] at w

namespace NullaryTerms

variable {t : Fin 0 → SiteFamily P} {s : P → WeightedTangle.Boundary M}
variable {x : ∀ p, DecoratedTangle (s p)} (h : DecoratedTanglePlot x)

abbrev chamber : SiteFamily P where
  chamber := M
  s p := .weightZero _ ⟨x p⟩
  plot := .weightZero h

def asNullary : MovingOp t (chamber h) where
  dom := univ
  admissibleOp p := .null _ (.weightZero (x p))
  plot := .null _ (.weightZero h) (.weightZero h)
  finiteNonzeroFibers p := by
    intro c n
    change Set.Finite (support ((RegularTangle.weightZero (x p)).profile c))
    rw [RegularTangle.weightZero_weightZero (x p) c n, support_zero]
    exact finite_empty

variable {X : Labels} {L : Fin 0 → Manifold.Collars.CollaredPiece 2} {t' : ∀ i, Site (L i)}

lemma join_w_zero {s : Site M} (A : StationaryOp t' s) (y : ∀ i, ClosedTerm X True (t' i)) :
    (A.join y).profile = A.regularOp.profile :=
  (Term.plug_profile _ _).trans ((congrArg (A.term X).paste (funext (fun i => i.val.elim0))).trans
    (A.term X).paste_empty)

lemma stationaryOpZeroExt {s : Site M} {A B : StationaryOp t' s} {y : ∀ i, ClosedTerm X True (t' i)}
    (e : A.join y = B.join y) : A = B :=
  PartialOp.ext _ _ (Set.ext (fun i => i.elim0)) (fun _ i => i.elim0) (fun p => by
    rw [Topology.Prism.unit_eq p Topology.Prism.unit.point]
    exact (join_w_zero A y).symm.trans (e ▸ join_w_zero B y))

lemma shape (p : P) (y : ∀ i, ClosedTerm X True ((t i).s p)) :
    ((asNullary (t := t) h).spot p).join y = .weightZero X (x p) := by
  apply ClosedTerm.ext (join_w_zero _ _)
  rw [StationaryOp.join, Term.plug_marks, StationaryOp.term_marks, iUnion_of_empty, union_empty]; rfl

abbrev name : ObjectTuple (Realization.project.totalMap.obj (Families.oneSite (chamber h))) :=
  fun _ => ⟨x, h⟩

lemma eval_nullary (n : ObjectTuple (Realization.project.totalMap.obj (Families.inputContext t))) :
    actOnObjects (Realization.project.totalMap.map (Families.operationArrow (asNullary (t := t) h)))
      n = name h := by
  funext i
  apply ObjectFamily.ext
  intro p

  let u (i : (asNullary (t := t) h).dom) := (t i).s p
  change (RegularOp.null u (.weightZero (x p))).pack.insert _ = x p
  rw [RegularOp.pack_null, RegularTangle.all_weightZero]
  rfl

lemma item (d : RealizationHypotheses G) (e : d.evaluator.LiftedObject (Families.inputContext t)) :
    d.evaluator.objectVal (d.evaluator.push e (Families.operationArrow (asNullary (t := t) h))) =
      mark G (name h) := by
  let n : ObjectTuple (Realization.project.totalMap.obj (Families.inputContext t)) :=
    fun i => Fin.elim0 i
  rw [d.evaluator.push_objectVal _ (Families.operationArrow_active _ (fun i => i.elim0)),
    show d.evaluator.objectVal e = mark G n from by
      let := (unique_obj (x := Realization.project.totalMap.obj (Families.inputContext t)) G
        (inferInstanceAs (IsEmpty (Fin 0)))).some
      exact Subsingleton.elim (α := (G.obj (Realization.project.totalMap.obj
              (Families.inputContext t))).Obj) _ _,
    ← eval_nullary h n]
  exact map_mark G (Realization.project.strictOnSlots.preservesSlots.active
      (Families.operationArrow_active _ (fun i => i.elim0))) n

variable {b : WeightedTangle.Boundary M}

abbrev nullaryOp (t' : ∀ i, Site (L i)) (z : DecoratedTangle b) :
    StationaryOp t' (.weightZero b ⟨z⟩) :=
  asNullary (P := Topology.Prism.unit) (DecoratedTanglePlot.const z)

lemma lit (z : DecoratedTangle b) (y : ∀ i, ClosedTerm X True (t' i)) :
    (nullaryOp t' z).join y = .weightZero X z :=
  shape (P := Topology.Prism.unit) (t := fun i => SiteFamily.const (t' i))
    (DecoratedTanglePlot.const z) Topology.Prism.unit.point y

lemma val (d : RealizationHypotheses G) (z : DecoratedTangle b)
    (e : d.evaluator.LiftedObject (inputContext t')) :
    d.evaluator.objectVal (d.evaluator.push e (nullaryOp t' z).arrow) =
      (actualInclusion G b).obj z :=
  item (P := Topology.Prism.unit) (DecoratedTanglePlot.const z) d e

lemma forgetWeight {Y : Labels} (a : ForgetfulLabels X Y) (z : DecoratedTangle b) :
    a.closedTerm (.weightZero X z) = .weightZero Y z := by
  rw [ClosedTerm.weightZero, a.of, RegularTangle.forgetWeights, RegularTangle.all_weightZero]

end NullaryTerms

namespace FiniteRealization

open NullaryTerms

variable (d : FiniteRealization G) {s : WeightedTangle.Boundary M} (x : DecoratedTangle s)

abbrev emptyChambers : Fin 0 → Manifold.Collars.CollaredPiece 2 := fun i => i.elim0

abbrev blankInputContext : ∀ i, Site (emptyChambers i) := fun i => i.elim0

def emptyEntry : d.evaluator.LiftedObject (inputContext blankInputContext) :=
  (Realization.enter d.evaluator blankInputContext (fun i => i.elim0)).choose

def nullaryIso :=
  d.evaluationLaw.opIso (nullaryOp blankInputContext x) (fun i => i.elim0) d.emptyEntry
    (fun i => i.elim0)

lemma isoFromTo_nullaryIso :
    IsoFromTo (d.nullaryIso x) ((actualInclusion G s).obj x) (d.underlying.eval
        (.weightZero _ x)) := by
  have w := d.evaluationLaw.isoFromTo (nullaryOp blankInputContext x)
    (x := fun i => i.elim0) (e := d.emptyEntry) (u := fun i => i.elim0)
    ⟨fun i => i.elim0, fun i => i.elim0⟩
  rw [val, lit] at w
  change IsoFromTo (d.nullaryIso x) ((actualInclusion G s).obj x)
    (d.evaluation.eval (d.forgetfulLabels.closedTerm (.weightZero _ x)))
  rw [NullaryTerms.forgetWeight d.forgetfulLabels x]
  exact w

lemma opIso_nullaryIso {L : Fin 0 → Manifold.Collars.CollaredPiece 2} {t : ∀ i, Site (L i)}
    (a : StationaryOp t (.weightZero s ⟨x⟩))
    (y : ∀ i, ClosedTerm d.labelFamily True (t i)) (h : a.join y = .weightZero _ x)
    (e : d.evaluator.LiftedObject (inputContext t)) (u : ∀ i, BundledGrassmannHom
        (categoryAt d.evaluator (t i))) :
    d.evaluationLaw.opIso a y e u = d.nullaryIso x := by
  obtain rfl : L = emptyChambers := funext (fun i => i.elim0)
  obtain rfl : t = blankInputContext := funext (fun i => i.elim0)

  obtain rfl : a = nullaryOp blankInputContext x := stationaryOpZeroExt (h.trans (lit ..).symm)
  obtain rfl : y = fun i => i.elim0 := funext (fun i => i.elim0)
  obtain rfl : u = fun i => i.elim0 := funext (fun i => i.elim0)
  exact uniformZero _ _ _ _ _ _

include d in
lemma buildsLeaf : Nonempty (ExtendedRealization G) := by
  obtain ⟨D, h⟩ := d.admitsExtension
  exact ⟨d, D, h, d.nullaryIso, d.isoFromTo_nullaryIso, d.opIso_nullaryIso⟩

end FiniteRealization

end

end OAI.Geometry.Skein.WeightedTangle.Realization

namespace OAI.Geometry.Skein.WeightedTangle.Realization

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false
set_option genInjectivity false

open Manifold.Gluing Set Function FramedFamily
open PhasedTangle hiding ordinaryUnary CompatibleAt

open OAI.CategoryTheory.DG _root_.CategoryTheory Category PortAction SpatialAlgebra
open OAI.CategoryTheory.DG.BarGluing OAI.CategoryTheory.DG.SimplicialCurvature
open OAI.CategoryTheory.DG.CoherentSections hiding Component

attribute [local instance] DGCat.relativeDK

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism}
  {F G H : GlobalDiagram .bare}

variable {s : Site M}

lemma IsoFromTo.recall {A : DGCat} {m n : BundledGrassmannHom A} {x y z : A.Obj}
    (p : IsoFromTo m x y) (q : IsoFromTo n x z) :
    m.compTotal ((inverseOrSelf m).compTotal n) = n := by
  rw [← BundledGrassmannHom.assoc (p.meet p.symm) (p.symm.meet q), p.invertible.partner.left_inv,
      p.src, ← q.src, BundledGrassmannHom.one_compTotal]

namespace ExtendedRealization

variable (d : ExtendedRealization G) (e : ExtendedRealization H)

abbrev certified :
    RestrictedMap d.unrestrictedTransport d.finiteTransport d.forgetfulLabels.termMap :=
  ⟨d.underlyingComparison, d.law⟩

variable {r : Bool} {g : SiteTransformation} (c : SystemMap r g.move d.evaluator e.evaluator)
  (v : LabelAction g d.labelFamily e.labelFamily)

lemma exists_transformation [ExtensionPrinciple.{1, 1}]
    (labels : ∀ {M : Manifold.Collars.CollaredPiece 2} {s : Site M} (b : d.labelFamily s),
        imageVal c b = v.label b) :
    ∃ m : EvaluationTransformation d.evaluationLaw e.evaluationLaw c v,
      ∀ {M : Manifold.Collars.CollaredPiece 2} {s : Site M} (b : d.labelFamily s),
      (mapOrOpposite c (d.labelIso.evalLabel b)).compTotal (m.mark (.atom _ b)) =
      e.labelIso.evalLabel (v.label b) := by
  have shine {M : Manifold.Collars.CollaredPiece 2} {s : Site M} (b : d.labelFamily s) :
      IsoFromTo (mapOrOpposite c (d.labelIso.evalLabel b)) (v.label b) (imageVal c (d.evaluation.eval (.atom _ b))) := by
    rw [← labels]
    exact (d.labelIso.isoFromTo b).mapOrOpposite c
  obtain ⟨m, w⟩ := ExtensionPrinciple.extend d.evaluationLaw e.evaluationLaw c v _
    (fun b => (shine b).symm.link (e.labelIso.isoFromTo (v.label b)))
  exact ⟨m, fun b => by rw [w]; exact (shine b).recall (e.labelIso.isoFromTo _)⟩

lemma exists_restrictedMap [ExtensionPrinciple.{1, 1}]
    (m : EvaluationTransformation d.evaluationLaw e.evaluationLaw c v) :
    ∃ R : RestrictedMap d.unrestrictedTransport (e.evaluation.chooseOppositeOp r e.finiteTransport)
      (d.forgetfulLabels.termMap.compose v.termMap),
      ∀ {M : Manifold.Collars.CollaredPiece 2} {s : Site M} {x y : ClosedTerm d.labelFamily True s}
        (z : GrassmannH (d.underlying.interpretation.complex x y)),
      CommSquare (imageHom c (d.evaluation.bundledHom (s := s.forgetWeights)
            (d.forgetfulLabels.closedTerm x) (d.forgetfulLabels.closedTerm y) z))
        (e.evaluation.chooseOppositeBundledHom r (v.closedTerm (d.forgetfulLabels.closedTerm x))
            (v.closedTerm (d.forgetfulLabels.closedTerm y))
          (GrassmannH.map (R.map (x := x) (y := y)) z))
        (chooseDirection r (m.mark (d.forgetfulLabels.closedTerm x))
            (m.mark (d.forgetfulLabels.closedTerm y)))
        (chooseDirection r (m.mark (d.forgetfulLabels.closedTerm y))
            (m.mark (d.forgetfulLabels.closedTerm x))) := by
  obtain ⟨V, j⟩ := m.has_conjugate
  let restricted :
      RestrictedMap d.finiteTransport (e.evaluation.chooseOppositeOp r e.finiteTransport)
        v.termMap :=
    ⟨V, ExtensionPrinciple.action d.fullyFaithfulFaces d.apt e.apt m V j⟩
  refine ⟨PullbackAction.set d.certified restricted, ?_⟩
  intro M s x y z
  exact j (d.law.preservesFiniteness x.hasFiniteFibers_false)
    (d.law.preservesFiniteness y.hasFiniteFibers_false) z

end ExtendedRealization

section

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

lemma mapBundled_eq {A : DGCat} {D : Cochain} {x x' y y' : A.Obj}
    {f : Morita.CohomologyMap D (A.bundled.homComplex x y)} {f' : Morita.CohomologyMap D
        (A.bundled.homComplex x' y')}
    (l : x = x') (r : y = y') (h : HEq f f') (z : GrassmannH D) :

    mapBundled f z = mapBundled f' z := by
  cases l; cases r; cases h
  rfl

lemma commSquare_congr {A : DGCat} {u u' v v' a b : BundledGrassmannHom A}
    (p : CommSquare u v a b) (top : u = u') (bot : v = v') :
    CommSquare u' v' a b :=
  top ▸ bot ▸ p

end

namespace MoritaRealization

variable (d : MoritaRealization G) (e : MoritaRealization H)

lemma canLine [ExtensionPrinciple.{1, 1}] (f : G ⟶ H)
    (c : SystemMap false SiteTransformation.id.move d.evaluator e.evaluator)
    (aligned : ∀ x, c.app x = f.app (Realization.project.totalMap.obj x)) :
    Nonempty (OrdinaryComparison d e f c) := by
  let v := (d.labels e.toRealizationHypotheses f).labelAction
  have align {M : Manifold.Collars.CollaredPiece 2} {s : Site M} (b : d.labelFamily s) :
      imageVal c b = v.label b :=
    congrArg (fun k => k.obj b) (aligned (oneSite s))
  obtain ⟨m, spark⟩ := d.exists_transformation e.toExtendedRealization c v align
  obtain ⟨R, w⟩ := d.exists_restrictedMap e.toExtendedRealization c v m
  have sq : d.forgetfulLabels.labelAction.compose v = v.compose e.forgetfulLabels.labelAction :=
    LabelAction.ext _ _ (fun _ => rfl)
  obtain ⟨q, t⟩ :=
    PullbackAction.lift_restrictedMap v.placementMap e.certified
      e.resolvedTangleUnderlyingComparison R
    (congrArg LabelAction.termMap sq.symm)
  have val {M : Manifold.Collars.CollaredPiece 2} {s : Site M}
      (x : ClosedTerm d.labelFamily True s) :
      e.evaluation.eval (v.closedTerm (d.forgetfulLabels.closedTerm x)) = e.underlying.eval (s := s) (v.closedTerm x) :=
    congrArg e.evaluation.eval (congrArg (fun z => z.closedTerm x) sq)
  refine ⟨aligned, m, spark, q.transportMap, ?_, ?_⟩

  · intro M s x
    have sh := m.isoFromTo (d.law.preservesFiniteness x.hasFiniteFibers_false)
    exact ⟨sh.src.trans (align (s := s.forgetWeights) _), sh.dst.trans (val x), sh.invertible⟩
  intro M s x y z
  exact commSquare_congr (w (x := x) (y := y) z)
    (congrArg ((d.underlying.bundledHom x y z).map ·) (aligned (oneSite s.forgetWeights)))
    (mapBundled_eq (val x) (val y) (t (x := x) (y := y)).symm z)

end MoritaRealization

structure ReflectionComparison (d : MoritaRealization G) (m : Mirror G)
    (c : SystemMap true (SiteTransformation.minus.compose .forgetWeights).move d.evaluator
        d.evaluator) where
  aligned (x : SiteContexts) : c.app x = m.component (Realization.project.totalMap.obj x)
  transformation : EvaluationTransformation d.evaluationLaw d.evaluationLaw c (d.reflectLabelAction m)
  onAtom {M : Manifold.Collars.CollaredPiece 2} {s : Site M} (b : d.labelFamily s) :
    (mapOrOpposite c (d.labelIso.evalLabel b)).compTotal (transformation.mark (.atom _ b)) =
      d.labelIso.evalLabel ((d.reflectLabelAction m).label b)
  transportMap : TransportMap d.theory.transport d.theory.transport.op (d.reflectLabelAction m).termMap
  comparisonIso {M : Manifold.Collars.CollaredPiece 2} {s : Site M} (x : ClosedTerm d.labelFamily True s) :
    IsoFromTo (transformation.mark (s := s.forgetWeights) (d.forgetfulLabels.closedTerm x))
      ((m.component (Realization.project.totalMap.obj (oneSite s))).obj (d.underlying.eval (s := s) x))
      (d.underlying.eval (s := s.minus.forgetWeights) ((d.reflectLabelAction m).closedTerm x))

  naturality {M : Manifold.Collars.CollaredPiece 2} {s : Site M} {x y : ClosedTerm d.labelFamily True s}
      (z : GrassmannH (d.underlying.interpretation.complex x y)) :
    CommSquare (orientArrow true ((d.underlying.bundledHom x y z).map (m.component (Realization.project.totalMap.obj (oneSite s)))))
      (d.underlying.bundledHom ((d.reflectLabelAction m).closedTerm y) ((d.reflectLabelAction m).closedTerm x)
        (GrassmannH.map (transportMap.map (x := x) (y := y)) z))
      (transformation.mark (s := s.forgetWeights) (d.forgetfulLabels.closedTerm y)) (transformation.mark (s := s.forgetWeights) (d.forgetfulLabels.closedTerm x))

lemma termMap_eq {X Y : Labels} {g j : SiteTransformation} {v : LabelAction g X Y}
    {w : LabelAction j X Y}
    (e : g = j) (h : HEq v w) : v.termMap = w.termMap := by
  cases e; cases h; rfl

lemma closedTerm_eq {X Y : Labels} {g j : SiteTransformation} {v : LabelAction g X Y}
    {w : LabelAction j X Y}
    (e : g = j) (h : HEq v w) (x : ClosedTerm X True s) :
    HEq (v.closedTerm x) (w.closedTerm x) := by
  cases e; cases h; rfl

namespace MoritaRealization

variable (d : MoritaRealization G) (b : Mirror G)
  (c : SystemMap true (SiteTransformation.minus.compose .forgetWeights).move d.evaluator
      d.evaluator)
  (aligned : ∀ x, c.app x = b.component (Realization.project.totalMap.obj x))

private lemma compose_assoc (a b c : SiteTransformation) :
    (a.compose b).compose c = a.compose (b.compose c) := rfl

private lemma forgetWeightsSwap :
    SiteTransformation.forgetWeights.compose (SiteTransformation.minus.compose .forgetWeights) =
      (SiteTransformation.minus.compose .forgetWeights).compose .forgetWeights := by
  refine SiteTransformation.forgetWeights_minus_forgetWeights.trans ?_
  exact ((compose_assoc ..).trans (congrArg (SiteTransformation.minus.compose ·)
        SiteTransformation.forgetWeights_forgetWeights)).symm

include aligned in
lemma canReflectionComparison [ExtensionPrinciple.{1, 1}] :
    Nonempty (ReflectionComparison d b c) := by
  let v := d.reflectLabelAction b
  have align {M : Manifold.Collars.CollaredPiece 2} {s : Site M} (x : d.labelFamily s) :
      imageVal c x = v.label x :=
    congrArg (fun k => k.obj x) (aligned (oneSite s))
  obtain ⟨m, spark⟩ := d.exists_transformation d.toExtendedRealization c v align
  obtain ⟨R, w⟩ := d.exists_restrictedMap d.toExtendedRealization c v m
  have sq :
      HEq (d.forgetfulLabels.labelAction.compose v) (v.compose d.forgetfulLabels.labelAction) :=
    LabelAction.hext _ _ forgetWeightsSwap (fun _ => HEq.rfl)
  have pe := termMap_eq forgetWeightsSwap sq
  obtain ⟨q, t⟩ :=
    PullbackAction.lift_restrictedMap v.placementMap d.certified.op (fun _ _ => bijective_id) R
      pe.symm
  have val {M : Manifold.Collars.CollaredPiece 2} {s : Site M}
      (x : ClosedTerm d.labelFamily True s) :
      d.evaluation.eval (v.closedTerm (d.forgetfulLabels.closedTerm x)) =
        d.underlying.eval (s := s.minus.forgetWeights) (v.closedTerm x) :=
    congrArg d.evaluation.eval (eq_of_heq (closedTerm_eq forgetWeightsSwap sq x))
  refine ⟨aligned, m, spark, q.transportMap, ?_, ?_⟩
  · intro M s x
    have sh := m.isoFromTo (d.law.preservesFiniteness x.hasFiniteFibers_false)
    exact ⟨sh.src.trans (align (s := s.forgetWeights) _), sh.dst.trans (val x), sh.invertible⟩
  intro M s x y z
  exact commSquare_congr (w (x := x) (y := y) z)
    (congrArg (fun k => orientArrow true ((d.underlying.bundledHom x y z).map k)) (aligned (oneSite s.forgetWeights)))
    (mapBundled_eq (val y) (val x) (t (x := x) (y := y)).symm z)

end MoritaRealization

open FiniteRealization

namespace ReflectionComparison

variable {d : MoritaRealization G} {b : Mirror G}
  {c : SystemMap true (SiteTransformation.minus.compose .forgetWeights).move d.evaluator
      d.evaluator}
  (j : ReflectionComparison d b c)
  {s : WeightedTangle.Boundary M}

lemma recoils (d : MoritaRealization G) (b : Mirror G) (x : DecoratedTangle s) :
    (d.reflectLabelAction b).closedTerm (.weightZero _ x) = .weightZero _ x.opposite := by
  have aux {s t : Site M.neg} {x : ClosedTerm d.labelFamily True s}
      {y : ClosedTerm d.labelFamily True t}
      (e : s = t) (w : HEq x y) : HEq (d.forgetfulLabels.closedTerm x) (d.forgetfulLabels.closedTerm y) := by
    cases e; cases w; rfl
  have h := aux (Site.minus_weightZero ..) ((d.reflect b).weightZero (g := True) x)
  exact (eq_of_heq h).trans (NullaryTerms.forgetWeight d.forgetfulLabels x.opposite)

/-- `EvaluationTransformation` glues the β comparison at the reflection of an actual. -/
lemma fuse (x : DecoratedTangle s) :
    (orientIso true ((d.β x).map (b.component (singleton (vertex s))))).compTotal
      (j.transformation.mark (d.forgetfulLabels.closedTerm (.weightZero _ x))) =
        d.β x.opposite := by
  let A := NullaryTerms.nullaryOp blankInputContext x
  let y : ∀ i, ClosedTerm d.labelFamily True (blankInputContext i) := fun i => i.elim0
  let u : ∀ i, BundledGrassmannHom (categoryAt d.evaluator (blankInputContext i)) :=
    fun i => i.elim0
  have h : A.join y = .weightZero _ x := NullaryTerms.lit ..
  have p : d.evaluation.Up True y d.emptyEntry u := ⟨fun i => i.elim0, fun i => i.elim0⟩
  have e := j.transformation.opIso A p
  rw [d.opIso_β x A y h, h] at e

  rw [NullaryTerms.forgetWeight]
  refine Eq.trans ?_ (e.trans (d.opIso_β x.opposite _ _ ?_ _ _))
  · exact congrArg (fun k => (orientIso true ((d.β x).map k)).compTotal
        (j.transformation.mark (.weightZero _ x)))
      (j.aligned (oneSite (.weightZero s ⟨x⟩))).symm
  · rw [← (d.reflectLabelAction b).closedTerm_join, h, recoils d b]

variable (σ : IsLocal F) (u : F ⟶ G) (w : ∀ x, DGCat.MoritaEquivalence (u.app x))
  (m : Mirror F) (k : m.Intertwines b u) {x y : DecoratedTangle s}

include k in
lemma mirror_square :
    (inducedFunctor u s ≫ actualInclusion G s) ≫ b.component (singleton (vertex s)) =
      m.flip s ≫ DGCat.opp.map (inducedFunctor u s.opposite ≫ actualInclusion G s.opposite) :=
  calc
    _ = inducedFunctor u s ≫ b.flip s ≫ DGCat.opp.map (actualInclusion G s.opposite) :=
      (assoc ..).trans (congrArg (inducedFunctor u s ≫ ·) (flip_actualInclusion b s).symm)
    _ = _ := by
      rw [inducedFunctor_flip_assoc m b u k, DGCat.opp.map_comp]

include k in
lemma mirror_run (z : BundledGrassmannHom (actual F s).toCategory) :
    orientArrow true ((z.map (inducedFunctor u s ≫ actualInclusion G s)).map
        (b.component (singleton (vertex s)))) =
      (orientArrow true (z.map (m.flip s))).map (inducedFunctor u s.opposite ≫
          actualInclusion G s.opposite) := by
  rw [← BundledGrassmannHom.map_comp, mirror_square u m k, BundledGrassmannHom.map_comp]
  exact orientArrow_map ..

private lemma enhancedComparison {A : DGCat} {u v v' a b c d : BundledGrassmannHom A}
    (p : CommSquare u v a b) (q : CommSquare v v' c d)
    {w x y z : BundledGrassmannHom A} (r : CommSquare w x y z)
    (l : a.compTotal c = y) (right : b.compTotal d = z)
    (top : u = w) (bright : Invertible y) :
    v' = x := by
  have s := p.stack q
  rw [l, right, top] at s
  exact s.unique_bottom r bright

include k in
lemma denseEmbedding_reflection_naturality (z : GrassmannH ((actual F s).homComplex x y)) :
    d.underlying.bundledHom ((d.reflectLabelAction b).closedTerm (.weightZero _ y))
      ((d.reflectLabelAction b).closedTerm (.weightZero _ x))
      (GrassmannH.map (j.transportMap.map (x := .weightZero _ x) (y := .weightZero _ y))
        (GrassmannH.map ((d.denseEmbedding σ u w).toBareEmbedding.map (x := x) (y := y)) z)) =
      d.underlying.bundledHom (.weightZero _ y.opposite) (.weightZero _ x.opposite)
        (GrassmannH.map ((d.denseEmbedding σ u w).toBareEmbedding.map (x := y.opposite)
              (y := x.opposite))
          (GrassmannH.map ((mirrorFlip σ m).map (x:=x) (y:=y)) z)) := by
  let ray := b.component (singleton (vertex s))
  have a := ((d.naturality σ u w (x := x) (y := y) z).pushforward ray).transpose
  refine enhancedComparison (a.orient (r := true)
      ((d.isoFromTo_β x).invertible.pushforward ray) ((d.isoFromTo_β y).invertible.pushforward ray)).transpose
    (j.naturality (x := .weightZero _ x) (y := .weightZero _ y) _)
    (d.naturality σ u w (x := y.opposite) (y := x.opposite)
      (GrassmannH.map ((mirrorFlip σ m).map (x := x) (y := y)) z))
    (j.fuse y) (j.fuse x) ?_ (d.isoFromTo_β _).invertible
  exact mirror_run u m k (BundledGrassmannHom.put (A := (actual F s).toCategory) (x := x)
      (y := y) z)

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

private lemma matchLine {S : SectionSystem SiteContexts} {X : Labels} {s : Site M}
    (E : TermEvaluation S X)
    {K : Cochain} {x y x' y' : ClosedTerm X True s}
    (l : x = x') (r : y = y')
    (f : Morita.CohomologyMap K (E.interpretation.complex x y)) (g : Morita.CohomologyMap K
        (E.interpretation.complex x' y'))
    (h : ∀ z, E.bundledHom x y (GrassmannH.map f z) = E.bundledHom x' y' (GrassmannH.map g z))
    (t) :
    E.interpretation.arrow x y (f t) = E.interpretation.arrow x' y' (g t) := by
  cases l; cases r
  have eq := GrassmannH.map_faithful (fun z => BundledGrassmannHom.put_injective (h z))
  rw [eq]

def oppositeEquivalence : OppositeEquivalence d b c where
  aligned := j.aligned
  transformation := j.transformation
  onAtom := j.onAtom
  transportMap := j.transportMap
  comparisonIso := j.comparisonIso
  naturality := j.naturality
  agreesOnBare σ u w m k M s x y t := by
    apply heq_of_eq
    refine matchLine d.underlying (recoils d b y) (recoils d b x)
      ((j.transportMap.map (x := .weightZero _ x) (y := .weightZero _ y)).comp ((d.denseEmbedding σ u w).toBareEmbedding.map (x := x) (y := y)))
      (((d.denseEmbedding σ u w).toBareEmbedding.map (x := y.opposite) (y := x.opposite)).comp
        ((mirrorFlip σ m).map (x := x) (y := y))) ?_ t
    intro z
    rw [GrassmannH.map_comp, GrassmannH.map_comp]
    exact j.denseEmbedding_reflection_naturality σ u w m k z

end ReflectionComparison

end

end OAI.Geometry.Skein.WeightedTangle.Realization

namespace OAI.Geometry.Skein.WeightedTangle.Realization.Twisting

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false

open Manifold.Gluing Set Function FramedFamily
open PhasedTangle hiding CompatibleAt ordinaryUnary

open _root_.CategoryTheory OAI.CategoryTheory.DG
open OAI.CategoryTheory.DG.BarGluing
open OAI.CategoryTheory.DG.CoherentSections hiding Component

universe w w' w''
variable {P Q : Topology.Prism} {M N : Manifold.Collars.CollaredPiece 2} {s : Site M}
    {n : ℕ} {L : Fin n → Manifold.Collars.CollaredPiece 2} {t : ∀ i, Site (L i)}

open Category OAI.CategoryTheory.DG.SimplicialCurvature OAI.CategoryTheory.BigradedDG.Curved
  SpatialAlgebra
attribute [local instance] DGCat.relativeDK
variable {G H : GlobalDiagram .bare} {d : MoritaRealization G} {e : MoritaRealization H}

open SiteFunctors OAI.CategoryTheory.DG.SimplicialCurvature.Resolution TwistMaps

lemma doubled_project : doubled.move ⋙ project.totalMap = project.totalMap := by
  unfold doubled
  rw [SiteTransformation.forgetWeights_forgetWeights, SiteTransformation.forgetWeights_project]

def forgetMap (G : GlobalDiagram .bare) :
    base.obj G ⟶ (siteFunctor doubled).pullObj (base.obj G) :=
  castTrans (𝟙 (base.obj G)) rfl
    (pull_same ((siteFunctor doubled).comp forgetSites) forgetSites doubled_project G)
    (fun _ => 𝟙 _) (fun _ => .rfl)

def liftedForgetMap (d : MoritaRealization G) :
    SystemMapOn false doubled.move d.evaluator d.evaluator (fun _ => 𝟙 _) :=
  SystemMapOn.atApp
    (sectionMapOf d.fuel d.fuel doubled.sub.strictOnSlots.preservesSlots (forgetMap G))
    (fun _ => rfl)

lemma respectsCuts_liftedForgetMap (d : MoritaRealization G) :
    PreservesSplitting (liftedForgetMap d).systemMap := by
  unfold liftedForgetMap; rw [SystemMapOn.systemMap_atApp]
  exact preservesSplitting_sectionMapOf _ _ _ _

structure PotentialData (G : GlobalDiagram .bare) where
  realization : MoritaRealization G
  potentialModel : Resolution (base.obj G)
  validPotential : potentialModel.SegalResolution
  trivialWithoutPorts : PotentialConditions.TrivialWithoutPorts potentialModel

namespace PotentialData

variable (p : PotentialData G) (q : PotentialData H)

abbrev twistDiagram : TwistedSystem p.realization.evaluator := p.validPotential.twistedSystem

lemma face_dk (s : SiteFamily P) (x : P) :
    DGCat.DKEquivalence (face p.twistDiagram.baseSystem s x) := by
  refine p.validPotential.dk_activeMap (Families.active_here (fun _ : Fin 1 => s) x) ?_
  change DGCat.DKEquivalence (face p.realization.evaluator s x)
  rw [projectFace]
  exact p.realization.stepEquivalences _ _

abbrev twistData : TwistData p.realization where
  twistDiagram := p.twistDiagram
  validTwist := p.validPotential.compatible
  trivialWithoutPorts h := p.validPotential.curvatureZero (p.trivialWithoutPorts _ h).1
  split c i j := p.validPotential.split c (p.trivialWithoutPorts _ i).2 (p.trivialWithoutPorts _ j).2
  faces := p.realization.fullyFaithfulFaces
  ambientFaces s x := (p.face_dk s x).1
  twistedFaces s x := (twist_dk (f := p.twistDiagram.activeMap (Families.active_here (fun _ : Fin 1 => s) x)) (p.face_dk s x) false).1
  forgetWeightsOn := liftedForgetMap p.realization
  respectsCuts := respectsCuts_liftedForgetMap p.realization

abbrev forgetOpposite : SiteTransformation := SiteTransformation.minus.compose .forgetWeights

lemma forgetOpposite_project : forgetOpposite.move ⋙ project.totalMap =
    project.totalMap ⋙ minus .bare := by
  unfold forgetOpposite
  rw [SiteTransformation.move_then, Functor.assoc, SiteTransformation.forgetWeights_project,
      SiteTransformation.minus_project]

def forgetReflection (m : Mirror G) :
    base.obj G ⟶ SplitDiagram.postObj DGCat.opp ((siteFunctor forgetOpposite).pullObj
        (base.obj G)) :=
  castTrans (base.map m.hom) rfl
    (post_pull_same ((siteFunctor forgetOpposite).comp forgetSites)
      (forgetSites.comp (reversal .bare).preservesCuts) forgetOpposite_project G DGCat.opp)
    (fun x => m.component (project.totalMap.obj x)) (fun _ => .rfl)

def reflectionMap (m : Mirror G) :
    SystemMap true forgetOpposite.move p.realization.evaluator p.realization.evaluator :=
  sectionMap p.realization.fuel p.realization.fuel forgetOpposite.sub.strictOnSlots.preservesSlots
    (forgetReflection m)

lemma respectsCuts_reflectionMap (m : Mirror G) : PreservesSplitting (p.reflectionMap m) :=
  preservesSplitting_sectionMap _ _ _ _

def liftedReflection [RealizationPrinciple] (m : Mirror G) :
    OppositeEquivalence p.realization m (p.reflectionMap m) :=
  Classical.choice (RealizationPrinciple.oppositeEquivalence _ _ _ (fun _ => rfl))

section
variable [RealizationPrinciple] [TwistRealizationPrinciple] (a : ArcTheory p.twistData)

def reflectionLift (m : Mirror G) (gears : ReflectionAndScaling m p.potentialModel) :
    ReflectionLift a.toLocalizedEvaluation m :=
  let s := gears.1.1
  a.reflectionLift m
    (s.systemMap SiteTransformation.minus.sub.strictOnSlots.preservesSlots
        (r := true) TwistComparison.oppositeRealization p.validPotential p.validPotential)
    (s.preservesSplitting SiteTransformation.minus.sub.strictOnSlots.preservesSlots
        (r := true) TwistComparison.oppositeRealization p.validPotential p.validPotential)
    (fun x => congrArg (fun f => SplitDiagram.Hom.app f x) gears.1.2)
    (p.liftedReflection m) (p.respectsCuts_reflectionMap m)

def rescalingLift {m : Mirror G} (gears : ReflectionAndScaling m p.potentialModel) (k : ℝ)
    (h : 0 < k) :
    RescalingLift a.toLocalizedEvaluation k h (turn k h) :=
  let s := (gears.2 k h).1
  let g := SiteTransformation.reweighting (Reweighting.scale k h)
  a.rescalingLift
    (s.systemMap g.sub.strictOnSlots.preservesSlots (r := false)
        (TwistComparison.scaleRealization _) p.validPotential p.validPotential)
    (s.preservesSplitting g.sub.strictOnSlots.preservesSlots (r := false)
        (TwistComparison.scaleRealization _) p.validPotential p.validPotential)
    (fun x => congrArg (fun f => SplitDiagram.Hom.app f x) (gears.2 k h).2)

end

lemma turn_val (k : ℝ) (h : 0 < k) : (turn k h : ℂ) = (k : ℂ)⁻¹ := by
  unfold turn
  rw [Units.val_inv_eq_inv_val]; rfl

def twistedMap (f : p.potentialModel.Map q.potentialModel) : TwistedMap p.twistData q.twistData :=
  f.systemMap p.validPotential q.validPotential

set_option maxHeartbeats 50000

def inducedMap [TwistRealizationPrinciple] [RealizationPrinciple] (a : ArcTheory p.twistData)
    (b : ArcTheory q.twistData)
    (u : G ⟶ H) (f : p.potentialModel.Map q.potentialModel) (e : f.base = base.map u) :
    InducedMap a.toEvaluationLift b.toEvaluationLift u (p.twistedMap q f) :=
  a.inducedMap b u (p.twistedMap q f)
    (Classical.choice (RealizationPrinciple.ordinaryComparison p.realization q.realization u
          (p.twistedMap q f).sourceMap
      (fun x => congrArg (fun g => SplitDiagram.Hom.app g x) e)))
    (f.preservesSplitting p.validPotential q.validPotential)

lemma splitsMap (f : p.potentialModel.Map q.potentialModel)
    (g : q.potentialModel.Map p.potentialModel)
    (e : f.comp g = .id p.potentialModel) : SplitsMap (p.twistedMap q f) (q.twistedMap p g) := by
  constructor
  · exact ((f.sections_comp g p.validPotential q.validPotential p.validPotential).symm.trans
      (congrArg (fun h : p.potentialModel.Map p.potentialModel => (h.systemMap p.validPotential p.validPotential).sourceMap) e)).trans (Map.sections_id p.validPotential)
  · exact ((f.twistMap_comp g p.validPotential q.validPotential p.validPotential).symm.trans
      (congrArg (fun h : p.potentialModel.Map p.potentialModel => (h.systemMap p.validPotential p.validPotential).twistMap) e)).trans (Map.twistMap_id p.validPotential)

lemma underlying_comp (f : p.potentialModel.Map p.potentialModel)
    (g h : p.potentialModel.Map q.potentialModel) (e : f.comp g = h) :
    (p.twistedMap p f).sourceMap.comp (p.twistedMap q g).sourceMap =
      (p.twistedMap q h).sourceMap := by
  subst h; exact (f.sections_comp g p.validPotential p.validPotential q.validPotential).symm

lemma t_comp (f : p.potentialModel.Map p.potentialModel)
    (g h : p.potentialModel.Map q.potentialModel) (e : f.comp g = h) :
    (p.twistedMap p f).twistMap.comp (p.twistedMap q g).twistMap = (p.twistedMap q h).twistMap := by
  subst h; exact (f.twistMap_comp g p.validPotential p.validPotential q.validPotential).symm

end PotentialData

open OAI.CategoryTheory.WeightedDiagram
variable {Y : WeightIndex ⥤ GlobalDiagram .bare}

structure WeightedDiagram (Y : WeightIndex ⥤ GlobalDiagram .bare) where
  d (i : WeightIndex) : MoritaRealization (Y.obj i)
  potentialDiagram : PotentialDiagram (Y ⋙ base)
  validPotential (i : WeightIndex) : (potentialDiagram.at' i).SegalResolution
  trivialWithoutPorts (i : WeightIndex) : PotentialConditions.TrivialWithoutPorts (potentialDiagram.at' i)

namespace WeightedDiagram

variable (p : WeightedDiagram Y)

abbrev potentialData (i : WeightIndex) : PotentialData (Y.obj i) :=
  ⟨p.d i, p.potentialDiagram.at' i, p.validPotential i, p.trivialWithoutPorts i⟩

abbrev twistData (i : WeightIndex) : TwistData (p.d i) := (p.potentialData i).twistData

abbrev twistedMap {i j} (u : i ⟶ j) : TwistedMap (p.twistData i) (p.twistData j) :=
  (p.potentialData i).twistedMap (p.potentialData j) (p.potentialDiagram.termFamily u)

abbrev collisionMap : Bool → (WeightIndex.weighted ⟶ WeightIndex.base)
  | false => WeightIndex.project ≫ WeightIndex.forget
  | true => WeightIndex.forget

lemma splitsMap (b : Bool) :
    SplitsMap (p.twistedMap WeightIndex.includeZero) (p.twistedMap (collisionMap b)) :=
  (p.potentialData _).splitsMap (p.potentialData _) _ _ <|
    (p.potentialDiagram.termFamily_comp WeightIndex.includeZero (collisionMap b)).symm.trans (by
      cases b <;> exact p.potentialDiagram.termFamily_id .base)

variable [TwistRealizationPrinciple] [RealizationPrinciple] (a : ∀ i, ArcTheory (p.twistData i))

abbrev inducedMap {i j} (u : i ⟶ j) :
    InducedMap (a i).toEvaluationLift (a j).toEvaluationLift (Y.map u) (p.twistedMap u) :=
  (p.potentialData i).inducedMap (p.potentialData j) (a i) (a j) _ _ rfl

def retractionLift (t : PureWeights (Y.map WeightIndex.includeZero) (Y.map WeightIndex.forget)
      (Y.map WeightIndex.project)) :
    RetractionLift (a .base) (a .weighted) :=
  ⟨_, fun i => Y.map (collisionMap i), _, WeightIndex.map_includeZero_forget Y, t, _,
      fun b => p.twistedMap (collisionMap b), _,
    p.inducedMap a WeightIndex.includeZero, fun b => p.inducedMap a (collisionMap b),
      p.inducedMap a WeightIndex.project, p.splitsMap,
    (p.potentialData _).underlying_comp (p.potentialData _) _ _ _
      (p.potentialDiagram.termFamily_comp _ _).symm,
    (p.potentialData _).t_comp (p.potentialData _) _ _ _ (p.potentialDiagram.termFamily_comp _ _).symm⟩

end WeightedDiagram

end

end OAI.Geometry.Skein.WeightedTangle.Realization.Twisting
