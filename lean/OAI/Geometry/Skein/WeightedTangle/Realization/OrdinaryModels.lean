import OAI.CategoryTheory.DG.SimplicialCurvature.TwistedSystem
import OAI.CategoryTheory.WeightedDiagram.IndexCategory
import OAI.Geometry.Skein.WeightedTangle.BareReflection
import OAI.Geometry.Skein.WeightedTangle.PortAction.DotAction
import OAI.Geometry.Skein.WeightedTangle.Realization.InputLayouts
import OAI.Geometry.Skein.WeightedTangle.Realization.Transformations
import OAI.Geometry.Skein.WeightedTangle.SiteTransformations

/-!
Finite and unrestricted realizations assign graded objects to terms. Comparisons of ordinary
realizations preserve the weight grading.
-/

namespace OAI.Geometry.Skein.WeightedTangle.Realization

open scoped OAI.CategoryTheory.BigradedDG.Morita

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

structure RealizationHypotheses (G : GlobalDiagram .bare) : Prop where
  completeSegal : CategoryTheory.WeightedDiagram.CompleteSegal G
  stepEquivalences : PrismLocal G

namespace RealizationHypotheses

variable (d : RealizationHypotheses G) (e : RealizationHypotheses H)

abbrev sitePresheaf (G : GlobalDiagram .bare) : SplitDiagram SiteContexts DGCat :=
  Realization.project.strictOnSlots.preservesSlots.toPreservesCuts.pullObj G

include d in
lemma fuel : SegalCondition (sitePresheaf G) :=
  d.completeSegal.segal.pull _

abbrev evaluator := SimplicialCurvature.sections d.fuel

abbrev labelFamily : Labels := fun s => (categoryAt d.evaluator s).Obj

abbrev identity : LabelAssignment d.evaluator d.labelFamily where
  admitLabel x := x

abbrev forgetfulLabels : ForgetfulLabels d.labelFamily d.labelFamily where
  labelAtSite _ x := x

abbrev labels (f : G ⟶ H) : LabelMap d.labelFamily e.labelFamily where
  send := fun { _ s } => (f.app (Realization.project.totalMap.obj (oneSite s))).obj

abbrev reflect (m : Mirror G) : OppositeLabels d.labelFamily d.labelFamily where
  send := fun { _ s } => (m.component (Realization.project.totalMap.obj (oneSite s))).obj

abbrev reflectLabelAction (m : Mirror G) :
    LabelAction (SiteTransformation.minus.compose .forgetWeights) d.labelFamily d.labelFamily :=
  (d.reflect m).labelAction.compose d.forgetfulLabels.labelAction

end RealizationHypotheses

structure FiniteRealization (G : GlobalDiagram .bare) extends RealizationHypotheses G where
  evaluation : TermEvaluation toRealizationHypotheses.evaluator toRealizationHypotheses.labelFamily
  evaluationLaw : OperationEvaluation evaluation True
  labelIso : LabelCompatibility toRealizationHypotheses.identity evaluation
  finiteTransport : RestrictedTransport evaluation.interpretation True
  apt : evaluationLaw.Apt finiteTransport

namespace FiniteRealization

variable (d : FiniteRealization G)

abbrev underlying : TermEvaluation d.evaluator d.labelFamily where
  eval {_ s} x := d.evaluation.eval (s := s.forgetWeights) (d.forgetfulLabels.closedTerm x)

abbrev underlyingComparison :
    RestrictedHomMap d.underlying.interpretation d.evaluation.interpretation
      d.forgetfulLabels.termMap False where
  map := .id _
  map_one _ _ := rfl
  map_mul _ _ _ _ _ := rfl

end FiniteRealization

structure ExtendedRealization (G : GlobalDiagram .bare) extends FiniteRealization G where
  unrestrictedTransport : RestrictedTransport toFiniteRealization.underlying.interpretation False
  law : PreservesRestrictedTransport toFiniteRealization.underlyingComparison unrestrictedTransport finiteTransport
  β {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Boundary M} (x : DecoratedTangle s) : BundledGrassmannHom (G.obj (singleton (vertex s)))
  isoFromTo_β {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Boundary M} (x : DecoratedTangle s) :
    IsoFromTo (β x) ((actualInclusion G s).obj x) (toFiniteRealization.underlying.eval (.weightZero _ x))

  opIso_β {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Boundary M} (x : DecoratedTangle s)
    {L : Fin 0 → Manifold.Collars.CollaredPiece 2} {t : ∀ i, Site (L i)}
    (a : StationaryOp t (.weightZero s ⟨x⟩))
    (y : ∀ i, ClosedTerm toFiniteRealization.labelFamily True (t i))
    (h : a.join y = .weightZero _ x)
    (e : toFiniteRealization.evaluator.LiftedObject (inputContext t))
    (u : ∀ i, BundledGrassmannHom (categoryAt toFiniteRealization.evaluator (t i))) :
    evaluationLaw.opIso a y e u = β x

structure OrdinaryRealization (G : GlobalDiagram .bare) extends ExtendedRealization G where
  labelSurjective : LabelSurjective toExtendedRealization.underlying.interpretation
  unary {M N : Manifold.Collars.CollaredPiece 2} {s : Site M} {t : Site N}
    (A : Context toExtendedRealization.labelFamily True t s) : UnaryFunctor unrestrictedTransport.functorialAction A
  binary {M : Manifold.Collars.CollaredPiece 2} {s : Site M} {K : Bool → Manifold.Collars.CollaredPiece 2}
    {t : ∀ i, Site (K i)} (A : Term toExtendedRealization.labelFamily True t s) :
    BinaryFunctor unrestrictedTransport.functorialAction A

namespace OrdinaryRealization

variable (d : OrdinaryRealization G)

abbrev theory : OrdinaryTheory where
  labels := d.labelFamily
  interpretation := d.underlying.interpretation
  action := d.unrestrictedTransport.functorialAction
  transport := d.unrestrictedTransport.transport
  complete s := d.completeSegal.completeAtUnary (x := Realization.project.totalMap.obj (oneSite s)) (show Nat.card (Fin 1) = 1 by simp)
  labelSurjective := d.labelSurjective
  unary := d.unary
  binary := d.binary

end OrdinaryRealization

structure MoritaRealization (G : GlobalDiagram .bare) extends OrdinaryRealization G where
  denseEmbedding {F : GlobalDiagram .bare} (σ : IsLocal F) (u : F ⟶ G)
    (w : ∀ x, DGCat.MoritaEquivalence (u.app x)) :
    DenseEmbedding (bareTheory σ) toOrdinaryRealization.theory

  naturality {F : GlobalDiagram .bare} (σ : IsLocal F) (u : F ⟶ G) (w : ∀ x, DGCat.MoritaEquivalence (u.app x))
    {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Boundary M} {x y : DecoratedTangle s} (z : GrassmannH ((actual F s).homComplex x y)) :
    CommSquare ((BundledGrassmannHom.put (A := (actual F s).toCategory) (x := x) (y := y) z).map
        (inducedFunctor u s ≫ actualInclusion G s))
      (toOrdinaryRealization.underlying.bundledHom (.weightZero _ x) (.weightZero _ y)
        (GrassmannH.map ((denseEmbedding σ u w).toBareEmbedding.map (x := x) (y := y)) z))
      (β x) (β y)

/-- Change over a diagram arrow. -/
structure OrdinaryComparison (d : MoritaRealization G) (e : MoritaRealization H) (f : G ⟶ H)
    (c : SystemMap false SiteTransformation.id.move d.evaluator e.evaluator) where
  aligned (x : SiteContexts) : c.app x = f.app (Realization.project.totalMap.obj x)
  transformation : EvaluationTransformation d.evaluationLaw e.evaluationLaw c (d.labels e.toRealizationHypotheses f).labelAction
  onAtom {M : Manifold.Collars.CollaredPiece 2} {s : Site M} (b : d.labelFamily s) :
    (mapOrOpposite c (d.labelIso.evalLabel b)).compTotal (transformation.mark (.atom _ b)) =
      e.labelIso.evalLabel ((d.labels e.toRealizationHypotheses f).send b)
  transportMap : TransportMap d.theory.transport e.theory.transport ((d.labels e.toRealizationHypotheses f).relabel True)

  comparisonIso {M : Manifold.Collars.CollaredPiece 2} {s : Site M} (x : ClosedTerm d.labelFamily True s) :
    IsoFromTo (transformation.mark (s := s.forgetWeights) (d.forgetfulLabels.closedTerm x))
      ((f.app (Realization.project.totalMap.obj (oneSite s))).obj (d.underlying.eval (s := s) x))
      (e.underlying.eval (s := s) ((d.labels e.toRealizationHypotheses f).apply x))
  naturality {M : Manifold.Collars.CollaredPiece 2} {s : Site M} {x y : ClosedTerm d.labelFamily True s}
      (z : GrassmannH (d.underlying.interpretation.complex x y)) :
    CommSquare ((d.underlying.bundledHom x y z).map (f.app (Realization.project.totalMap.obj (oneSite s))))
      (e.underlying.bundledHom _ _ (GrassmannH.map (transportMap.map (x := x) (y := y)) z))
      (transformation.mark (s := s.forgetWeights) (d.forgetfulLabels.closedTerm x)) (transformation.mark (s := s.forgetWeights) (d.forgetfulLabels.closedTerm y))

structure OppositeEquivalence (d : MoritaRealization G) (m : Mirror G)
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
  agreesOnBare {F : GlobalDiagram .bare} (σ : IsLocal F) (u : F ⟶ G) (w : ∀ x, DGCat.MoritaEquivalence (u.app x))
      (b : Mirror F) (h : b.Intertwines m u)
      {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Boundary M} {x y : DecoratedTangle s} (t : (actual F s).cohomHom x y) :
    HEq ((transportMap.mapArrow ((d.denseEmbedding σ u w).toBareEmbedding.mapArrow (x := x) (y := y) t)).unop)
      ((d.denseEmbedding σ u w).toBareEmbedding.mapArrow (x := y.opposite) (y := x.opposite)
        ((mirrorFlip σ b).map (x := x) (y := y) t))

class RealizationPrinciple : Prop where
  moritaRealization (G : GlobalDiagram .bare) : CategoryTheory.WeightedDiagram.CompleteSegal G → PrismLocal G → Nonempty (MoritaRealization G)
  ordinaryComparison {G H : GlobalDiagram .bare} (d : MoritaRealization G) (e : MoritaRealization H) (f : G ⟶ H)
      (c : SystemMap false SiteTransformation.id.move d.evaluator e.evaluator)
    (_aligned : ∀ x, SystemMap.app c x = f.app (Realization.project.totalMap.obj x)) :
    Nonempty (OrdinaryComparison d e f c)
  oppositeEquivalence {G : GlobalDiagram .bare} (d : MoritaRealization G) (m : Mirror G)
      (c : SystemMap true (SiteTransformation.minus.compose .forgetWeights).move d.evaluator d.evaluator)
    (_aligned : ∀ x, SystemMap.app c x = m.component (Realization.project.totalMap.obj x)) :
    Nonempty (OppositeEquivalence d m c)

section
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
variable {A : DGCat} {x x' y y' : A.Obj} {m n : BundledGrassmannHom A}
variable {D : Cochain}

abbrev mapBundled (f : Morita.CohomologyMap D ((Morita.IndexedCategory.ofCategory A).homComplex x
        y)) (z : GrassmannH D) :
    BundledGrassmannHom A :=
  BundledGrassmannHom.put (x := x) (y := y) (GrassmannH.map f z)

lemma square_iff_natural (left : IsoFromTo m x x') (right : IsoFromTo n y y')
    (f : Morita.CohomologyMap D ((Morita.IndexedCategory.ofCategory A).homComplex x y))
      (g : Morita.CohomologyMap D ((Morita.IndexedCategory.ofCategory A).homComplex x' y')) :
    (∀ z, CommSquare (mapBundled f z) (mapBundled g z) m n) ↔
      ∀ u, g u ⋄ left.val = right.val ⋄ f u := by
  let B := Morita.IndexedCategory.ofCategory A
  let l : Morita.CohomologyMap _ (B.homComplex x y') :=
    (Morita.CohomologyMap.atRight (B.compPair x x' y') left.gr).comp g
  let r : Morita.CohomologyMap _ (B.homComplex x y') :=
    (Morita.CohomologyMap.atLeft (B.compPair x y y') right.gr).comp f
  have iff (z) :
      m.compTotal (mapBundled g z) = (mapBundled f z).compTotal n ↔ GrassmannH.map l z =
        GrassmannH.map r z := by
    rw [← left.plain_val, ← right.plain_val]
    unfold mapBundled BundledGrassmannHom.plain
    rw [BundledGrassmannHom.put_compTotal, BundledGrassmannHom.put_compTotal,
        BundledGrassmannHom.put_injective.eq_iff]
    change (GrassmannH.post (B.compPair x x' y') (GrassmannH.map g z) (GrassmannH.pure left.val) =
      GrassmannH.post (B.compPair x y y') (GrassmannH.pure right.val) (GrassmannH.map f z)) ↔ _
    rw [GrassmannH.post_pure_left _ right.gr, GrassmannH.post_pure_right _ _ left.gr]
    unfold l r
    rw [GrassmannH.map_comp, GrassmannH.map_comp]

  constructor
  · intro h
    have e : l = r := GrassmannH.map_faithful (fun z => (iff z).mp (h z).w)
    exact fun u => DFunLike.congr_fun e u
  · intro h z
    have e : l = r := DFunLike.ext _ _ h
    exact ⟨left.src, left.dst, right.src, right.dst, (iff z).mpr (by rw [e])⟩

end

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

namespace OrdinaryComparison

variable {d : MoritaRealization G} {e : MoritaRealization H} {f : G ⟶ H}
  {c : SystemMap false SiteTransformation.id.move d.evaluator e.evaluator}
    (l : OrdinaryComparison d e f c)

lemma square {s : Site M} {x y : ClosedTerm d.labelFamily True s}
    (u : d.underlying.interpretation.homology x y) :
    l.transportMap.map u ⋄ (l.comparisonIso x).val =
      (l.comparisonIso y).val ⋄ mapH ((f.app _).map _ _) u :=
  (square_iff_natural (l.comparisonIso x) (l.comparisonIso y)
    (Morita.CohomologyMap.ofMap ((f.app (Realization.project.totalMap.obj (oneSite s))).map _ _))
    (l.transportMap.map (x := x) (y := y))).mp (l.naturality (x := x) (y := y)) u

def functorLift : FunctorLift l.transportMap.toInterpretationMap where
  op s := ⟨_, fieldGraph (f.app (Realization.project.totalMap.obj (oneSite s)))⟩
  app x := (l.comparisonIso x).iso
  square {_ s _ y} u := (l.square u).trans (congrArg ((l.comparisonIso y).val ⋄ ·)
    (Morita.toQuasiFunctor_cohomology (toFun (f.app (Realization.project.totalMap.obj (oneSite s)))) _ _ u).symm)

def theoryMap : TheoryMap d.theory e.theory where
  label := d.labels e.toRealizationHypotheses f
  transportMap := l.transportMap
  functorLift := l.functorLift

end OrdinaryComparison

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

variable {n : ℕ}

lemma headTailAux {K : Type _} [SubstitutionSystem K]
    (t : Fin (n+1) → K) :
    let x : TermContext K := ⟨n+1, t⟩
    Cuts (x.singleton 0).map (x.pick _ Fin.strictMono_succ.injective) := by
  intro x
  refine ⟨(x.singleton 0).good, TermContext.projects_pick _ Fin.strictMono_succ, ?_⟩
  let r : Fin 1 → Fin (n+1) := fun _ => 0
  change _ = (live (x.pick r (fun _ _ _ => Subsingleton.elim ..)))ᶜ
  rw [TermContext.pick_live, TermContext.pick_live]
  change range (@Fin.succ n) = (range r)ᶜ
  ext i
  simp only [mem_compl_iff, r, range_const, mem_singleton_iff, mem_range]
  exact ⟨fun ⟨_, h⟩ => h ▸ Fin.succ_ne_zero _, fun h => ⟨_, Fin.succ_pred _ h⟩⟩

/-- Discard the head. -/
abbrev farEdge {L : Fin (n+1) → Manifold.Collars.CollaredPiece 2} (t : ∀ i, Site (L i)) :
    inputContext t ⟶ inputContext (fun i => t (Fin.succ i)) :=
  projection t Fin.strictMono_succ.injective

lemma headTail {L : Fin (n+1) → Manifold.Collars.CollaredPiece 2} (t : ∀ i, Site (L i)) :
    Cuts (slotAt t 0) (farEdge t) :=
  (Grothendieck.strictOnSlots_fiberInclusion (IndexedSubstitution.indexedCat SitePresheaf)
      (Opposite.op Topology.Prism.unit)).preservesSlots.cuts
    (headTailAux (fun i => SiteFamily.const (t i)))

lemma IsoFromTo.isomorphic {A : DGCat} {u : BundledGrassmannHom A} {x y : A.Obj}
    (g : IsoFromTo u x y) :
    A.bundled.Isomorphic x y := ⟨g.iso⟩

open MonoidalCategory

lemma splitting_iso {J : Type _} [Category J] [HasProjections J]
    {G : SplitDiagram J DGCat} (g : SegalCondition G) {x y z : J} {p : x ⟶ y} {q : x ⟶ z}
    (c : Cuts p q) (e : (sections g).LiftedObject x) :
    IsoFromTo ((sectionSplit g c).splitIso e)
      ((G.split c).obj ((sections g).objectVal e))
      (((sections g).objectVal ((sections g).push e p)), (sections g).objectVal
          ((sections g).push e q)) :=
  ⟨(sectionSplit g c).src e, (sectionSplit g c).dst e, (sectionSplit g c).invertible e⟩

open OAI.CategoryTheory.WeightedDiagram

variable {s : Site M} {L : Fin n → Manifold.Collars.CollaredPiece 2} {t : ∀ i, Site (L i)}
variable {u : H ⟶ G} {v : G ⟶ H} {k : G ⟶ G} (T : PureWeights u v k)

namespace RealizationHypotheses

variable (d : RealizationHypotheses G)

lemma pureInputContext (e : d.evaluator.LiftedObject (inputContext t)) (m : Fin n → ℤ)
    (w : ∀ i, T.Pure (Realization.project.totalMap.obj (oneSite (t i))) (slotVal d.evaluator e i)
        (m i)) :
    T.Pure (Realization.project.totalMap.obj (inputContext t)) (d.evaluator.objectVal e)
      (∑ i, m i) := by
  induction n with
  | zero =>
    rw [Fin.sum_univ_zero]
    exact T.empty (inferInstanceAs (IsEmpty (Fin 0))) _

  | succ n ih =>
    rw [Fin.sum_univ_succ]
    refine T.split (Realization.project.strictOnSlots.preservesSlots.cuts (headTail t)) (w 0)
      (ih (d.evaluator.push e (farEdge t)) (fun i => m i.succ) ?_)
      (splitting_iso d.fuel (headTail t) e).isomorphic
    intro i
    rw [slotVal, ← d.evaluator.push_comp, projection_slotAt]
    exact w i.succ

end RealizationHypotheses

namespace FiniteRealization

variable (d : FiniteRealization G)

lemma pureJoin (a : StationaryOp t s) (full : ∀ i, i ∈ a.dom)
    (x : ∀ i, ClosedTerm d.labelFamily True (t i)) (h : ∀ i, (x i).HasFiniteFibers True)
    (m : Fin n → ℤ)
    (w : ∀ i, T.Pure (Realization.project.totalMap.obj (oneSite (t i))) (d.evaluation.eval (x i))
        (m i)) :
    T.Pure (Realization.project.totalMap.obj (oneSite s)) (d.evaluation.eval (a.join x))
      (∑ i, m i) := by
  obtain ⟨e, r, g⟩ := exists_up d.evaluation x h
  refine T.isoOnH ?_ (d.evaluationLaw.isoFromTo a g).isomorphic
  rw [d.evaluator.push_objectVal _ (a.active full)]
  refine T.active (Realization.project.strictOnSlots.preservesSlots.active (a.active full))
    (d.pureInputContext T _ _ (fun i => ?_))
  exact T.isoOnH (w i) (g.leg i).isomorphic.symm

abbrev weight (m : ℤ) (x : ClosedTerm d.labelFamily True s) : Prop :=
  T.Pure (Realization.project.totalMap.obj (oneSite s)) (d.underlying.eval x) m

lemma weightPlug {I : Type} [Fintype I] {L : I → Manifold.Collars.CollaredPiece 2}
    {t : ∀ i, Site (L i)}
    (A : RegularOp t s) (m : I → ℤ) {x : ∀ i, ClosedTerm d.labelFamily True (t i)}
    (w : ∀ i, d.weight T (m i) (x i)) :
    d.weight T (∑ i, m i) ((Term.pure d.labelFamily A).plug x) := by
  let e := (Fintype.equivFin I).symm
  let y i := d.forgetfulLabels.closedTerm (x i)
  have dry :=
    (d.forgetfulLabels.holdsHasFiniteFibers False True).term
      (Term.pure d.labelFamily A).hasFiniteFibers_false trivial
  change WeightedTangle.FiniteNonzeroFibers (d.forgetfulLabels.term
      (Term.pure d.labelFamily A)).profile at dry
  rw [d.forgetfulLabels.pure] at dry
  obtain ⟨B, all, join, _⟩ :=
    placement (P := Topology.Prism.unit) (s := SiteFamily.const s.forgetWeights)
    (t := fun i => SiteFamily.const (t (e i)).forgetWeights)
    (X := d.labelFamily) (fun _ => A.forgetWeights) (.const _) (fun _ => dry) e e.bijective (fun _ _ => rfl)
  have k := d.pureJoin T (B.spot Topology.Prism.unit.point) all
    (fun i => y (e i))
    (fun i => (d.forgetfulLabels.holdsHasFiniteFibers False True).preservesFiniteness (x (e i)).hasFiniteFibers_false)
    (fun i => m (e i)) (fun i => w (e i))
  rw [join _ y _ (fun _ => rfl), Equiv.sum_comp] at k
  change T.Pure _ (d.evaluation.eval (d.forgetfulLabels.closedTerm _)) _
  rw [d.forgetfulLabels.plug, d.forgetfulLabels.pure]
  exact k

end FiniteRealization

lemma arityOneSite (s : Site M) : arity (Realization.project.totalMap.obj (oneSite s)) = 1 :=
  show Nat.card (Fin 1) = 1 by simp

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

namespace OrdinaryComparison

variable {d : MoritaRealization G} {e : MoritaRealization H}
  {c : SystemMap false SiteTransformation.id.move d.evaluator e.evaluator}
    (l : OrdinaryComparison d e v c)
  {c' : SystemMap false SiteTransformation.id.move d.evaluator d.evaluator}
    (j : OrdinaryComparison d d k c')
  {x y : ClosedTerm d.labelFamily True s} {a b : ℤ}

lemma pureHom (wx : d.weight T a x) (wy : d.weight T b y) (h : b ≤ a) :
    Bijective (l.transportMap.map (x := x) (y := y)) :=
  ((l.comparisonIso x).iso.square_bijective (l.comparisonIso y).iso
      (fun r => (l.square (x := x) (y := y) r).symm)).mp
    (mapH_bijective _ (T.quasiOfLe (arityOneSite s) wx wy h))

lemma pureLift (x : ClosedTerm e.labelFamily True s) (a : ℤ) :
    ∃ y : ClosedTerm d.labelFamily True s, d.weight T a y ∧
      (categoryAt e.evaluator s).bundled.Isomorphic (e.underlying.eval x)
        (e.underlying.eval (l.theoryMap.label.apply y)) := by
  obtain ⟨b, p, g⟩ := T.lift (arityOneSite s) (e.underlying.eval x) a
  obtain ⟨label, h⟩ := d.labelSurjective s b
  exact ⟨_, T.isoOnH p h, g.symm.trans ((h.map (DGCat.quasiFunctor (v.app _))).trans
        (l.comparisonIso _).isomorphic)⟩

lemma pureGen :
    (categoryAt d.evaluator s).bundled.Generates
      (fun x : {x : ClosedTerm d.labelFamily True s // ∃ m, d.weight T m x} => d.underlying.eval
          x.val) := by
  refine Morita.BundledCategory.generates_iff.mpr fun x => ((T.generates (arityOneSite s)).builtFrom
      x).bind ?_
  rintro _ ⟨⟨y, m, p⟩, rfl⟩
  obtain ⟨label, h⟩ := d.labelSurjective s y
  exact (Morita.BundledCategory.BuiltFrom.of ⟨⟨.atom _ label, m, T.isoOnH p h⟩, rfl⟩).isomorphic
    h.symm

lemma pureStill (wx : d.weight T a x) :
    (categoryAt d.evaluator s).bundled.Isomorphic (d.underlying.eval x)
      (d.underlying.eval (j.theoryMap.label.apply x)) :=
  (T.fixed (arityOneSite s) wx).symm.trans (j.comparisonIso x).isomorphic

lemma map_eq_zero_of_weight_lt (wx : d.weight T a x) (wy : d.weight T b y) (h : b < a)
    (r : d.underlying.interpretation.homology x y) :
    j.transportMap.map (x := x) (y := y) r = 0 := by
  apply ((j.comparisonIso x).iso.pre_bijective _).injective
  dsimp only
  refine (j.square (x := x) (y := y) r).trans ?_
  erw [T.vanishOfDecrease (arityOneSite s) wx wy h, map_zero, map_zero, LinearMap.zero_apply]

/-- `WeightGrading` over evaluation. -/
def weightGrading : WeightGrading l.theoryMap where
  weight := d.weight T
  plug := d.weightPlug T
  zero { _ s } := T.zero (arityOneSite s)
  lift_hom := l.pureHom T
  lift := l.pureLift T
  gen _ := pureGen T

/-- `WeightProjection` over scaling-to-zero. -/
def weightProjection : WeightProjection (l.weightGrading T) where
  toTheoryMap := j.theoryMap
  preservesObjects := j.pureStill T
  killsLowerWeights := j.map_eq_zero_of_weight_lt T

end OrdinaryComparison

end

end OAI.Geometry.Skein.WeightedTangle.Realization
