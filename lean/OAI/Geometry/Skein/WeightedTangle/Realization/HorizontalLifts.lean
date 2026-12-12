import OAI.CategoryTheory.DG.SimplicialCurvature.Functoriality
import OAI.Geometry.Skein.WeightedTangle.Localization
import OAI.Geometry.Skein.WeightedTangle.Realization.Extension
import OAI.Geometry.Skein.WeightedTangle.Realization.OppositeTwist
import OAI.Geometry.Skein.WeightedTangle.Realization.OrdinaryModels
import OAI.Geometry.Skein.WeightedTangle.Realization.Pullback

/-!
Degree constraints on shifts control the existence and uniqueness of horizontal lifts and their
behavior under replacement.
-/

namespace OAI.Geometry.Skein.WeightedTangle.Realization.Twisting

open scoped OAI.CategoryTheory.BigradedDG.Morita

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
variable {P Q : Topology.Prism} {M : Manifold.Collars.CollaredPiece 2} {s : Site M}
    {n : ℕ} {L : Fin n → Manifold.Collars.CollaredPiece 2} {t : ∀ i, Site (L i)}

open Category OAI.CategoryTheory.DG.SimplicialCurvature OAI.CategoryTheory.BigradedDG.Curved
  SpatialAlgebra
attribute [local instance] DGCat.relativeDK
variable {G H : GlobalDiagram .bare} {d : MoritaRealization G} {e : MoritaRealization H}

def HasNoPorts (x : SiteContexts) : Prop :=
  ∀ (i : Fin x.fiber.len) (p), ((x.fiber.color i).s p).count = 0

abbrev doubled : SiteTransformation := SiteTransformation.forgetWeights.compose .forgetWeights

structure TwistData (d : MoritaRealization G) where
  twistDiagram : TwistedSystem d.evaluator
  validTwist : twistDiagram.Compatible
  trivialWithoutPorts {x : SiteContexts} : HasNoPorts x → (twistDiagram.curvedFiber x).P.IsZero
  split {x a b : SiteContexts} {p : x ⟶ a} {q : x ⟶ b} :
    Cuts p q → HasNoPorts a → HasNoPorts b → twistDiagram.Split p q
  faces : FullyFaithfulFaces d.evaluator
  ambientFaces : FullyFaithfulFaces twistDiagram.baseSystem
  twistedFaces : FullyFaithfulFaces twistDiagram.twistSystem
  forgetWeightsOn : SystemMapOn false doubled.move d.evaluator d.evaluator (fun _ => 𝟙 _)
  respectsCuts : PreservesSplitting forgetWeightsOn.systemMap

abbrev plainEvaluationData (d : MoritaRealization G) : EvaluationData d.identity d.evaluation :=
  ⟨d.labelIso, d.evaluationLaw⟩

namespace TwistData

variable (K : TwistData d)

abbrev forgetWeights : SystemMap false doubled.move d.evaluator d.evaluator :=
  K.forgetWeightsOn.systemMap

abbrev potentialModel : PotentialModel d.theory where
  ambient s := (K.twistDiagram.curvedFiber (oneSite s)).cat
  enter s := K.twistDiagram.entry (oneSite s)
  ff s := (K.validTwist.dk (oneSite s)).1
  es s := (K.validTwist.dk (oneSite s)).2
  potential s := (K.twistDiagram.curvedFiber (oneSite s)).P
  zero_of_noPorts _ h := K.trivialWithoutPorts (fun _ _ => h)

structure Label (s : Site M) where
  underlying : d.labelFamily s
  twisted : (categoryAt K.twistDiagram.twistSystem s).Obj
  eq : (K.twistDiagram.reduction.app (oneSite s)).obj twisted = (K.twistDiagram.entry (oneSite s)).obj underlying

abbrev labels : Labels := K.Label

abbrev forgetfulLabels : ForgetfulLabels K.labels d.labelFamily where
  labelAtSite _ x := x.underlying

abbrev forgetLabels : LabelAction doubled K.labels d.labelFamily :=
  K.forgetfulLabels.labelAction.compose d.forgetfulLabels.labelAction

abbrev ordinaryEvaluation : TermEvaluation d.evaluator K.labels where
  eval {_ s} x := d.evaluation.eval (s := doubled.site s) (K.forgetLabels.closedTerm x)

abbrev ambientEvaluation : TermEvaluation K.twistDiagram.baseSystem K.labels where
  eval {_ s} x := (K.twistDiagram.entry (oneSite s)).obj (K.ordinaryEvaluation.eval x)

abbrev ordinaryLabels : LabelAssignment d.evaluator K.labels where
  admitLabel x := x.underlying

abbrev ambientLabels : LabelAssignment K.twistDiagram.baseSystem K.labels where
  admitLabel {_ s} x := (K.twistDiagram.entry (oneSite s)).obj x.underlying

abbrev twistedLabels : LabelAssignment K.twistDiagram.twistSystem K.labels where
  admitLabel x := x.twisted

abbrev inclusion :
    InterpretationMap K.ordinaryEvaluation.interpretation K.ambientEvaluation.interpretation
      (.id K.labels True) where
  map {_ s x y} := mapOnHomology (K.twistDiagram.entry (oneSite s)) (x := K.ordinaryEvaluation.eval x) (y := K.ordinaryEvaluation.eval y)
  map_one {_ s} x := mapOnHomology_one (K.twistDiagram.entry (oneSite s)) (K.ordinaryEvaluation.eval x)
  map_mul {_ s x y z} := mapOnHomology_mul (K.twistDiagram.entry (oneSite s))
    (x := K.ordinaryEvaluation.eval x) (y := K.ordinaryEvaluation.eval y) (z := K.ordinaryEvaluation.eval z)

lemma inclusion_resolvedTangle (x y : ClosedTerm K.labels True s) :
    Bijective (K.inclusion.map (x := x) (y := y)) :=
  K.potentialModel.enter_bij s (K.ordinaryEvaluation.eval (s := s) x)
    (K.ordinaryEvaluation.eval (s := s) y)

end TwistData

section
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
variable {X Y Z : Labels} {C E : Interpretation X} {W : Interpretation Y}

def inverseMap (p : InterpretationMap C E (.id X True)) (f : PullbackAction.ResolvedTangle p) :
    InterpretationMap E C (.id X True) where
  map := p.map.inv (f _ _)
  map_one x := (f x x).injective <|
    (p.map.apply_inv _ _).trans (p.map_one x).symm
  map_mul {_ _ x y z} u v := by
    apply (f x z).injective
    refine (p.map.apply_inv (f x z) _).trans ?_
    refine Eq.trans ?_ (p.map_mul (x := x) (y := y) (z := z) _ _).symm
    exact congrArg₂ (fun a b => a ⋄ b)
      (p.map.apply_inv (f y z) u).symm (p.map.apply_inv (f x y) v).symm

abbrev precompose (F : TermMap X Y True) (W : Interpretation Y) : Interpretation X where
  category s := W.category (F.site s)
  eval x := W.eval (F.mapRegular x)

def precomposeMap (F : TermMap X Y True) (W : Interpretation Y) :
    InterpretationMap (precompose F W) W F where
  map := .id _
  map_one _ := rfl
  map_mul _ _ := rfl

def redirect (F : TermMap X Y True) (p : InterpretationMap C (precompose F W) (.id X True)) :
    InterpretationMap C W F where
  map := p.map
  map_one := p.map_one
  map_mul := p.map_mul

end

namespace TwistData
variable (K : TwistData d)

def inverseInclusion :
    InterpretationMap K.ambientEvaluation.interpretation K.ordinaryEvaluation.interpretation
      (.id K.labels True) :=
  inverseMap K.inclusion K.inclusion_resolvedTangle

def pullbackInterpretation :
    InterpretationMap K.ordinaryEvaluation.interpretation d.theory.interpretation
      K.forgetfulLabels.termMap :=
  precomposeMap K.forgetfulLabels.termMap d.theory.interpretation

def leave :
    InterpretationMap K.ambientEvaluation.interpretation d.theory.interpretation
      K.forgetfulLabels.termMap :=
  redirect K.forgetfulLabels.termMap K.inverseInclusion

end TwistData

abbrev hasFiniteFibersTransportData {X : Labels} {C : Interpretation X}
    (D : RestrictedTransport C False) :=
  D.transport.restrictedTransport True

structure TransportData {S : SectionSystem.{w} SiteContexts} {X : Labels}
    (p : LabelAssignment S X) (E : TermEvaluation S X) extends EvaluationData p E where
  transport : RestrictedTransport E.interpretation False
  apt : opIso.Apt (hasFiniteFibersTransportData transport)

structure BaseEvaluations (K : TwistData d) where
  ordinary : TransportData K.ordinaryLabels K.ordinaryEvaluation
  ambient : TransportData K.ambientLabels K.ambientEvaluation
  compatibleUnderlying : PreservesEvaluation ordinary.toEvaluationData (plainEvaluationData d) K.forgetWeights K.forgetLabels
  lift : PreservesEvaluation ordinary.toEvaluationData ambient.toEvaluationData K.twistDiagram.lift (.id K.labels)
  leave : PreservesRestrictedTransport (K.leave.restrictedHomMap False) ambient.transport d.unrestrictedTransport

structure ObjectLift (K : TwistData d) (s : Site M)
    (x : (categoryAt K.twistDiagram.baseSystem s).Obj) where
  coloredOp : TwistingCochain (K.potentialModel.ambient s) x
  solves : coloredOp.curvatureDefect (K.potentialModel.potential s) = 0

variable {K : TwistData d}

abbrev ObjectLift.seed {x : (categoryAt K.twistDiagram.baseSystem s).Obj} (f : ObjectLift K s x) :
    (categoryAt K.twistDiagram.twistSystem s).Obj :=
  ⟨x, f.coloredOp, f.solves⟩

structure TwistAssignment (K : TwistData d) where
  objectLift {M : Manifold.Collars.CollaredPiece 2} {s : Site M} (x : ClosedTerm K.labels True s) :
    ObjectLift K s (K.ambientEvaluation.eval x)

abbrev TwistAssignment.twistModel (L : TwistAssignment K) : TwistModel d.theory where
  toPotentialModel := K.potentialModel
  labels := K.labels
  forgetfulLabels := K.forgetfulLabels
  twist x := (L.objectLift x).coloredOp
  solves x := (L.objectLift x).solves

abbrev TwistAssignment.twistedEvaluation (L : TwistAssignment K) :
    TermEvaluation K.twistDiagram.twistSystem K.labels where
  eval x := (L.objectLift x).seed

def TwistAssignment.reduce (L : TwistAssignment K) :
    InterpretationMap L.twistedEvaluation.interpretation K.ambientEvaluation.interpretation
      (.id K.labels True) where
  map {_ s x y} := mapOnHomology (K.potentialModel.potential s).specialize (x := L.twistedEvaluation.eval x) (y := L.twistedEvaluation.eval y)
  map_one {_ s} x := mapOnHomology_one (K.potentialModel.potential s).specialize (L.twistedEvaluation.eval x)
  map_mul {_ s x y z} := mapOnHomology_mul (K.potentialModel.potential s).specialize
    (x := L.twistedEvaluation.eval x) (y := L.twistedEvaluation.eval y) (z := L.twistedEvaluation.eval z)

structure EvaluationLift (K : TwistData d) extends TwistAssignment K, BaseEvaluations K where
  twisted : TransportData K.twistedLabels toTwistAssignment.twistedEvaluation
  red : PreservesEvaluation twisted.toEvaluationData ambient.toEvaluationData K.twistDiagram.reduction (.id K.labels)
  reduceLaw : PreservesRestrictedTransport (toTwistAssignment.reduce.restrictedHomMap False) twisted.transport ambient.transport

structure ExtendedEvaluation (K : TwistData d) extends EvaluationLift K where
  labelSurjective : LabelSurjective toTwistAssignment.twistedEvaluation.interpretation
  extendedOpEvaluation : OperationEvaluation toTwistAssignment.twistedEvaluation False
  valid : extendedOpEvaluation.Valid twisted.transport.toContextAction
  prolong : ExtendEvaluation.Extends twisted.opIso extendedOpEvaluation

namespace EvaluationLift

variable (r : EvaluationLift K)

abbrev low : RestrictedMap r.twisted.transport r.ambient.transport (.id K.labels True) :=
  ⟨_, r.reduceLaw⟩

abbrev back : RestrictedMap r.ambient.transport d.unrestrictedTransport K.forgetfulLabels.termMap :=
  ⟨_, r.leave⟩

lemma compatibleReduction :
    PreservesRestrictedTransport (r.twistModel.reduction.restrictedHomMap False) r.twisted.transport
      d.unrestrictedTransport :=
  (PullbackAction.set r.low r.back).sets

def reductionMap :
    TransportMap r.twisted.transport.transport d.theory.transport K.forgetfulLabels.termMap :=
  (RestrictedMap.mk _ r.compatibleReduction).transportMap

end EvaluationLift

structure LocalizedEvaluation (K : TwistData d) extends ExtendedEvaluation K where
  localizationAtW : LocalizationAtW toTwistAssignment.twistModel.twistSystem
  liftingAxioms : LiftingAxioms toTwistAssignment.twistModel.twistSystem
  act_inversePower {M N : Manifold.Collars.CollaredPiece 2} {s : Site M} {t : Site N}
    (P : Context K.labels True t s) (x) {n} (hn : AllowedPole false n) :
    twisted.transport.act P (toTwistAssignment.twistModel.inversePower x n hn) = toTwistAssignment.twistModel.inversePower _ n hn
  move_inversePower {P : Topology.Prism} {M : Manifold.Collars.CollaredPiece 2} {s : P → Site M} {p q : P}
    (x : ClosedPath K.labels True s p q) {n} (hn : AllowedPole false n) :
    twisted.transport.move x x (toTwistAssignment.twistModel.inversePower x.lo n hn) = toTwistAssignment.twistModel.inversePower _ n hn

abbrev LocalizedEvaluation.twistTransport (r : LocalizedEvaluation K) :
    IntegralTransport r.twistModel.twistSystem where
  action := r.twisted.transport.functorialAction
  integralTransport := r.twisted.transport.transport
  act_inversePower := r.act_inversePower
  move_inversePower := r.move_inversePower
  action_red := r.reductionMap.action
  closedPath_red := r.reductionMap.closedPath

abbrev LocalizedEvaluation.theory (r : LocalizedEvaluation K) : TwistedTheory d.theory :=
  r.twistTransport.extend r.localizationAtW r.liftingAxioms

end

end OAI.Geometry.Skein.WeightedTangle.Realization.Twisting

namespace OAI.Geometry.Skein.WeightedTangle.Realization.Twisting

open scoped OAI.CategoryTheory.BigradedDG.Morita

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

section

variable {X Y : Labels} {C : Interpretation X} {E : Interpretation Y}
  {A : RestrictedTransport C True} {B : RestrictedTransport C False}
  {F : TermMap X Y True} {p : InterpretationMap C E F}

lemma restricts {a : Prop} {D : RestrictedTransport E a}
    (ff : PullbackAction.ResolvedTangle p)
    (dry : PreservesRestrictedTransport (p.restrictedHomMap True) A D)
    (wet : PreservesRestrictedTransport (p.restrictedHomMap False) B D) :
    A.Extends B where
  preservesFiniteness _ := False.elim
  context _ := False.elim
  action S u h k := PullbackAction.recover ff rfl rfl
    ((dry.action S u h k).trans (wet.action S u S.hasFiniteFibers_false u.hasFiniteFibers_false).symm)
  closedPath x y u h k := (ff x.hi y.hi).injective
    ((dry.closedPath x y u h k).trans (wet.closedPath x y u x.hasFiniteFibers_false y.hasFiniteFibers_false).symm)

lemma restricted_compatible {S : SectionSystem.{w} SiteContexts} {E : TermEvaluation S X}
    {q : OperationEvaluation E True}
    {A : RestrictedTransport E.interpretation True} {B : RestrictedTransport E.interpretation False}
    (thaw : A.Extends B) (a : q.Apt A) :
    q.Apt (hasFiniteFibersTransportData B) where
  valid := ExtendEvaluation.extension_valid thaw a.valid
  evaluationTransport x y l r w s t v h := by
    have i : x.HasFiniteFibers True := fun p =>
      l.shape p ▸ (l.op.spot p).join_hasFiniteFibers l.finiteLabels.line_hasFiniteFibers
    have j : y.HasFiniteFibers True := fun p =>
      r.shape p ▸ (r.op.spot p).join_hasFiniteFibers r.finiteLabels.line_hasFiniteFibers
    have eq : A.move x y = (hasFiniteFibersTransportData B).move x y :=
      DFunLike.ext _ _ (fun u => thaw.closedPath x y u i j)
    rw [← eq]
    exact a.evaluationTransport x y l r w s t v h

end

section
variable {X : Labels} {C E : Interpretation X} (p : InterpretationMap C E (.id X True))
  (f : PullbackAction.ResolvedTangle p)

lemma map_inv {x y : ClosedTerm X True s} (u : E.homology x y) :
    p.map (x := x) (y := y) ((inverseMap p f).map u) = u :=
  p.map.apply_inv (f x y) u

lemma inv_map {x y : ClosedTerm X True s} (u : C.homology x y) :
    (inverseMap p f).map (x := x) (y := y) (p.map u) = u :=
  p.map.inv_apply (f x y) u

lemma map_inv_arrow (u : WeightedTangle.Arrow E s) : p.mapArrow ((inverseMap p f).mapArrow u) = u :=
  congrArg (E.arrow _ _) (map_inv p f u.val)

lemma inverseMap_resolvedTangle : PullbackAction.ResolvedTangle (inverseMap p f) :=
  fun x y => bijective_iff_has_inverse.mpr
    ⟨p.map (x := x) (y := y), map_inv p f, inv_map p f⟩

lemma inverseMap_action {a : Prop} {A : RestrictedTransport C a} {B : RestrictedTransport E a}
    (i : PreservesRestrictedTransport (p.restrictedHomMap a) A B) :
    PreservesRestrictedTransport ((inverseMap p f).restrictedHomMap a) B A where
  preservesFiniteness h := h
  context h := h
  action K u k h := PullbackAction.recover f rfl rfl
    ((map_inv_arrow p f (B.applyContext K u)).trans
      ((congrArg (B.applyContext K) (map_inv_arrow p f u)).symm.trans (i.action K _ k h).symm))
  closedPath x y u b c := (f x.hi y.hi).injective
    ((map_inv p f _).trans
      ((congrArg (B.move x y) (map_inv p f u)).symm.trans
        (i.closedPath x y ((inverseMap p f).map u) b c).symm))

end

lemma precomposeMap_resolvedTangle {X Y : Labels} (F : TermMap X Y True) (W : Interpretation Y) :
    PullbackAction.ResolvedTangle (precomposeMap F W) :=
  fun _ _ => bijective_id

lemma restricted_compatible_map {X Y : Labels} {C : Interpretation X} {E : Interpretation Y}
    {A : RestrictedTransport C True} {B : RestrictedTransport E False}
    {F : TermMap X Y True} {p : InterpretationMap C E F}
    (h : PreservesRestrictedTransport (p.restrictedHomMap True) A
        (hasFiniteFibersTransportData B)) :
    PreservesRestrictedTransport (p.restrictedHomMap True) A B where
  preservesFiniteness _ := False.elim
  context _ := False.elim
  action := h.action
  closedPath := h.closedPath

section

variable {S : SectionSystem.{w} SiteContexts} {T : SectionSystem.{w'} SiteContexts} {X Y : Labels}
  {E : TermEvaluation S X} {F : TermEvaluation T Y}
  {g : SiteTransformation} (f : SystemMap false g.move S T) (v : LabelAction g X Y)

def AgreesOnHom (p : InterpretationMap E.interpretation F.interpretation v.termMap) : Prop :=
  ∀ {M : Manifold.Collars.CollaredPiece 2} {s : Site M} (x y : ClosedTerm X True s)
      (z : GrassmannH (E.interpretation.complex x y)),
    (E.bundledHom x y z).map (f.app (oneSite s)) =
      F.bundledHom (v.closedTerm x) (v.closedTerm y) (GrassmannH.map (p.map (x := x) (y := y)) z)

lemma id_down_put (C : DGCat) (x y : C.Obj) (z : GrassmannH (C.bundled.homComplex x y)) :
    CommSquare (BundledGrassmannHom.put z) (BundledGrassmannHom.put z) (.one x) (.one y) := by
  have p := CommSquare.verticalId (BundledGrassmannHom.put (A := C) (x := x) (y := y) z)
  rw [BundledGrassmannHom.put_src, BundledGrassmannHom.put_dst] at p
  exact p

variable {f v} {p : LabelAssignment S X} {q : LabelAssignment T Y}
    {a : EvaluationData p E} {b : EvaluationData q F}

lemma AgreesOnHom.conjugates {r : InterpretationMap E.interpretation F.interpretation v.termMap}
    (run : AgreesOnHom f v r) (flat : PreservesEvaluation a b f v)
      (d : CompatibleEvaluationMap a b f v) :
    d.toEvaluationTransformation.Conjugates (r.restrictedHomMap True) := by
  intro M s x y hx hy z
  rw [flat.one d x hx, flat.one d y hy]
  change CommSquare ((E.bundledHom x y z).map (f.app (oneSite s))) _ _ _
  rw [run]
  exact id_down_put _ _ _ _

lemma AgreesOnHom.action [ExtensionPrinciple.{w, w'}]
    {r : InterpretationMap E.interpretation F.interpretation v.termMap}
    (run : AgreesOnHom f v r) (flat : PreservesEvaluation a b f v)
    {A : RestrictedTransport E.interpretation True} {B : RestrictedTransport F.interpretation True}
    (m : a.opIso.Apt A) (n : b.opIso.Apt B)
    (faces : FullyFaithfulFaces S) : PreservesRestrictedTransport (r.restrictedHomMap True) A B :=
  ExtensionPrinciple.action faces m n flat.choose.toEvaluationTransformation _
    (run.conjugates flat flat.choose)

end

namespace TwistData

variable (K : TwistData d)

lemma inclusion_run : AgreesOnHom (E := K.ordinaryEvaluation) (F := K.ambientEvaluation)
    (g := .id) K.twistDiagram.lift (.id K.labels) K.inclusion := fun x y z =>
  BundledGrassmannHom.map_put (x := K.ordinaryEvaluation.eval x) (y := K.ordinaryEvaluation.eval y)
    (K.twistDiagram.entry _) z

abbrev forgetTerms :
    InterpretationMap K.ordinaryEvaluation.interpretation d.evaluation.interpretation
      K.forgetLabels.termMap :=
  precomposeMap K.forgetLabels.termMap d.evaluation.interpretation

lemma forgetLabels_run :
    AgreesOnHom (E := K.ordinaryEvaluation) (F := d.evaluation) K.forgetWeights K.forgetLabels
      K.forgetTerms :=
  fun x y z => (BundledGrassmannHom.map_id (K.ordinaryEvaluation.bundledHom x y z)).trans
    (congrArg _ (GrassmannH.map_id z).symm)

lemma forgetLabels_compatibleLabels :
    CompatibleLabels K.forgetWeights K.forgetLabels K.ordinaryLabels d.identity :=
  fun _ => rfl

lemma lift_compatibleLabels :
    CompatibleLabels (g := .id) K.twistDiagram.lift (.id K.labels) K.ordinaryLabels
      K.ambientLabels :=
  fun _ => rfl

lemma red_compatibleLabels :
    CompatibleLabels (g := .id) K.twistDiagram.reduction (.id K.labels) K.twistedLabels
      K.ambientLabels :=
  fun x => x.eq

lemma exists_ordinary_presentation (x : ClosedTerm K.labels True s) (hx : x.HasFiniteFibers True) :
    ∃ j : EvaluatedPresentation K.ordinaryLabels x (K.ordinaryEvaluation.eval x),
      mapOrOpposite K.forgetWeights j.outputIso = (j.plan.cast K.forgetLabels_compatibleLabels).read
        (plainEvaluationData d) := by
  obtain ⟨p⟩ := Twisting.exists_presentation K.ordinaryLabels hx
  have s := (p.cast K.forgetLabels_compatibleLabels).isoFromTo (plainEvaluationData d)
  rw [p.cast_atInput] at s
  exact ⟨⟨p, _, s⟩, BundledGrassmannHom.map_id _⟩

lemma pullbackInterpretation_resolvedTangle :
    PullbackAction.ResolvedTangle K.pullbackInterpretation :=
  precomposeMap_resolvedTangle K.forgetfulLabels.termMap d.theory.interpretation

lemma preservesRestriction {D : RestrictedTransport K.ordinaryEvaluation.interpretation False}
    (h : PreservesRestrictedTransport (K.pullbackInterpretation.restrictedHomMap False) D
        d.unrestrictedTransport) :
    PreservesRestrictedTransport (K.forgetTerms.restrictedHomMap False) D d.finiteTransport :=
  (PullbackAction.set ⟨_, h⟩ ⟨_, d.law⟩).sets

lemma forgetLabels_resolvedTangle : PullbackAction.ResolvedTangle K.forgetTerms :=
  precomposeMap_resolvedTangle K.forgetLabels.termMap d.evaluation.interpretation

lemma collisionMap_resolvedTangle : PullbackAction.ResolvedTangle K.inverseInclusion :=
  inverseMap_resolvedTangle K.inclusion K.inclusion_resolvedTangle

lemma push_evaluationLeave {D : RestrictedTransport K.ordinaryEvaluation.interpretation False}
    {T : RestrictedTransport K.ambientEvaluation.interpretation False}
    (exit : PreservesRestrictedTransport (K.inverseInclusion.restrictedHomMap False) T D)
    (flight : PreservesRestrictedTransport (K.pullbackInterpretation.restrictedHomMap False) D
        d.unrestrictedTransport) :
    PreservesRestrictedTransport (K.leave.restrictedHomMap False) T d.unrestrictedTransport :=
  (PullbackAction.set ⟨_, exit⟩ ⟨_, flight⟩).sets

variable [EvaluationPrinciple.{1}] [ExtensionPrinciple.{1, 1}]

lemma twistDataTransportData :
    ∃ a : TransportData K.ordinaryLabels K.ordinaryEvaluation,
      PreservesEvaluation a.toEvaluationData (plainEvaluationData d) K.forgetWeights
        K.forgetLabels ∧
      PreservesRestrictedTransport (K.pullbackInterpretation.restrictedHomMap False) a.transport
        d.unrestrictedTransport := by
  obtain ⟨n, h⟩ :=
    pull_evaluation (E := K.ordinaryEvaluation) (plainEvaluationData d)
      K.forgetLabels_compatibleLabels K.exists_ordinary_presentation
  obtain ⟨A, p⟩ := EvaluationPrinciple.restrictedTransport K.faces n.opIso
  have i := AgreesOnHom.action K.forgetLabels_run h p d.apt K.faces
  have j :=
    PullbackAction.law K.pullbackInterpretation_resolvedTangle d.unrestrictedTransport
      (K.forgetfulLabels.holdsHasFiniteFibers False False)
  exact ⟨⟨n, _, restricted_compatible (restricts K.forgetLabels_resolvedTangle i
          (K.preservesRestriction j)) p⟩, h, j⟩

lemma baseEvaluations : Nonempty (BaseEvaluations K) := by
  obtain ⟨a, fade, flight⟩ := K.twistDataTransportData
  obtain ⟨b, lift⟩ :=
    push_evaluation (F := K.ambientEvaluation) a.toEvaluationData K.lift_compatibleLabels
      (fun _ => rfl)
  obtain ⟨D, p⟩ := EvaluationPrinciple.restrictedTransport K.ambientFaces b.opIso
  have i := restricted_compatible_map
    (inverseMap_action _ K.inclusion_resolvedTangle (AgreesOnHom.action K.inclusion_run lift a.apt p K.faces))
  have j :=
    PullbackAction.law K.collisionMap_resolvedTangle a.transport (p := PlacementMap.id K.labels)
    ⟨fun h => h, fun h => h⟩
  exact ⟨⟨a, ⟨b, _, restricted_compatible (restricts K.collisionMap_resolvedTangle i j) p⟩, fade,
        lift, K.push_evaluationLeave j flight⟩⟩

end TwistData

lemma TwistAssignment.reduce_run {K : TwistData d} (L : TwistAssignment K) :
    AgreesOnHom (E := L.twistedEvaluation) (F := K.ambientEvaluation) (g := .id)
      K.twistDiagram.reduction (.id K.labels) L.reduce :=
  fun _ _ _ => BundledGrassmannHom.map_put _ _

section
open OAI.CategoryTheory.BigradedDG OAI.Algebra.BigradedComplex

lemma exists_hIso {I : Type} {A : Morita.IndexedCategory I} {x y} {u : A.cohomHom x y}
    (g : Morita.Homogeneous 0 u) (h : Morita.IsInvertible u) :
    ∃ i : Morita.CohomologyIso A x y, i.val = u := by
  have t := (invh_iff _).mp h y
  obtain ⟨v, k⟩ := h
  refine ⟨⟨u, g, v, ?_, k⟩, rfl⟩
  let e : Morita.CohomologyMap (A.homComplex y x) (A.homComplex y y) :=
    ⟨A.mul u, fun _ _ h => by simpa only [zero_add] using g.mul h⟩
  apply e.reflects_degree t.1
  exact k.1.symm ▸ A.one_degree y

lemma extensionPrinciple {A B : DGCat} (f : A ⟶ B) {x y}
    (i : A.bundled.Iso x y) (j : B.bundled.Iso (f.obj y) (f.obj x))
    (h : mapOnHomology f i.val = j.inv) :
    mapOnHomology f i.inv = j.val := by
  apply ((invh_iff j.inv).mp ⟨j.val, j.symm.inverse_laws⟩ _).injective
  beta_reduce
  rw [j.inverse_laws.2, ← h, ← mapOnHomology_mul, i.inverse_laws.1, mapOnHomology_one]

lemma lift_twist_of_iso {A : DGCat} {p : Potential A} (x : TwistedObject p)
    {y} (i : A.bundled.Iso x.obj y) :
    ∃ (t : TwistingCochain A y) (w : t.curvatureDefect p = 0)
      (j : (p.twisted false).bundled.Iso x ⟨y, t, w⟩), mapOnHomology p.specialize j.val =
        i.val := by
  have id (X : Cochain) : Bijective (mapH X.id) := by
    rw [mapH_id]; exact bijective_id
  obtain ⟨t, w, u, g, h, k⟩ := (PreservesPotential.id p).pull (i := y) (y := x)
    i.inv_degree ⟨i.val, i.symm.inverse_laws⟩ (id _)
  obtain ⟨j, rfl⟩ := exists_hIso g h
  exact ⟨t, w, j.symm, extensionPrinciple p.specialize j i k⟩

lemma exists_lift_up_to_iso (K : TwistData d) (x : (categoryAt K.twistDiagram.twistSystem s).Obj)
    {y} (i : (categoryAt K.twistDiagram.baseSystem s).bundled.Iso
        ((K.twistDiagram.reduction.app (oneSite s)).obj x) y) :
    ∃ (f : ObjectLift K s y) (j : (categoryAt K.twistDiagram.twistSystem s).bundled.Iso x f.seed),
      mapOnHomology (K.twistDiagram.reduction.app (oneSite s)) j.val = i.val :=
  let ⟨t, w, j, h⟩ := lift_twist_of_iso (p := K.potentialModel.potential s) x i; ⟨⟨t, w⟩, j, h⟩

lemma exists_bundled_lift (K : TwistData d) (x : (categoryAt K.twistDiagram.twistSystem s).Obj)
    {y u} (i : IsoFromTo u ((K.twistDiagram.reduction.app (oneSite s)).obj x) y) :
    ∃ (f : ObjectLift K s y) (v : BundledGrassmannHom (categoryAt K.twistDiagram.twistSystem s)),
      IsoFromTo v x f.seed ∧
      mapOrOpposite K.twistDiagram.reduction v = u := by
  obtain ⟨f, j, h⟩ := exists_lift_up_to_iso K x i.iso
  refine ⟨f, _, IsoFromTo.of_iso j, (BundledGrassmannHom.map_plain j.val _ rfl rfl).trans ?_⟩
  exact (congrArg BundledGrassmannHom.plain h).trans i.plain_val

end

variable {K : TwistData d}

def ReducesToEvaluation (l : BaseEvaluations K) (x : ClosedTerm K.labels True s)
    (f : ObjectLift K s (K.ambientEvaluation.eval x)) : Prop :=
  ∃ j : EvaluatedPresentation K.twistedLabels x f.seed,
    mapOrOpposite K.twistDiagram.reduction j.outputIso =
      (j.plan.cast (g := .id) (f := K.twistDiagram.reduction) (v := .id K.labels)
        K.red_compatibleLabels).read l.ambient.toEvaluationData

lemma reducesToEvaluation (l : BaseEvaluations K) (x : ClosedTerm K.labels True s)
    (h : x.HasFiniteFibers True) :
    ∃ f, ReducesToEvaluation l x f := by
  obtain ⟨p⟩ := Twisting.exists_presentation K.twistedLabels h
  have i :=
    (p.cast (g := .id) (f := K.twistDiagram.reduction) (v := .id K.labels)
        K.red_compatibleLabels).isoFromTo l.ambient.toEvaluationData
  rw [p.cast_atInput] at i
  obtain ⟨f, v, k, e⟩ := exists_bundled_lift K p.atInput i
  exact ⟨f, ⟨p, v, k⟩, e⟩

lemma TwistAssignment.supper [EvaluationPrinciple.{1}] [ExtensionPrinciple.{1, 1}]
    (l : BaseEvaluations K)
    (L : TwistAssignment K)
    (n : ∀ {M : Manifold.Collars.CollaredPiece 2} {s : Site M} (x : ClosedTerm K.labels True s),
       x.HasFiniteFibers True → ReducesToEvaluation l x (L.objectLift x)) :
    ∃ (a : EvaluationData K.twistedLabels L.twistedEvaluation)
      (D : RestrictedTransport L.twistedEvaluation.interpretation True),
      PreservesEvaluation a l.ambient.toEvaluationData K.twistDiagram.reduction (.id K.labels) ∧
      a.opIso.Apt D ∧ PreservesRestrictedTransport (L.reduce.restrictedHomMap True) D
        l.ambient.transport := by
  obtain ⟨a, h⟩ :=
    pull_evaluation (g := .id) (f := K.twistDiagram.reduction) (v := .id K.labels)
      (E := L.twistedEvaluation) l.ambient.toEvaluationData K.red_compatibleLabels n
  obtain ⟨D, b⟩ := EvaluationPrinciple.restrictedTransport K.twistedFaces a.opIso
  exact ⟨a, D, h, b, restricted_compatible_map
    (AgreesOnHom.action L.reduce_run h b l.ambient.apt K.twistedFaces)⟩

namespace EvaluationLift

variable (r : EvaluationLift K)

lemma labelSurjective : LabelSurjective r.twistedEvaluation.interpretation := by
  intro M s x
  obtain ⟨y, ⟨i⟩⟩ := K.potentialModel.es s ((K.twistDiagram.reduction.app (oneSite s)).obj x)
  obtain ⟨f, j, _⟩ := exists_lift_up_to_iso (s := s) K x i.symm
  let b : K.labels s := ⟨y, f.seed, rfl⟩
  exact ⟨b, ⟨j.trans (r.twisted.labelIso.isoFromTo b).iso⟩⟩

lemma dense : ExtendEvaluation.Dense r.twistedEvaluation :=
  fun { _ s } x => let ⟨b, ⟨p⟩⟩ := r.labelSurjective s (r.twistedEvaluation.eval x)
                   ⟨_, .atom b, ⟨p.symm⟩⟩

end EvaluationLift

section
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.StrictBar

variable {I : Type} {A : Morita.IndexedCategory I} {x y z : I}

lemma rightHorizontal (p : ConcentratedCohomology (A.homComplex x y))
    (i : Morita.CohomologyIso A y z) :
    ConcentratedCohomology (A.homComplex x z) := by
  intro d w u g
  have a := p d w (i.inv ⋄ u) (by simpa only [zero_add] using i.inv_degree.mul g)
  rw [← Morita.id_cohomComp u, ← i.inverse_laws.1, Morita.cohomComp_assoc, a, map_zero]

lemma leftHorizontal (p : ConcentratedCohomology (A.homComplex x y))
    (i : Morita.CohomologyIso A x z) :
    ConcentratedCohomology (A.homComplex z y) := by
  intro d w u g
  have a := p d w (u ⋄ i.val) (by simpa only [add_zero] using g.mul i.degree)
  rw [← Morita.cohomComp_id u, ← i.inverse_laws.1, ← Morita.cohomComp_assoc, a, map_zero]
  rfl

lemma stayHorizontal (p : ConcentratedCohomology (A.homComplex x x))
    (i : Morita.CohomologyIso A x y) :
    ConcentratedCohomology (A.homComplex y y) :=
  leftHorizontal (rightHorizontal p i) i

lemma same_value {i j : Morita.CohomologyIso A x y} (h : i.val = j.val) : i = j := by
  have e : i.inv = j.inv := by
    rw [← Morita.cohomComp_id i.inv, ← j.inverse_laws.1, ← h, ← Morita.cohomComp_assoc,
        i.inverse_laws.2, Morita.id_cohomComp]
  cases i; cases j; cases h; cases e; rfl

end

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.StrictBar
variable {A : DGCat} {p : Potential A} {x y : TwistedObject p}

private lemma double_neg_ne_zero (n : ℤ) (h : n < 0) : 0 + 2 * n ≠ 0 := by omega

private lemma odd_shift_ne_zero (n : ℤ) (_ : n < 0) : 0 + 1 + 2 * n ≠ 0 := by omega

lemma unique_lift_of_bijective {I J : Type} {A : Morita.IndexedCategory I}
    {B : Morita.IndexedCategory J} {x y : I} {z w : J}
    (f : A.cohomHom x y → B.cohomHom z w)
    (cons : ∀ {u}, Morita.Homogeneous 0 u → Morita.IsInvertible (f u) → Morita.IsInvertible u)
    (surj : ∀ {v}, Morita.Homogeneous 0 v → ∃ u, Morita.Homogeneous 0 u ∧ f u = v)
    (inj : ∀ {u v}, Morita.Homogeneous 0 u → Morita.Homogeneous 0 v → f u = f v → u = v)
    (j : Morita.CohomologyIso B z w) : ∃! i : Morita.CohomologyIso A x y, f i.val = j.val := by
  obtain ⟨u, g, e⟩ := surj j.degree
  obtain ⟨i, rfl⟩ := exists_hIso g (cons g (by rw [e]; exact ⟨_, j.inverse_laws⟩))
  exact ⟨i, e, fun k h => same_value (inj k.degree i.degree (h.trans e.symm))⟩

lemma unique_lift_iso (pit : ConcentratedCohomology (A.homComplex x.obj y.obj))
    (j : A.bundled.Iso x.obj y.obj) :
    ∃! i : (p.twisted false).bundled.Iso x y, (mapH (diff x y).reduce) i.val = j.val := by
  exact unique_lift_of_bijective (A := (p.twisted false).bundled.underlying)
    (B := A.bundled.underlying) (mapH (diff x y).reduce)
    conservative (fun g => (diff x y).reduce_surj g (fun n h => pit _ (odd_shift_ne_zero n h)))
    (fun g k => Algebra.LaurentSeriesAtInfinity.Differential.reduce_inj g k (fun n h => pit _ (double_neg_ne_zero n h))) j

lemma TwistAssignment.existsUnique_isoLift (L : TwistAssignment K)
    {x y : ClosedTerm K.labels True s}
    (p : ConcentratedCohomology (K.ambientEvaluation.interpretation.complex x x))
      (j : K.ambientEvaluation.interpretation.iso x y) :
    ∃! i : L.twistedEvaluation.interpretation.iso x y, L.reduce.map i.val = j.val :=
  unique_lift_iso (p := K.potentialModel.potential s) (x := L.twistedEvaluation.eval x)
    (y := L.twistedEvaluation.eval y) (rightHorizontal p j) j

def HorizontallyLiftable (K : TwistData d) (x : ClosedTerm K.labels True s) : Prop :=
  ConcentratedCohomology (K.ambientEvaluation.interpretation.complex x x) ∧
    (K.potentialModel.potential s).cls (K.ambientEvaluation.eval x) = 0

private lemma even_shift_ne_zero (n : ℤ) (h : n < -1) : 2*n + 1 + 1 ≠ 0 := by omega

lemma HorizontallyLiftable.replace (l : BaseEvaluations K)
    {x : ClosedTerm K.labels True s} (h : HorizontallyLiftable K x) :
    ∃ y : ClosedTerm K.labels True s, y.HasFiniteFibers True ∧
      Nonempty (K.ambientEvaluation.interpretation.iso y x) := by
  obtain ⟨t, m⟩ := (K.potentialModel.potential s).harvest h.2
    (fun n b => h.1 _ (even_shift_ne_zero n b))
  let a : K.labels s := ⟨K.ordinaryEvaluation.eval x, ⟨_, t, m⟩, rfl⟩
  exact ⟨.atom K.labels a, .atom a, ⟨(l.ambient.labelIso.isoFromTo a).iso.symm⟩⟩

end

end OAI.Geometry.Skein.WeightedTangle.Realization.Twisting
