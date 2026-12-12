import OAI.CategoryTheory.StrictBar.Construction
import OAI.CategoryTheory.WeightedDiagram.MoritaCompletion
import OAI.Geometry.Skein.WeightedTangle.CoherentArcCuts
import OAI.Geometry.Skein.WeightedTangle.IntegralCrossings
import OAI.Geometry.Skein.WeightedTangle.IntegralMaps
import OAI.Geometry.Skein.WeightedTangle.LiftedTerms.MoritaLifts
import OAI.Geometry.Skein.WeightedTangle.PortAction.Contractibility
import OAI.Geometry.Skein.WeightedTangle.PortAction.LiftingActions
import OAI.Geometry.Skein.WeightedTangle.PortAction.TubeConstruction
import OAI.Geometry.Skein.WeightedTangle.PortAction.TubeRouting
import OAI.Geometry.Skein.WeightedTangle.Realization.Functoriality
import OAI.Geometry.Skein.WeightedTangle.Realization.MoritaEmbedding
import OAI.Geometry.Skein.WeightedTangle.Realization.SmallModels
import OAI.Geometry.Skein.WeightedTangle.Realization.TensorCompatibility
import OAI.Geometry.Skein.WeightedTangle.Realization.TwistExtension
import OAI.Geometry.Skein.WeightedTangle.SubdivisionTransport.Coherence

/-!
A graded realization with a symmetric twist gives the enhanced crossing theory and its comparison on
constants.
-/

/-! Pull potential classes back to ordinary categories. -/

namespace OAI.Geometry.Skein.WeightedTangle.Realization.Twisting.TwistData

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false

open Manifold.Gluing Function FramedFamily PhasedTangle
open _root_.CategoryTheory OAI.CategoryTheory.DG Category OAI.CategoryTheory.DG.SimplicialCurvature
  OAI.CategoryTheory.BigradedDG.Curved SpatialAlgebra
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {M : Manifold.Collars.CollaredPiece 2}
variable {S G H : GlobalDiagram .bare} {d : MoritaRealization G} {e : MoritaRealization H}
  (K : TwistData d) {L : TwistData e}

section
variable {A : OrdinaryTheory} (R : PotentialModel A)

private lemma central {C : DGCat} (P : Potential C) {x y : C.Obj} (u : C.bundled.cohomology x y) :
    C.bundled.underlying.mul (P.cls y) u = u ⋄ (P.cls x : C.bundled.cohomology x x) := by
  obtain ⟨u, c, rfl⟩ := Cochain.surj _ u
  rw [Potential.cls, Potential.cls, Morita.IndexedCategory.mul, Morita.IndexedCategory.mul,
      Pairing.H_cl, Pairing.H_cl]
  exact Cochain.cl_congr _ (P.comm u)

private def liftClass (s : Site M) (x : A.interpretation.category s.forgetWeights) :
    (A.interpretation.category s.forgetWeights).cohomology x x :=
  (mapOnHomology (R.enter s)).inv (R.enter_bij s x x)
    ((R.potential s).cls ((R.enter s).obj x))

private lemma liftClass_spec (s : Site M) (x : A.interpretation.category s.forgetWeights) :
    mapOnHomology (R.enter s) (liftClass R s x) = (R.potential s).cls ((R.enter s).obj x) :=
  Morita.CohomologyMap.apply_inv _ (R.enter_bij ..) _

private def pullPotential : CentralPotential A where
  component := liftClass R
  grade s x := Morita.CohomologyMap.map_degree _ (Cochain.cl_G _ _ ((R.potential s).deg _))
  comm {_} s {x y} u := by
    apply (R.enter_bij s x y).injective
    refine (mapOnHomology_mul (R.enter s) (liftClass R s y) u).trans ?_
    refine Eq.trans ?_ (mapOnHomology_mul (R.enter s) u (liftClass R s x)).symm
    rw [liftClass_spec R s x, liftClass_spec R s y]
    exact central _ _

end

def centralPotential : CentralPotential d.theory := pullPotential K.potentialModel

lemma representsPotential : K.centralPotential.Represents K.potentialModel :=
  fun s x => liftClass_spec _ s x

open OAI.CategoryTheory.DG.BarGluing OAI.CategoryTheory.StrictBar

section
variable {g : G ⟶ H}
  (f : TwistedSystem.Map false SiteTransformation.id.move TwistComparison.identity K.twistDiagram
      L.twistDiagram)
  (l : OrdinaryComparison d e g f.sourceMap)

private lemma includeSite {I : Type} {B : Morita.IndexedCategory I} {x y z : I}
    {u v : B.cohomHom y z} (b : Morita.CohomologyIso B x y) (h : u ⋄ b.val = v ⋄ b.val) : u =
      v := by
  rw [← Morita.cohomComp_id u, ← b.inverse_laws.1, ← Morita.cohomComp_assoc, h,
      Morita.cohomComp_assoc, b.inverse_laws.1, Morita.cohomComp_id]

private lemma pot {P Q : WithPotential} (f : P ⟶ Q) (a : P.cat.Obj) :
    mapClass f.hom rfl (P.P.cls a) = Q.P.cls (f.hom.obj a) := by
  change mapH (f.hom.map a a) (P.P.cls a) = _
  rw [Potential.cls, mapH_cl]
  exact Cochain.cl_congr _ (f.sends a)

include l
private lemma sq (s : Site M) :
    K.potentialModel.enter s ≫ (f.app (oneSite s)).hom =
      g.app (project.totalMap.obj (oneSite s)) ≫ L.potentialModel.enter s := by
  have h :=
    congrArg (fun c => CoherentSections.SystemMap.app c (oneSite s)) (eq_of_heq f.lift_square)
  change K.potentialModel.enter s ≫ ((f.app (oneSite s)).hom ≫ 𝟙 _) ≫ 𝟙 _ =
    f.sourceMap.app (oneSite s) ≫ L.potentialModel.enter s ≫ 𝟙 _ at h
  rw [Category.comp_id, Category.comp_id, Category.comp_id, l.aligned] at h
  exact h

private lemma lowest (s : Site M) (x : d.theory.interpretation.category s.forgetWeights) :
    let F := g.app (project.totalMap.obj (oneSite s))
    mapOnHomology F (K.centralPotential.component s x) = L.centralPotential.component s
      (F.obj x) := by
  intro F
  have h : ∀ q, K.potentialModel.enter s ≫ (f.app (oneSite s)).hom = q →
      mapClass q rfl (K.centralPotential.component s x) = (L.potentialModel.potential s).cls (q.obj x) := by
    rintro _ rfl
    refine (MapsClass.mapClass_comp _ _ rfl rfl _).trans ?_
    exact (congrArg _ (K.representsPotential s x)).trans (pot (f.app _) _)

  apply (L.potentialModel.enter_bij s _ _).injective
  exact ((MapsClass.mapClass_comp F (L.potentialModel.enter s) rfl rfl _).symm.trans
    (h _ (sq K f l s))).trans (L.representsPotential s _).symm

lemma diskEquivalence : L.centralPotential.Compatible K.centralPotential l.theoryMap := by
  intro M s x
  apply includeSite (l.comparisonIso x).iso
  refine (l.square (x := x) (y := x) _).trans ?_
  refine Eq.trans ?_ (L.centralPotential.comm s (l.comparisonIso x).val).symm
  exact congrArg ((l.comparisonIso x).val ⋄ ·) (lowest K f l s _)

end

open PortAction

def Tests (a : StrandDot S) (v : S ⟶ G) : Prop :=
  ∀ (s : Site Manifold.Collars.planeCylinder) (z : DecoratedTangle s.boundary) {ε : ℝ}, 0 < ε →
    ∃ (p : ℕ → ℝ) (u : PortInsertions s ε z),
      (∀ i : s.ports, p i = (s.port i).weight) ∧
      let j := PotentialConditions.embeddingAtSite v s ≫ K.potentialModel.enter s
      mapClass j rfl (u.weightedAction a p) = (K.potentialModel.potential s).cls (j.obj z)

variable {a : StrandDot S} {v : S ⟶ G}

private lemma exists_port_expansion (r : K.Tests a v) (s : Site Manifold.Collars.planeCylinder)
    (z : DecoratedTangle s.boundary) :
    ∃ (p : ℕ → ℝ) (u : PortInsertions s 1 z),
      (∀ i : s.ports, p i = (s.port i).weight) ∧
      mapClass (PotentialConditions.embeddingAtSite v s) rfl (u.weightedAction a p) =
        K.centralPotential.component s ((PotentialConditions.embeddingAtSite v s).obj z) := by
  obtain ⟨p, u, c, q⟩ := r s z zero_lt_one
  refine ⟨p, u, c, (K.potentialModel.enter_bij s _ _).injective ?_⟩
  exact ((MapsClass.mapClass_comp (PotentialConditions.embeddingAtSite v s)
        (K.potentialModel.enter s)
    rfl rfl _).symm.trans q).trans (K.representsPotential s _).symm

private lemma potential_vanishes (s : Site M) {x y : d.theory.interpretation.category
      s.forgetWeights}
    (i : Morita.CohomologyIso (d.theory.interpretation.category s.forgetWeights).underlying x y)
    (h : K.centralPotential.component s x = 0) : K.centralPotential.component s y = 0 := by
  apply includeSite i
  rw [K.centralPotential.comm, h]
  simp

private lemma visiting (v : S ⟶ G) (s : Site M) (z : DecoratedTangle s.boundary) :
    (PotentialConditions.embeddingAtSite v s).obj z = (actualInclusion G _).obj z :=
  congrArg (fun f => f.obj z) (inducedFunctor_actualInclusion v s.boundary).symm

private lemma live (ff : ∀ x, arity x = 1 → DGCat.QuasiFullyFaithful (v.app x)) (s : Site M) :
    DGCat.QuasiFullyFaithful (PotentialConditions.embeddingAtSite v s) :=
  (ff_actualInclusion S s.boundary).comp (ff _ (show Nat.card (Fin 1) = 1 by simp))

private lemma on_tangleObj (v : S ⟶ G) (s : Site M) (z : DecoratedTangle s.boundary) :
    K.centralPotential.component s (d.theory.tangleObj z) = 0 ↔
      K.centralPotential.component s ((PotentialConditions.embeddingAtSite v s).obj z) = 0 := by
  rw [visiting]
  exact ⟨K.potential_vanishes s (d.isoFromTo_β z).iso.symm, K.potential_vanishes s
      (d.isoFromTo_β z).iso⟩

open Subdivision Crossing

lemma arc_potential_vanishes (r : K.Tests a v) (count : a.EvaluatesGenerators) (c : NonzeroWeight) :
    K.centralPotential.component (Subdivision.arcSite c)
      (d.theory.tangleObj ThroughStrand.verticalArc) = 0 := by
  obtain ⟨p, u, h, q⟩ := K.exists_port_expansion r (Subdivision.arcSite c) ThroughStrand.verticalArc
  rw [K.on_tangleObj v (Subdivision.arcSite c) ThroughStrand.verticalArc, ← q, count.arc c _ u p h,
      map_zero]

lemma nonzeroAtCrossing (r : K.Tests a v) (count : a.EvaluatesGenerators)
    (ff : ∀ x, arity x = 1 → DGCat.QuasiFullyFaithful (v.app x)) :
    K.centralPotential.NonzeroAtCrossing := by
  intro k hk z
  obtain ⟨p, u, h, q⟩ :=
    K.exists_port_expansion r (Crossing.crossingSite k standardFraming) straight
  have m :
      DGCat.QuasiFullyFaithful (PotentialConditions.embeddingAtSite v
          (Crossing.crossingSite k standardFraming)) :=
    TwistData.live ff _
  exact count.nonzero_on_pair k hk _ u p h ((MapsClass.bij m rfl).injective
    ((q.trans ((K.on_tangleObj v _ _).mp z)).trans (map_zero _).symm))

private lemma arc_n (c : NonzeroWeight) :
    K.ordinaryEvaluation.eval (s := Subdivision.arcSite c) (ClosedTerm.of K.labels
        (Subdivision.arc c)) = d.theory.tangleObj ThroughStrand.verticalArc := by
  change d.theory.interpretation.eval (K.forgetfulLabels.closedTerm
      (ClosedTerm.of K.labels (Subdivision.arc c))) = _
  rw [ForgetfulLabels.of]
  exact @congrArg _ (d.theory.interpretation.category (Subdivision.arcSite c).forgetWeights) _ _
    d.theory.tangleObj (Subdivision.arc_all c)

lemma horizontallyLiftable (r : K.Tests a v) (count : a.EvaluatesGenerators)
    (ff : ∀ x, arity x = 1 → DGCat.QuasiFullyFaithful (v.app x)) (c : NonzeroWeight) :
    HorizontallyLiftable K (ClosedTerm.of K.labels (Subdivision.arc c)) := by
  have pitched :=
    (concentratedCohomology_iff (visiting v (Subdivision.arcSite c) ThroughStrand.verticalArc)
    (MapsClass.bij (TwistData.live ff _) _)).mp a.concentrated
  have pitched' := stayHorizontal pitched (d.isoFromTo_β ThroughStrand.verticalArc).iso
  constructor
  · refine (concentratedCohomology_iff (f := K.potentialModel.enter (Subdivision.arcSite c))
      (x := K.ordinaryEvaluation.eval (s := Subdivision.arcSite c) (ClosedTerm.of K.labels (Subdivision.arc c)))
      rfl (K.potentialModel.enter_bij ..)).mp ?_
    rw [arc_n]
    exact pitched'
  · refine (K.representsPotential (Subdivision.arcSite c)
      (K.ordinaryEvaluation.eval (s := Subdivision.arcSite c) (ClosedTerm.of K.labels (Subdivision.arc c)))).symm.trans ?_
    have arcQuiet := K.arc_potential_vanishes r count c
    erw [← K.arc_n c] at arcQuiet
    rw [arcQuiet, map_zero]

end

end OAI.Geometry.Skein.WeightedTangle.Realization.Twisting.TwistData

namespace OAI.Geometry.Skein.WeightedTangle.Realization.Twisting

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false

open Manifold.Gluing FramedFamily
open PhasedTangle hiding CompatibleAt ordinaryUnary

open _root_.CategoryTheory OAI.CategoryTheory.DG TensorCompatibility OAI.CategoryTheory.DG.BarGluing
open OAI.CategoryTheory.DG.CoherentSections hiding Component
open OAI.CategoryTheory.DG.SimplicialCurvature OAI.CategoryTheory.BigradedDG.Curved SpatialAlgebra

variable {G : GlobalDiagram .bare} {d : MoritaRealization G} {K : TwistData d}

private abbrev tensorPresentation (L : TwistAssignment K) :
    TwistPresentation d.theory K.twistDiagram :=
  { L.twistModel with
    X := @L.twistModel.labels
    coloredOp := @L.twistModel.twist
    trivialPotential := @L.twistModel.zero_of_noPorts }

private lemma agree (r : EvaluationLift K) :
    Agrees K.twistDiagram.reduction r.twisted.opIso r.ambient.opIso := by
  intro M n L s t A x e u h
  exact r.red.opIso A h

private lemma compatible (r : EvaluationLift K) :
    Compatible K.twistDiagram.reduction (E := r.twistedEvaluation)
      r.ambient.transport.functorialAction r.twisted.transport.functorialAction := by
  apply compatible_of_act
  intro M N s a B x y u
  exact K.ambientEvaluation.interpretation.arrow_injective (B.fill x) (B.fill y)
    (r.low.transportMap.action B (r.twistedEvaluation.interpretation.arrow x y u))

private lemma preservesTensor (r : EvaluationLift K) :
    TensorAction.PreservesTensor r.twistModel r.ambient.transport.functorialAction := by
  refine TensorAction.preservesTensor _ K.leave r.back.transportMap.action ?_
  intro M s x y u
  exact K.inclusion.map.apply_inv (K.inclusion_resolvedTangle x y) u

lemma ExtendedEvaluation.tensorPresentation (r : ExtendedEvaluation K) :
    TensorPresentation r.twistModel := by
  have dark (M) : HasNoPorts (oneSite (vac M)) := fun _ _ => rfl
  exact (Twisting.tensorPresentation r.toTwistAssignment).tensorPresentation
    (fun M => ⟨K.split (slotsCut M) (dark M) (dark M)⟩)
    r.labelSurjective (agree r.toEvaluationLift) r.twisted.apt.valid r.ambient.apt.valid
    (compatible r.toEvaluationLift) (preservesTensor r.toEvaluationLift)

end

end OAI.Geometry.Skein.WeightedTangle.Realization.Twisting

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

set_option maxHeartbeats 10000

universe w w' w''
variable {P Q : Topology.Prism} {M N : Manifold.Collars.CollaredPiece 2} {s : Site M}
    {n : ℕ} {L : Fin n → Manifold.Collars.CollaredPiece 2} {t : ∀ i, Site (L i)}

open Category OAI.CategoryTheory.DG.SimplicialCurvature OAI.CategoryTheory.BigradedDG.Curved
  SpatialAlgebra
attribute [local instance] DGCat.relativeDK
variable {G : GlobalDiagram .bare} {d : MoritaRealization G}

open OAI.CategoryTheory.WeightedDiagram
variable {S : PhasePair} {ρ : S.Reflection}
  {K : TwistData d}

structure SymmetricTwist (ρ : S.Reflection) where
  diagram : GlobalDiagram .bare
  reflection : Mirror diagram
  embedding : S.globalDiagram .bare ⟶ diagram
  keeps : (ρ.mirror .bare).Intertwines reflection embedding
  morita (x : UnmarkedIndex) : DGCat.MoritaEquivalence (embedding.app x)
  realization : MoritaRealization diagram
  twistData : TwistData realization
  theory : ArcTheory twistData
  reflectionLift : ReflectionLift theory.toLocalizedEvaluation reflection
  rescalingLift (k : ℝ) (h : 0 < k) : RescalingLift theory.toLocalizedEvaluation k h (SiteFunctors.turn k h)

namespace SymmetricTwist

variable (p : SymmetricTwist ρ)

abbrev ordinaryTheory : OrdinaryTheory := p.realization.theory

abbrev denseEmbedding : DenseEmbedding (bareTheory (S.isLocal .bare)) p.ordinaryTheory :=
  p.realization.denseEmbedding _ _ p.morita

abbrev twistedTheory : TwistedTheory p.ordinaryTheory := p.theory.theory

abbrev constants : IntegralConstants p.denseEmbedding p.twistedTheory :=
  p.theory.integralConstants _ _ _

lemma div : KernelDivisibleByW p.twistedTheory.toTwistSystem :=
  p.theory.twistModel.kernelDivisibleByW

lemma sep : SeparatedAtZero p.twistedTheory.toTwistSystem :=
  p.theory.twistModel.separatedAtZero p.theory.monochrome

lemma reads : ∃ H, p.constants.Align H :=
  p.constants.exists_laurentExpansion p.theory.localizationAtW p.div p.sep

def expansion : LaurentExpansion p.denseEmbedding p.twistedTheory := p.reads.choose

lemma aligned : p.constants.Align p.expansion := p.reads.choose_spec

lemma integralImage : IntegralImage p.expansion :=
  ⟨p.sep.into, fun _ => ⟨_, p.aligned _⟩⟩

def regularRescaling (k : ℝ) (h : 0 < k) : RegularRescaling p.expansion k h :=
  let j : IntegralRescaling p.constants k h :=
    (p.rescalingLift k h).regularRescaling (S.isLocal .bare) _ p.morita (PotentialData.turn_val k h)
  j.extend p.theory.localizationAtW p.div p.aligned

def mirror : IntegralOpposite p.constants (mirrorFlip (S.isLocal .bare) (ρ.mirror .bare)) :=
  p.reflectionLift.reflect (S.isLocal .bare) _ p.morita _ p.keeps

def oppositeEquivalence : ReflectionEquivalence p.twistedTheory :=
  p.mirror.extend p.theory.localizationAtW

lemma compatibleLabels :
    p.oppositeEquivalence.PreservesExpansion p.expansion (mirrorFlip (S.isLocal .bare)
        (ρ.mirror .bare)) :=
  p.mirror.respectsCoefficients p.theory.localizationAtW p.div p.aligned

end SymmetricTwist

structure GradedTwist (ρ : S.Reflection) where
  symmetricTwist : SymmetricTwist ρ
  enhanced : EnhancedComparison.LiftCompatibility (forgetEnhancement S) symmetricTwist.expansion
  gradedDiagram : GlobalDiagram .bare
  gradedRealization : MoritaRealization gradedDiagram
  gradedTwistData : TwistData gradedRealization
  gradedTheory : ArcTheory gradedTwistData
  retraction : RetractionLift symmetricTwist.theory gradedTheory
  potential : CentralPotential symmetricTwist.ordinaryTheory
  gradedPotential : CentralPotential gradedRealization.theory
  represents : potential.Represents symmetricTwist.twistData.potentialModel
  gradedRepresents : gradedPotential.Represents gradedTwistData.potentialModel
  diskEquivalence : potential.Compatible gradedPotential retraction.theoryMap
  nonzeroAtCrossing : potential.NonzeroAtCrossing

def GradedTwist.regularCrossingTheory [TwistRealizationPrinciple] (t : GradedTwist ρ) :
    RegularCrossingTheory ρ where
  ordinary := t.symmetricTwist.ordinaryTheory
  graded := t.gradedRealization.theory
  embedding := t.symmetricTwist.denseEmbedding
  theoryMap := t.retraction.theoryMap
  weightGrading := t.retraction.weightGrading
  twists := t.symmetricTwist.twistedTheory
  gradedTwists := t.gradedTheory.theory
  expansion := t.symmetricTwist.expansion
  reflection := t.symmetricTwist.oppositeEquivalence
  mirror := t.symmetricTwist.compatibleLabels
  enhanced := t.enhanced
  tensorLifting := t.symmetricTwist.theory.tensorPresentation.tensorLifting
  tensorLiftingU := t.gradedTheory.tensorPresentation.tensorLifting
  potential := t.potential
  gradedPotential := t.gradedPotential
  fromModel := ⟨t.symmetricTwist.theory.twistModel, rfl, t.represents⟩
  liftCriterion := t.symmetricTwist.theory.twistModel.reaches _ t.symmetricTwist.theory.labelSurjective t.represents
  gradedLiftCriterion := t.gradedTheory.twistModel.reaches _ t.gradedTheory.labelSurjective t.gradedRepresents
  compatible := t.diskEquivalence
  laurentRetraction := t.retraction.integralRetraction.extend t.symmetricTwist.theory.localizationAtW t.gradedTheory.localizationAtW
  regularRescaling := t.symmetricTwist.regularRescaling
  nonzeroAtCrossing := t.nonzeroAtCrossing
  integralImage := t.symmetricTwist.integralImage
  preservesIntegral u := ⟨_, (t.symmetricTwist.mirror.localizeHom t.symmetricTwist.theory.localizationAtW u).symm⟩

abbrev underlyingDiagram (W : WeightSystem ρ) : WeightIndex ⥤ GlobalDiagram .bare :=
  W.diagram ⋙ (reflect .bare).forget

variable {W : WeightSystem ρ}

structure SymmetricDiagram (W : WeightSystem ρ) extends WeightedDiagram (underlyingDiagram W) where
  gears : SiteFunctors.ReflectionAndScaling (W.diagram.obj .base).fixed (potentialDiagram.at' .base)
  arcTheory (i : WeightIndex) : ArcTheory (toWeightedDiagram.twistData i)

namespace SymmetricDiagram

variable [TwistRealizationPrinciple] [RealizationPrinciple] (p : SymmetricDiagram W)

def symmetricTwist : SymmetricTwist ρ where
  diagram := (underlyingDiagram W).obj .base
  reflection := (W.diagram.obj .base).fixed
  embedding := W.enter.hom
  keeps := W.enter.equivariant
  morita := W.morita
  realization := p.d .base
  twistData := p.twistData .base
  theory := p.arcTheory .base
  reflectionLift := (p.potentialData .base).reflectionLift (p.arcTheory .base) _ p.gears
  rescalingLift := (p.potentialData .base).rescalingLift (p.arcTheory .base) p.gears

def enhanced (g : MarkedCompletion W.enter.hom) :
    EnhancedComparison.LiftCompatibility (forgetEnhancement S) p.symmetricTwist.expansion :=
  LiftedTerms.liftViaMorita p.symmetricTwist.theory.toLocalizedEvaluation W.morita g
    p.symmetricTwist.aligned
    (p.validPotential .base) (fun x h => (p.trivialWithoutPorts .base x h).1) rfl

def bridge : RetractionLift (p.arcTheory .base) (p.arcTheory .weighted) :=
  p.retractionLift p.arcTheory W.pureWeights

def gradedTwist (g : MarkedCompletion W.enter.hom)
    (z : CentralPotential (p.d .base).theory)
    (y : CentralPotential (p.d .weighted).theory)
    (gz : z.Represents (p.twistData .base).potentialModel)
    (gy : y.Represents (p.twistData .weighted).potentialModel)
    (tune : z.Compatible y p.bridge.theoryMap)
    (pierces : z.NonzeroAtCrossing) : GradedTwist ρ :=
  ⟨p.symmetricTwist, p.enhanced g, _, _, _, p.arcTheory .weighted, p.bridge, z, y, gz, gy, tune,
      pierces⟩

end SymmetricDiagram

open PortAction SmallModels
variable {a : StrandDot (S.globalDiagram .bare)}

structure DiagramRealization (W : WeightSystem ρ) (a : StrandDot (S.globalDiagram .bare)) where
  realization (i : WeightIndex) : MoritaRealization ((underlyingDiagram W).obj i)
  potentialDiagram : Realization.PotentialDiagram (underlyingDiagram W ⋙ SiteFunctors.base)
  realizesPotentials (i : WeightIndex) :
    PotentialConditions.RealizesPotentials (potentialDiagram.at' i) (W.diagram.obj i).fixed a ((WeightDiagram.lineup W).app i).hom

def diagramRealization
    (hi : LiftedActionDiagram smallChambers (WeightDiagram.src ρ) a W.diagram
        (WeightDiagram.lineup W))
    (amp : CategoryTheory.StrictBar.BarConstruction (ExtendedSitePresheaf signedChambers))
    (d : ∀ i, MoritaRealization ((underlyingDiagram W).obj i)) :
    DiagramRealization W a :=
  let t := realizeDiagram amp hi (fun i => (W.completeSegal i).segal)
  ⟨d, t.1, t.2⟩

namespace DiagramRealization

variable (p : DiagramRealization W a)

def weightedDiagram : WeightedDiagram (underlyingDiagram W) where
  d := p.realization
  potentialDiagram := p.potentialDiagram
  validPotential i := (p.realizesPotentials i).valid
  trivialWithoutPorts i := (p.realizesPotentials i).trivialWithoutPorts

def symmetricDiagram [TwistRealizationPrinciple] (h : ∀ i, ArcsLiftable
      (p.weightedDiagram.twistData i)) :
    SymmetricDiagram W where
  toWeightedDiagram := p.weightedDiagram
  gears := (p.realizesPotentials .base).equivariant
  arcTheory i := TwistRealizationPrinciple.arcRealization _ (h i)

lemma tests (i : WeightIndex) :
    (p.weightedDiagram.twistData i).Tests a ((WeightDiagram.lineup W).app i).hom :=
  (p.realizesPotentials i).realizesDots

lemma regular (count : a.EvaluatesGenerators) (i : WeightIndex) :
    ArcsLiftable (p.weightedDiagram.twistData i) :=
  (p.weightedDiagram.twistData i).horizontallyLiftable (p.tests i) count
    (fun x h => WeightDiagram.lineup_ff W x h i)

lemma nonzeroAtCrossing (count : a.EvaluatesGenerators) :
    (p.weightedDiagram.twistData .base).centralPotential.NonzeroAtCrossing :=
  (p.weightedDiagram.twistData _).nonzeroAtCrossing (p.tests _) count
    (fun x h => WeightDiagram.lineup_ff W x h _)

def gradedTwist [TwistRealizationPrinciple] [RealizationPrinciple] (count : a.EvaluatesGenerators)
    (g : MarkedCompletion W.enter.hom) :
    GradedTwist ρ :=
  let l := p.symmetricDiagram (p.regular count)
  l.gradedTwist g _ _ (l.twistData .base).representsPotential
    (l.twistData .weighted).representsPotential
    ((l.twistData .weighted).diskEquivalence _ (l.bridge.down true).ordinary)
      (p.nonzeroAtCrossing count)

end DiagramRealization

end

end OAI.Geometry.Skein.WeightedTangle.Realization.Twisting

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

set_option maxHeartbeats 10000

universe w w' w''
variable {P Q : Topology.Prism} {M N : Manifold.Collars.CollaredPiece 2} {s : Site M}
    {n : ℕ} {L : Fin n → Manifold.Collars.CollaredPiece 2} {t : ∀ i, Site (L i)}

open Category OAI.CategoryTheory.DG.SimplicialCurvature OAI.CategoryTheory.BigradedDG.Curved
  SpatialAlgebra
attribute [local instance] DGCat.relativeDK
variable {G H : GlobalDiagram .bare} {d : MoritaRealization G} {e : MoritaRealization H}

open PortAction SmallModels OAI.CategoryTheory.WeightedDiagram

attribute [local instance] evaluationPrinciple Realization.extensionPrinciple realizationPrinciple

@[implicit_reducible] def realizeTwist : TwistRealizationPrinciple :=
  extendTwist (SubdivisionTransport.coherent Subdivision.arcModels_coherent)
attribute [local instance] realizeTwist

section

variable (p : ExtendedRealization G)

def realizedTheory : OrdinaryRealization G :=
  ⟨p, p.labelSurjective,
    fun A => (OrdinaryActions.realizeUnary p A).choose,
    fun A => (OrdinaryActions.realizeBinary p A).choose⟩

lemma realizedTheory_certified : Certified (realizedTheory p) := by
  constructor
  · intro _ _ _ _ a big dom cod
    exact (OrdinaryActions.realizeUnary p (.weightZero p.labelFamily
          (fun _ => dom) cod a big)).choose_spec
      a big (forgetfulLabels_weightZero ..)
  · intro _ _ _ _ a big dom cod
    exact (OrdinaryActions.realizeBinary p (.weightZero p.labelFamily dom cod a big)).choose_spec
      a big (forgetfulLabels_weightZero ..)

def ordinaryRealization (k : RealizationHypotheses G) : MoritaRealization G :=
  let leaf := k.hasFiniteRealization.some.buildsLeaf.some
  (realizedTheory leaf).completedTheory (realizedTheory_certified leaf)

end

variable {S : PhasePair} {ρ : S.Reflection} (W : WeightSystem ρ)
    (a : StrandDot (S.globalDiagram .bare))

def up (sym : a.Symmetric (ρ.mirror .bare)) :
    LiftedActionDiagram smallChambers (WeightDiagram.src ρ) a W.diagram (WeightDiagram.lineup W) :=
  let d := (PortTubeSystem.tubeSystem signedChambers).smallScaleModel
  have h := PortTubeSystem.regular signedChambers
  have s : d.EquivariantApproximation :=
    ⟨TubeSystem.Equivariant.reflected (PortTubeSystem.equivariant smallChambers),
        h.smallScaleExistence.admissibleSites_aspherical,
        h.smallScaleExistence.admissibleColors_aspherical⟩
  have c : d.RealizesInsertions :=
    TubeSystem.casts _ h (PortTubeSystem.approximatesPorts signedChambers)
  have r := WeightDiagram.setup W a sym
  have e := exists_strict_lift s.modelSquare r
  LiftAction.ascend r c e.choose e.choose_spec

def plot (sym : a.Symmetric (ρ.mirror .bare)) :
    DiagramRealization W a :=
  diagramRealization (up W a sym) (CategoryTheory.StrictBar.barConstruction _)
    (fun i => ordinaryRealization ⟨W.completeSegal i, W.steps i⟩)

def gradedRealization (ρ : S.Reflection) (a : StrandDot (S.globalDiagram .bare))
    (sym : a.Symmetric (ρ.mirror .bare)) (count : a.EvaluatesGenerators) :
    GradedTwist ρ :=
  (plot (completionFunctors.system (pairedCompletion ρ)) a sym).gradedTwist count
    (completionFunctors.markedCompletion (pairedCompletion ρ))

end

end OAI.Geometry.Skein.WeightedTangle.Realization.Twisting

namespace OAI.Geometry.Skein.WeightedTangle.Realization.Twisting

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false

variable {S : SpatialAlgebra.PhasePair} {ρ : S.Reflection}

structure EnhancedCrossingTheory (ρ : S.Reflection) where
  regularTheory : RegularCrossingTheory ρ
  constants : regularTheory.expansion.EnhancedConstants
  model : TwistModel regularTheory.ordinary
  forms : regularTheory.twists.toTwistSystem = model.twistSystem

def SymmetricTwist.enhanceConstants (p : SymmetricTwist ρ) : p.expansion.EnhancedConstants where
  c u := p.constants.const u
  enhance := p.theory.enhancedConstants p.embedding _ p.morita
  localizeHom_ok u := p.aligned u

attribute [local instance] realizeTwist

def GradedTwist.enhancedCrossingTheory (t : GradedTwist ρ) : EnhancedCrossingTheory ρ :=
  ⟨t.regularCrossingTheory, t.symmetricTwist.enhanceConstants, t.symmetricTwist.theory.twistModel,
      rfl⟩

def enhancedCrossingTheory (ρ : S.Reflection) (a : PortAction.StrandDot (S.globalDiagram .bare))
    (sym : a.Symmetric (ρ.mirror .bare)) (count : a.EvaluatesGenerators) :
    EnhancedCrossingTheory ρ :=
  (gradedRealization ρ a sym count).enhancedCrossingTheory

end

end OAI.Geometry.Skein.WeightedTangle.Realization.Twisting
