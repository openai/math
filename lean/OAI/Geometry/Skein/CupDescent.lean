import OAI.CategoryTheory.DG.DGCat.HomVectors
import OAI.CategoryTheory.DG.DGCat.Pushouts
import OAI.CategoryTheory.DG.MatchingAcyclicity
import OAI.CategoryTheory.DG.PresheafRealization
import OAI.CategoryTheory.DG.PrismRecovery
import OAI.CategoryTheory.DG.RepresentableEvaluation
import OAI.CategoryTheory.DG.SiftedTensor
import OAI.CategoryTheory.DG.SplitFactorization
import OAI.CategoryTheory.DG.SubstitutionDescent
import OAI.Geometry.Skein.Collar.LiftedMarks

/-!
The local comparison on classes of labels descends to a compatible pairing on the spaced and
unspaced diagrams.
-/

namespace OAI.Geometry.Skein.Collar.EquivariantModel

noncomputable section

open OAI.CategoryTheory.DG EnhancedSewing PhasedTangle

variable {S : SpatialAlgebra.PhasePair} {R : S.Reflection} (M : EquivariantModel R) (h : PhaseMode)

lemma segalCof_classes : (M.classDiagram h).SegalCof :=
  ⟨fun _ _ _ _ _ c => DGCat.DKEquivalence.morita (M.segalClasses h c),
    fun _ _ _ a r e => StablyCofibrant.insertion (M.classesCofibrant h) a r e⟩

end

end OAI.Geometry.Skein.Collar.EquivariantModel

namespace OAI.Geometry.Skein.CupDescent

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG EnhancedSewing PhasedTangle Cylinder
open OAI.CategoryTheory.DG.PathColor hiding Diagram
attribute [local instance] DGCat.relativeDK
universe u

variable {I : Type} {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2}

open OAI.CategoryTheory.DG.SplitDiagram Limits

local instance : PreservesColimitsOfShape ℕ (MonoidalCategory.tensor DGCat) :=
  sifted_tensor

variable {X : UnspacedDiagram h Y}

def spacedLocality (h : PhaseMode) (Y : I → Manifold.Collars.OrientedManifold 2) :
    SplitPrismAction (SpacedLabels h Y) :=
  Grothendieck.splitPrismAction _

def unspacedLocality (h : PhaseMode) (Y : I → Manifold.Collars.OrientedManifold 2) :
    SplitPrismAction (UnspacedLabels h Y) :=
  Grothendieck.splitPrismAction _

theorem weakEquivalence :
    LocalDescent (spacedLocality h Y) (unspacedLocality h Y) (forgetSpacing h Y) :=
  (LabeledBoundary.deformation h Y).localDescent_ordered _

def invariantCondition (h : PhaseMode) (Y : I → Manifold.Collars.OrientedManifold 2) :
    CupData.InvariantCondition h Y where
  admissible X := (spacedLocality h Y).activeCat.IsLocal X.activeCat ∧ X.Segal
  change {_ _ _} hf :=
    and_congr
      ((spacedLocality h Y).activeCat.isLocal_weakEq_iff ((weakEq_forget_iff _).mpr hf))
      (let e := segalBelow_iff_weakEq hf (fun _ => True)
       ⟨fun s => (e.mp (s.below _)).segal, fun s => (e.mpr (s.below _)).segal⟩)

theorem localSegal_pullSpacing_iff :
    (invariantCondition h Y).admissible (pullSpacing.obj X) ↔
      (unspacedLocality h Y).activeCat.IsLocal X.activeCat ∧ X.Segal := by
  have u := weakEquivalence (h := h) (Y := Y)
  let : (forgetSpacing h Y).EssSurj := ⟨fun x => by
    obtain ⟨y, rfl⟩ := u.surj x; exact ⟨y, ⟨Iso.refl _⟩⟩⟩
  refine and_congr ⟨fun hx => ?_, fun h => h.res u.commutes_activeCat⟩
    (u.preservesSlots.segal_pull_iff _)
  obtain ⟨e, he⟩ := u.commutes_activeCat
  intro j p
  obtain ⟨i, rfl⟩ := u.surj_activeCat j
  erw [← he, X.activeCat.map_comp]
  exact WeakEq.comp (hx i p) (WeakEq.iso (X.activeCat.map (e.hom.app (i, p))))

theorem mirror_here (hX : (unspacedLocality h Y).activeCat.IsLocal X.activeCat) :
    (unspacedLocality h Y).activeCat.IsLocal ((unspacedReflection h Y).obj X).activeCat := by
  have c :
      (unspacedLocality h Y).toPrismAction.Commutes (unspacedLocality h Y).toPrismAction
        (reflectUnspaced h Y) :=
    ((LabeledBoundary.mirrorTrivialHeight h Y).reverseChange _).commutes_prismAction
  exact fun j p => DGCat.DKEquivalence.opp (hX.res (SplitPrismAction.commutes_activeCat c
        (unspacedLabelsRS h Y)) j p)

theorem onto : SurjectiveTrivialFib := fun t => t.1

namespace CupData

variable {S : CupData h Y} {a : S.UnspacedObjects X}

theorem resolvedObjects
    (hX : (invariantCondition h Y).admissible (pullSpacing.obj X)) (n : X.UnderlyingCofibrant) :
    ResolvedObjects a := by
  obtain ⟨hx, s⟩ := localSegal_pullSpacing_iff.mp hX
  have u := weakEquivalence (h := h) (Y := Y)
  refine ⟨(pathEmbeddingFamily h Y).segalCof ?_, DiagramMarks.stable n, restrictMap_bijective a ?_⟩
  · exact ⟨fun _ _ _ _ _ c => DGCat.DKEquivalence.morita (s c),
        fun _ _ _ g r e => n.insertion g r e⟩
  · exact DiagramMarks.restrict_bijective u.preservesSlots u.nullaryInitial u.src u.tgt _ _
      u.localDiagramEquiv_activeCat
      (mirror_here hx) hx

def unspacedResolution (S : CupData h Y) : Resolution (invariantCondition h Y) S where
  R := replacement _ DGCat
  out := augmentation
  label {X} a := fun m => liftObject onto X (a m)
  hit _ := ⟨weakEq_augmentation _, fun _ => augmentation_liftObject _ _⟩
  move p := ⟨homotopical_replacement p.we,
    fun m => (map_liftObject _ _ _).trans (congrArg (liftObject _ _) (p.hit m))⟩
  flex hx _ := resolvedObjects
    (((invariantCondition h Y).change (derives_pullSpacing (weakEq_augmentation _))).mpr hx) (underlyingCofibrant_replacement _)

private abbrev allCups (h : PhaseMode) (Y : I → Manifold.Collars.OrientedManifold 2) :
    PrismExtension DGCat (forgetSpacingS h Y) (unspacedLocality h Y).activeCat :=
  weakEquivalence.derivedReflection

def spacedDescent (S : CupData h Y) : Descent (invariantCondition h Y) S where
  replace := replacement _ DGCat
  descend := (allCups h Y).E
  back := augmentation
  give := (allCups h Y).unitLeg
  label {X} a := fun m => liftObject onto X (a m)
  hit _ := ⟨weakEq_augmentation _, fun _ => augmentation_liftObject _ _⟩
  move p := ⟨homotopical_replacement p.we,
    fun m => (map_liftObject _ _ _).trans (congrArg (liftObject _ _) (p.hit m))⟩
  send hx := (allCups h Y).weakEq_unitLeg weakEquivalence.localDiagramEquiv_activeCat hx.left.inverts
  derives := (allCups h Y).homotopical_E
  triangle X hx :=
    have e := (localSegal_pullSpacing_iff.mp hx).1
    ⟨_, (allCups h Y).counitLeg.app X, (allCups h Y).η.app X,
      (allCups h Y).weakEq_counitLeg weakEquivalence.localDiagramEquiv_activeCat e,
      ((allCups h Y).weakEq_eta_iff X).mpr e,
      (allCups h Y).compat X⟩

def descentCriterion (S : CupData h Y) (K : PathRepFunctor) (Q : AlgebraRep.Resolution) :
    DescentCriterion (invariantCondition h Y) S K :=
  S.spacedDescent.descentCriterion S.unspacedResolution Q K

end CupData

end

end OAI.Geometry.Skein.CupDescent

namespace OAI.Geometry.Skein

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG EnhancedSewing PhasedTangle Cylinder
  Collar SeamAction

attribute [local instance] DGCat.relativeDK

namespace CupDescent.PairingDiagram

variable {D : ColorQuiver} {X T : PathDiagramFamily D} {K : PathRepFunctor} {c : DegreeFunction D}

def RepresentsIdentity (B : PairingDiagram X T) (p : B.RepComparison K c) (i : D.Index)
    (s : PathColor.SingleEdge (D.Colors i))
    (a : X.Source i s) (n : X.PointedHom i s a) : Prop :=
  ∃ q, B.Represents p i s a n q ∧ HEq q (GrassmannH.ident _ (B.stop i s a))

end CupDescent.PairingDiagram

namespace CupDescent.CupData

private theorem identity_homOfClass {A : DGCat} {a b : A.Obj} {p : ArrowUnit A.marked.dg}
    (s : ArrowUnit.RepresentsIso a b p) (e : p = 1) :
    HEq (homOfClass s) (GrassmannH.ident A b) := by
  cases e
  cases ArrowUnit.representsIso_one.mp s
  exact heq_of_eq (homOfClass_one s rfl)

universe u
variable {I : Type} {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2}
  {S : CupData.{u} h Y}

def MarkedEquivalence.forward {A B : SpacedDiagram h Y} {a : S.SpacedObjects A}
    {b : S.SpacedObjects B}
    {f : A ⟶ B} (p : MarkedEquivalence a b f) (P : PointedHoms a) : PointedHoms b :=
  fun m => ((S.cospan m).map f).send (p.hit m) (P m)

variable {X : UnspacedDiagram h Y} {a : S.UnspacedObjects X}

abbrev pairingDiagramId (t : (unspacedReflection h Y).obj X ⟶ X) :=
  unspacedLabelsPairingDiagram h Y t (𝟙 _)

def ComparisonCriterion (K : PathRepFunctor) (t : (unspacedReflection h Y).obj X ⟶ X)
    (P : PointedHoms a) :
    Prop :=
  ∃ p : (pairingDiagramId t).RepComparison K (boundaryDegree h Y),
    ∀ m, (pairingDiagramId t).RepresentsIdentity p (S.i m) (S.s m) (a m) (pointedHom P m)

variable {K : PathRepFunctor} {t : (unspacedReflection h Y).obj X ⟶ X}

private theorem satisfiesCriterion (M : DescentCriterion (invariantCondition h Y) S K)
    (n : (invariantCondition h Y).admissible (pullSpacing.obj X)) (r : (pathFamily X).SegalCof)
    (w : WeakEq t) (k : ReflectionEquivalence a (pullSpacingTurn t)) (P : PointedHoms a)
    (v : M.Test n (k.markedComparison P)) :
    ComparisonCriterion K t P := by
  let f : negativeUnspaced a ⟶ positiveUnspaced a := DiagramMarks.strict t w k.hit
  have e : restrictionIso a ≫ S.restrictMarked.map f = k.bar := by
    refine MarkedFamily.hom_ext rfl (fun m => ?_)
    exact MarkedFamily.StrictMarks.comp_arrowUnit (f := restrictionIso a) (fun _ => rfl) _ _
  let c : RepresentingSpan a := RightRoof.of f
  have d : restrictMap a c.toHomotopy = (k.markedComparison P).localizedMap := by
    rw [show c.toHomotopy = ho f from RightRoof.toHomotopy_of f, restrictMap,
        (DiagramMarks.homotopical _).map_ho,
      ← ho_comp, e]
    rfl
  obtain ⟨p, l⟩ := (M.iff_realizable n r _ c d).mp v
  exact ⟨p, fun m => ⟨_, l m, identity_homOfClass (sourceObj_says c m)
    (MarkedFamily.roofComponent_of (f := f) (fun _ => rfl) m)⟩⟩

open SpatialAlgebra MirrorComparison

variable [CylinderReparam.IntervalOperations]

theorem span_comparisonCriterion (Q : AlgebraRep.Resolution)
    (n : (invariantCondition h Y).admissible (pullSpacing.obj X)) (r : (pathFamily X).SegalCof)
      (w : WeakEq t)
    {F : GlobalDiagram h} {m : Mirror F} {c : CupCap.CupSystem m}
    (o : ProducesComparisons K) (s : IsLocal F) (l : DiskDescent.SingletonAgreement.{u}
        (framedDiagram Y F))
    {B : SpacedDiagram h Y} {g : (spacedReflection h Y).obj B ⟶ B}
    {v : B ⟶ pullSpacing.obj X} {z : B ⟶ realizationDiagram Y F}
    {b : S.SpacedObjects B} {d : S.SpacedObjects (realizationDiagram Y F)}
    (p : MarkedEquivalence b a v) (q : MarkedEquivalence b d z)
    (e : g ≫ v = (spacedReflection h Y).map v ≫ pullSpacingTurn t)
    (e' : g ≫ z = (spacedReflection h Y).map z ≫ realizedReflection Y m)
    (k : ReflectionEquivalence b g) (P : PointedHoms b)
    (hP : RealizesActualCups c (q.forward P)) :
    ComparisonCriterion K t (p.forward P) := by
  let M := descentCriterion S K Q
  have n' := ((invariantCondition h Y).change p.we).mpr n
  have n'' := ((invariantCondition h Y).change q.we).mp n'
  have kv := k.next p e
  have kz := k.next q e'
  refine satisfiesCriterion M n r w kv _ ?_
  rw [← M.test_transport p n' n (k.markedComparison P) (kv.markedComparison (p.forward P))
      (k.sends p e kv (fun _ => rfl)),
    M.test_transport q n' n'' (k.markedComparison P) (kz.markedComparison (q.forward P)) (k.sends q e' kz (fun _ => rfl))]
  exact M.test_of_cups o s n'' l kz _ hP

end CupDescent.CupData

namespace Collar.EquivariantModel
open CupDescent CupDescent.RealizationFunctors

universe u
variable {I : Type} {S : SpatialAlgebra.PhasePair} {R : S.Reflection}
    (M : EquivariantModel R) (h : PhaseMode) (Y : I → Manifold.Collars.OrientedManifold 2)

private theorem we_step {J : Type*} [Category* J] [HasProjections J] (X : SplitDiagram J DGCat)
    {x : J} {f : x ⟶ x} (g : Active f) (e : f = 𝟙 x) :
    WeakEq (X.map g) := by
  cases e; rw [X.map_id]; exact WeakEq.id _

theorem nice_classLabels :
    (invariantCondition h Y).admissible (pullSpacing.obj (M.classLabels h Y)) := by
  refine localSegal_pullSpacing_iff.mpr ⟨Grothendieck.ActiveLocal.isLocal ?_,
      (M.segalClasses h).pull (normalizedRealization_tight h Y).toPreservesCuts⟩
  intro i j f a
  let g := (normalizedRealization_tight h Y).active
    (Grothendieck.active_lift (preservesOrderedContexts (LabeledBoundary.ConstantBoundary h Y)).restriction f a)
  exact we_step (M.classDiagram h) g
    (((LabeledBoundary.raiseTrivialHeight h Y).raw ⋙ TermContext.normalization).map_id a.obj)

theorem smoothlyRealizable_classLabels : (pathFamily (M.classLabels h Y)).SegalCof :=
  (pathEmbeddingFamily h Y).segalCof ((M.segalCof_classes h).pull
      (normalizedRealization_tight h Y).toPreservesCuts)

open CupDescent.CupData SpatialAlgebra MirrorComparison
variable {h Y} {T : CupData.{u} h Y} [CylinderReparam.IntervalOperations]

theorem pairing_compatible {K : PathRepFunctor} (Q : AlgebraRep.Resolution)
    (o : ProducesComparisons K) (s : IsLocal (S.globalDiagram h))
    (l : DiskDescent.SingletonAgreement.{u} (framedDiagram Y (S.globalDiagram h)))
    {c : CupCap.CupSystem (R.mirror h)}
    {a : T.UnspacedObjects (M.classLabels h Y)} {b : T.SpacedObjects (M.familyLabels h Y)}
    {d : T.SpacedObjects (realizationDiagram Y (S.globalDiagram h))}
    (p : MarkedEquivalence b a (M.toClassLabels h Y))
    (q : MarkedEquivalence b d (M.toSpatialDiagram h Y))
    (k : ReflectionEquivalence b (M.reflectFamilyLabels h Y).hom)
    (P : PointedHoms b) (hp : RealizesActualCups c (q.forward P)) :
    ComparisonCriterion K (M.reflectClassLabels h Y).hom (p.forward P) :=
  span_comparisonCriterion Q (M.nice_classLabels ..) (M.smoothlyRealizable_classLabels h Y)
    (WeakEq.iso _) o s l p q
    (M.toClassLabels_square ..) (M.toSpatialDiagram_square ..) k P hp

end Collar.EquivariantModel

end

end OAI.Geometry.Skein
