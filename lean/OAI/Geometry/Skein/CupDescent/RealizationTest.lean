import OAI.Geometry.Skein.CupDescent.DescentCriterion
import OAI.Geometry.Skein.CupDescent.Reflection
import OAI.Geometry.Skein.QuantumGrading

/-!
Restricting a realization to the marked diagram preserves its cups and verifies the comparison test
on the corresponding unspaced objects.
-/

namespace OAI.Geometry.Skein.CupDescent

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG EnhancedSewing PhasedTangle Cylinder
attribute [local instance] DGCat.relativeDK
universe u

variable {I : Type} {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2}

open MirrorComparison

abbrev pullSpaced : FramedDiagram h Y ⥤ SpacedDiagram h Y := (realizeSpacedS h Y).pull DGCat

abbrev pullUnspaced : UnframedDiagram h Y ⥤ UnspacedDiagram h Y := (realizeUnspacedS h Y).pull DGCat

def pullSpacedSwap (W : FramedDiagram h Y) :
    (spacedReflection h Y).obj (pullSpaced.obj W) ⟶ pullSpaced.obj (reverseFramed.obj W) :=
  SplitDiagram.castHom (PreservesCuts.oppositePull_comm (spacedLabelsRS h Y) (leadRS h Y .spaced)
      (realizeSpacedS h Y) (realizeSpacedR h Y) W)

instance (W : FramedDiagram h Y) : IsIso (pullSpacedSwap W) := by
  unfold pullSpacedSwap; infer_instance

def restrictionComparison (E : UnframedDiagram h Y) :
    pullSpaced.obj (below.obj E) ⟶ pullSpacing.obj (pullUnspaced.obj E) :=
  SplitDiagram.castHom (PreservesCuts.pullObj_eq_of ((realizeSpacedS h Y).comp (eraseSpacingS h Y))
    ((forgetSpacingS h Y).comp (realizeUnspacedS h Y)) (realize_forgetSpacing h Y) E)

instance (E : UnframedDiagram h Y) : IsIso (restrictionComparison E) := by
  unfold restrictionComparison; infer_instance

variable {W : FramedDiagram h Y}

def reflectionMap (g : W ≅ reverseFramed.obj W) :
    (spacedReflection h Y).obj (pullSpaced.obj W) ⟶ pullSpaced.obj W :=
  pullSpacedSwap W ≫ pullSpaced.map g.inv

abbrev restrictRealization (t : ComparisonSpan W) := pullSpaced.map t.main

abbrev restrictErasure (t : ComparisonSpan W) :=
  pullSpaced.map t.forgetMap ≫ restrictionComparison t.E

lemma we_restrictRealization (t : ComparisonSpan W) : WeakEq (restrictRealization t) :=
  (realizeSpacedS h Y).homotopical_pull DGCat t.main_we

lemma we_restrictErasure (t : ComparisonSpan W) : WeakEq (restrictErasure t) :=
  WeakEq.comp ((realizeSpacedS h Y).homotopical_pull DGCat t.forgetMap_we) (WeakEq.iso _)

namespace CupData

variable {S : CupData.{u} h Y} {g : W ≅ reverseFramed.obj W} {t : ComparisonSpan W}

abbrev eraseObjects (a : S.SpacedObjects (pullSpaced.obj t.B)) :
    S.UnspacedObjects (pullUnspaced.obj t.E) :=
  post (restrictErasure t) a

theorem erasedObjects (a : S.SpacedObjects (pullSpaced.obj t.B)) :
    MarkedEquivalence a (eraseObjects a) (restrictErasure t) :=
  MarkedEquivalence.posted a (we_restrictErasure t)

structure RelatedObjects (F : CompatibleComparison t g)
    (a : S.SpacedObjects (pullSpaced.obj t.B)) where
  homClass (m : S.M) : ArrowUnit ((pullSpacing.obj (pullUnspaced.obj F.T)).obj (S.positiveObj m)).marked.dg
  rel (m : S.M) : F.link.relation (x := (realizeSpaced h Y).obj (S.positiveObj m))
    ((neg a).mark m) ((pos a).mark m) (homClass m)

namespace RelatedObjects

variable {F : CompatibleComparison t g} {a : S.SpacedObjects (pullSpaced.obj t.B)}
  (d : RelatedObjects F a)

abbrev pairDiagram (F : CompatibleComparison t g) := F.envelopingDiagram.pull (realizeSpacedS h Y)

abbrev markedPair (m : S.M) : (pairDiagram F).RelatedPair (S.positiveObj m) :=
  ⟨_, _, d.homClass m, d.rel m⟩

def toPair : neg a ⟶ (pairDiagram F).leftObj d.markedPair :=
  DiagramMarks.strict (pullSpacedSwap _) (WeakEq.iso _) (fun _ => rfl)

def realizationSpan : RightRoof (neg a) (pos a) :=
  ((pairDiagram F).upperFraction d.markedPair).pre d.toPair

def erasureSpan : RightRoof (neg a) (pos a) :=
  ((pairDiagram F).lowerFraction d.markedPair).pre d.toPair

theorem color_realizationSpan (m : S.M) : MarkedFamily.roofComponent d.realizationSpan m = 1 :=
  (MarkedFamily.roofComponent_pre (f := d.toPair) (fun _ => rfl) _ m).trans
    (MarkedFamily.roofComponent_roof ..)

theorem color_erasureSpan (m : S.M) : MarkedFamily.roofComponent d.erasureSpan m = d.homClass m :=
  (MarkedFamily.roofComponent_pre (f := d.toPair) (fun _ => rfl) _ m).trans
    (MarkedFamily.roofComponent_roof ..)

theorem agree (l : DiskDescent.SingletonAgreement.{u} W) :
    d.realizationSpan.toHomotopy = d.erasureSpan.toHomotopy := by
  unfold realizationSpan erasureSpan
  rw [RightRoof.toHomotopy_pre, RightRoof.toHomotopy_pre]
  exact congrArg (ho d.toPair ≫ ·) (l F.envelopingDiagram F.runs S.positiveObj
    (fun _ => rfl) (fun _ => rfl) d.markedPair)

theorem restrictRealization_localizedMap {b : S.SpacedObjects (pullSpaced.obj W)}
    (p : MarkedEquivalence a b (restrictRealization t))
    (c : ReflectionEquivalence b (reflectionMap g)) :
    ho p.negativeMap ≫ ho c.bar = d.realizationSpan.toHomotopy ≫ ho p.positiveMap := by
  rw [← RightRoof.toHomotopy_of c.bar]
  refine MarkedFamily.strictMarks_square _ _ _ _ (fun _ => rfl) (fun _ => rfl)
    (𝟙 (pullSpaced.obj W)) (WeakEq.id _) rfl rfl (fun m => ?_)
  rw [color_realizationSpan, MarkedFamily.roofComponent_of (f := c.bar) (fun _ => rfl)]
  exact MarkedFamily.mapsComponent_one _

abbrev positiveLeg (F : CompatibleComparison t g) := pullUnspaced.map F.positiveMap

abbrev negativeLeg (F : CompatibleComparison t g) := stageLeg h Y F.negativeMap

theorem we_negativeLeg (F : CompatibleComparison t g) : WeakEq (negativeLeg F) :=
  WeakEq.comp (WeakEq.iso _) ((realizeUnspacedS h Y).homotopical_pull DGCat F.negativeMap_we)

theorem we_positiveLeg (F : CompatibleComparison t g) : WeakEq (positiveLeg F) :=
  (realizeUnspacedS h Y).homotopical_pull DGCat F.positiveMap_we

lemma restrictErasure_say (m : S.M) : ArrowUnit.RepresentsIso
    (((negativeLeg F).app (S.field m)).obj ((neg (eraseObjects a)).mark m))
    (((positiveLeg F).app (S.field m)).obj ((pos (eraseObjects a)).mark m))
    (d.homClass m) := by
  rw [← (erasedObjects a).hit_neg, ← (erasedObjects a).hit_pos]
  exact F.link.representsIso (d.rel m)

def representingSpan : RepresentingSpan (eraseObjects a) :=
  MarkedFamily.roof (negativeLeg F) (positiveLeg F) (we_negativeLeg F)
    (we_positiveLeg F) d.homClass d.restrictErasure_say

theorem color_representingSpan (m : S.M) :
    MarkedFamily.roofComponent d.representingSpan m = d.homClass m :=
  MarkedFamily.roofComponent_roof ..

lemma restrictErasure_color (m : S.M) :
    MarkedFamily.MapsComponent ((RoofComparison.view (S.positiveObj m)).map
        (restrictionComparison F.T))
      (MarkedFamily.roofComponent d.erasureSpan m) (MarkedFamily.roofComponent
          (pullSpan d.representingSpan) m) := by
  rw [color_erasureSpan, color_lower, color_representingSpan]
  exact MarkedFamily.mapsComponent_id _

theorem restrictErasure_localizedMap :
    ho (erasedObjects a).negativeMap ≫ restrictMap (eraseObjects a) d.representingSpan.toHomotopy =
      d.erasureSpan.toHomotopy ≫ ho (erasedObjects a).positiveMap := by
  rw [← read_pullSpan]
  exact MarkedFamily.strictMarks_square _ _ _ _ (fun _ => rfl) (fun _ => rfl)
    (restrictionComparison F.T) (WeakEq.iso _) rfl rfl d.restrictErasure_color

theorem match_localizedMap (l : DiskDescent.SingletonAgreement.{u} W)
    {b : S.SpacedObjects (pullSpaced.obj W)} (p : MarkedEquivalence a b (restrictRealization t))
      (c : ReflectionEquivalence b (reflectionMap g))
    (A : MarkedComparison a) (e : (p.send A).localizedMap = ho c.bar) :
    restrictMap (eraseObjects a) d.representingSpan.toHomotopy =
      ((erasedObjects a).send A).localizedMap := by
  have := (MarkedFamily.weakEq p.positiveMap).isIso
  have := (MarkedFamily.weakEq (erasedObjects a).negativeMap).isIso
  have k : d.realizationSpan.toHomotopy = A.localizedMap := by
    rw [← cancel_mono (ho p.positiveMap), ← d.restrictRealization_localizedMap p c, ← e,
        p.localizedMap_eq]
  rw [← cancel_epi (ho (erasedObjects a).negativeMap), restrictErasure_localizedMap,
      (erasedObjects a).localizedMap_eq,
    ← d.agree l, k]

end RelatedObjects
end CupData

end

end OAI.Geometry.Skein.CupDescent

namespace OAI.Geometry.Skein.CupDescent

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG EnhancedSewing PhasedTangle Cylinder
attribute [local instance] DGCat.relativeDK
universe u

variable {I : Type} {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2}

open SpatialAlgebra MirrorComparison

abbrev realizationDiagram (Y : I → Manifold.Collars.OrientedManifold 2) (F : GlobalDiagram h) :=
  pullSpaced.obj (framedDiagram Y F)

abbrev realizedReflection (Y : I → Manifold.Collars.OrientedManifold 2) {F : GlobalDiagram h}
    (r : Mirror F) :=
  reflectionMap (mirrorIso Y r)

namespace CupData
open MirrorComparison.ReversalTest

variable {S : CupData.{u} h Y}

lemma eraseObjects_pointedHom {W : FramedDiagram h Y} {t : ComparisonSpan W}
    {a : S.SpacedObjects (pullSpaced.obj t.B)} (A : MarkedComparison a) (m : S.M) :
    pointedHom ((erasedObjects a).send A).pointedHoms m =
      imageClass (t := t) (S.i m) (S.s m) (A.pointedHoms m) :=
  PointedTarget.Map.send_comp ((S.cospan m).map (restrictErasure t))
    (S.pathTarget (pullUnspaced.obj t.E) m)
    rfl rfl (A.pointedHoms m)

abbrev markedPath (S : CupData h Y) (m : S.M) := dualityData Y (S.i m) (S.s m)

variable [CylinderReparam.IntervalOperations] {F : GlobalDiagram h} {r : Mirror F}
  {c : CupCap.CupSystem r}

structure RealizesCups {W : FramedDiagram h Y} (f : W ⟶ framedDiagram Y F)
    (c : CupCap.CupSystem r) {a : S.SpacedObjects (pullSpaced.obj W)} (P : PointedHoms a) :
      Prop where
  realizesObjects (m : S.M) : (S.markedPath m).MirrorPair f (a m)
  realizesHoms (m : S.M) : (S.markedPath m).RepresentsCup f (a m) c (P m)

abbrev RealizesActualCups (c : CupCap.CupSystem r) {a : S.SpacedObjects (realizationDiagram Y F)}
    (P : PointedHoms a) :=
  RealizesCups (𝟙 _) c P

variable {K : PathRepFunctor} {t : ComparisonSpan (framedDiagram Y F)}
    {a : S.SpacedObjects (pullSpaced.obj t.B)} {b : S.SpacedObjects (realizationDiagram Y F)}

lemma restrictRealization_realizesCups (p : MarkedEquivalence a b (restrictRealization t))
    (A : MarkedComparison a)
    (h : RealizesActualCups c (p.send A).pointedHoms) : RealizesCups t.main c A.pointedHoms where
  realizesObjects m := (S.markedPath m).mirrorPair_of_image t.main (p.hit m) (h.realizesObjects m)
  realizesHoms m := (S.markedPath m).representsCup_of_image t.main (p.hit m) rfl (h.realizesHoms m)

lemma relatedObjects_hasRealization (f : CompatibleComparison t (mirrorIso Y r))
    (u : f.HasCompatiblePathway c K)
    (A : MarkedComparison a) (h : RealizesCups t.main c A.pointedHoms) :
    ∃ d : RelatedObjects f a, HasRealization K d.representingSpan
      ((erasedObjects a).send A).pointedHoms := by
  obtain ⟨p, q⟩ := u
  choose j e l using fun m => q (S.i m) (S.s m) (a m) (A.pointedHoms m) (h.realizesObjects m) (h.realizesHoms m)
  let d : RelatedObjects f a := ⟨_, e⟩
  refine ⟨d, p, fun m => ?_⟩
  rw [spanHom_eq d.representingSpan m (j m) (d.color_representingSpan m), eraseObjects_pointedHom]
  exact l m

namespace DescentCriterion

variable {C : InvariantCondition h Y} (M : DescentCriterion C S K)

theorem test_of_cups (o : ProducesComparisons K) (s : IsLocal F)
    (n : C.admissible (realizationDiagram Y F))
    (l : DiskDescent.SingletonAgreement.{u} (framedDiagram Y F))
    (k : ReflectionEquivalence b (realizedReflection Y r)) (P : PointedHoms b)
    (h : RealizesActualCups c P) : M.Test n (k.markedComparison P) := by
  obtain ⟨t, rdy, f, _, u⟩ := o Y s r c
  have cover : ∃ a, MarkedEquivalence a b (restrictRealization t) := by
    choose a e using fun m => rdy.surj ((realizeSpaced _ _).obj (S.cospan m).src) (b m)
    exact ⟨a, we_restrictRealization t, e⟩
  obtain ⟨a, p⟩ := cover
  obtain ⟨A, eq⟩ := p.bijective.2 (k.markedComparison P)
  obtain ⟨d, v⟩ := relatedObjects_hasRealization f u A (restrictRealization_realizesCups p A (by rw [eq]; exact h))
  have n' := (C.change p.we).mpr n
  have n'' := (C.change (erasedObjects a).we).mp n'
  have w := (pathEmbeddingFamily _ _).segalCof (rdy.kReady.pull (realizeUnspacedS _ _))
  have z := d.match_localizedMap l p k A (congrArg MarkedComparison.localizedMap eq)
  exact (M.test_transport p n' n A _ eq).mp ((M.test_transport (erasedObjects a) n' n'' A _ rfl).mpr
    ((M.iff_realizable n'' w _ d.representingSpan z).mpr v))

end DescentCriterion
end CupData

end

end OAI.Geometry.Skein.CupDescent
