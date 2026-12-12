import OAI.CategoryTheory.BigradedDG.BinaryContexts
import OAI.CategoryTheory.BigradedDG.DiagonalCriterion
import OAI.CategoryTheory.BigradedDG.GraphBimodule
import OAI.Geometry.ExoticSphere.Excision.BinaryTransport
import OAI.Geometry.Skein.DualityTests

/-!
Evaluation of a reversed pair factors through the separate evaluations and the composition map.
-/

namespace OAI.Geometry.Skein.MirrorComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory OAI.CategoryTheory.DG
open EnhancedSewing PhasedTangle SpatialAlgebra Cylinder CupCap OAI.CategoryTheory.DG.DGCat
attribute [local instance] DGCat.relativeDK
open OAI.CategoryTheory.DG.MarkedDG (strict strict_comp strict_tensor)

variable {h : PhaseMode} {P : Topology.Prism} {F : GlobalDiagram h}

variable {b : Bool → SpatialAlgebra.Color (allSignatures h) P}
  {c : SpatialAlgebra.Color (allSignatures h) P}

lemma onset_evaluateHead (s : IsLocal F) (m : SpatialAlgebra.OperationFamily b c) (p : P) :
    s.labeledPair m ≫ strict (evaluateHead F c p) =
      strict (evaluateHead F (b false) p ⊗ₘ evaluateHead F (b true) p) ≫ s.pair (m.op p) := by
  erw [strict_tensor, ← cancel_epi
      (strict (enterFiber F (b false)) ⊗ₘ strict (enterFiber F (b true))),
    ← s.fiberPair_enter_assoc, ← strict_comp, enter_evaluateHead,
    ExoticSphere.Excision.Monodromy.sample_pair]
  rw [← assoc, tensorHom_comp_tensorHom, ← strict_comp, ← strict_comp, enter_evaluateHead,
      enter_evaluateHead]

lemma split_eval_pair (s : IsLocal F) (m : SpatialAlgebra.OperationFamily b c) (p : P)
    {x : Index (allSignatures h)}
    {l : x ⟶ SpatialAlgebra.singleton (b false)} {r : x ⟶ SpatialAlgebra.singleton (b true)}
      (cut : Cuts l r)
    {st : x ⟶ SpatialAlgebra.singleton c} (ast : Active st)
    (w : x ⟶ binaryArrow b) (aw : Active w)
    (wl : w ≫ BinaryArrow.lhs b = l) (wr : w ≫ BinaryArrow.rhs b = r)
    (ws : w ≫ BinaryArrow.arrow m = st) :
    strict ((labelledDiagram F).split cut ≫ (evaluateHead F (b false) p ⊗ₘ evaluateHead F
          (b true) p)) ≫
        s.pair (m.op p) =
      strict ((labelledDiagram F).map ast ≫ evaluateHead F c p) := by
  subst st
  have hp := (labelledDiagram F).natural cut (BinaryArrow.cuts b) aw
    (Active.id _) (Active.id _)
    (wl.trans (comp_id _).symm) (wr.trans (comp_id _).symm)
  rw [SplitDiagram.map_id, SplitDiagram.map_id, id_tensorHom_id, comp_id] at hp
  rw [strict_comp, assoc, ← onset_evaluateHead s m p, ← hp, strict_comp, assoc,
      s.labeledPair_pre_assoc,
    (labelledDiagram F).map_comp aw (BinaryArrow.active m), strict_comp, strict_comp, assoc]

end

end OAI.Geometry.Skein.MirrorComparison

namespace OAI.Geometry.Skein.MirrorComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory OAI.CategoryTheory.DG
open EnhancedSewing PhasedTangle SpatialAlgebra Cylinder CupCap OAI.CategoryTheory.DG.DGCat
attribute [local instance] DGCat.relativeDK
open OAI.CategoryTheory.DG.MarkedDG (strict)
open OAI.CategoryTheory.BigradedDG.MarkedRepresentation.SplitIndices CylinderReparam

variable {I : Type} {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2}
  {P : Topology.Prism}

lemma reversalIso_cut (x : Generation.CylinderTerms h Y P) (k : x.obj.Pos) :
    (IndexedBoundary.directOperationFunctor h Y).map (includeFiber.map (Generation.cut x k)) =
      projectComponent ((IndexedBoundary.directOperationFunctor h Y).obj (includeFiber.obj x)) k :=
  Index.ext rfl fun _ => Composition.operation_var (Generation.inputs x) k

variable (a : MirrorComparison.Color h Y P) {F : GlobalDiagram h}

lemma redraw_stack :
    pairMap a.x.rev a.x ≫ BinaryArrow.arrow (binaryOperation (a := a.x.rev) (b := a.x) rfl .half) =
      (IndexedBoundary.directOperationFunctor h Y).map (singletonTest a).arrow :=
  Index.ext rfl fun _ => verticalComposition (a := a.x.rev) (b := a.x) rfl .half

abbrev composePair (s : IsLocal F) (p : P) :=
  s.pair (OrderedStack.join (a := (a.x.get p).rev) (b := a.x.get p) rfl .half).op

abbrev splitReverse (B : FramedDiagram h Y) :=
  B.split (firstProjection_cuts a).flip

abbrev evaluateBoth (F : GlobalDiagram h) (p : P) :=
  splitReverse a (framedDiagram Y F) ≫ (evaluateSingleton (reversedColor a) F p ⊗ₘ evaluateSingleton
      a F p)

lemma evaluateBoth_composePair (s : IsLocal F) (p : P) :
    strict (evaluateBoth a F p) ≫ composePair a s p =
      strict (((singletonTest a).evalDiagram (framedDiagram Y F)).arrow ≫ evaluateSingleton
          (doubledColor a) F p) :=
  split_eval_pair s (binaryOperation (a := a.x.rev) (b := a.x) rfl .half) p
    ((contextProjection Y).cuts (firstProjection_cuts a).flip)
    ((contextProjection Y).active (singletonTest a).active)
    (pairMap a.x.rev a.x) (active_pairMap _ _)
    ((pairMap_l a.x.rev a.x).trans (reversalIso_cut (Generation.pair Y a.i a.x.rev a.x)
          (0 : Fin 2)).symm)
    ((pairMap_r a.x.rev a.x).trans (reversalIso_cut (Generation.pair Y a.i a.x.rev a.x)
          (1 : Fin 2)).symm)
    (redraw_stack a)

lemma evaluateBoth_we (s : IsLocal F) (p : P) : WeakEq (evaluateBoth a F p) :=
  WeakEq.comp
    (s.labelledDiagram.segal ((contextProjection Y).cuts (firstProjection_cuts a).flip))
    ((evaluateSingleton_we _ _ _ s).tensor (evaluateSingleton_we _ _ _ s))

lemma play_cut (x : Generation.CylinderTerms h Y P) (k : x.obj.Pos)
    (n : ObjectTuple ((IndexedBoundary.directOperationFunctor h Y).obj (includeFiber.obj x))) :
    actOnObjects ((IndexedBoundary.directOperationFunctor h Y).map
        (includeFiber.map (Generation.cut x k))) n =
      (n k).singleton := by rw [reversalIso_cut]; rfl

lemma evaluateBoth_obj (F : GlobalDiagram h) (p : P)
    (x : ((singletonTest a).evalDiagram (framedDiagram Y F)).src.Obj) :
    (evaluateBoth a F p).obj x = (backObject a F x p, firstProjectionObject a F x p) := by
  refine Prod.ext ?_ ?_
  · exact congrArg (evaluateHead F a.x.rev.color p).obj
      (play_cut (Generation.pair Y a.i a.x.rev a.x) (0 : Fin 2) x)
  · exact congrArg (evaluateHead F a.x.color p).obj
      (play_cut (Generation.pair Y a.i a.x.rev a.x) (1 : Fin 2) x)

end

end OAI.Geometry.Skein.MirrorComparison

namespace OAI.Geometry.Skein.MirrorComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory OAI.CategoryTheory.DG
open EnhancedSewing PhasedTangle SpatialAlgebra Cylinder CupCap OAI.CategoryTheory.DG.DGCat
attribute [local instance] DGCat.relativeDK

open OAI.CategoryTheory.BigradedDG.MarkedRepresentation

section
variable {I : Type} {A B D T : DGCat} {x : I → D.Obj}

private lemma fork_congr {p q : D ⟶ T ⊗ opp.obj T} (e : p = q)
    {m : ∀ i, GrassmannHomH T (p.obj (x i)).2 (p.obj (x i)).1}
    {n : ∀ i, GrassmannHomH T (q.obj (x i)).2 (q.obj (x i)).1}
    (h : ∀ i, HEq (m i) (n i)) :
    MarkedFamily.diagonal p m = MarkedFamily.diagonal q n := by
  cases e
  rw [show m = n from funext (fun i => eq_of_heq (h i))]

abbrev reverseTarget (p : D ⟶ B ⊗ A) :=
  p ≫ (𝟙 B ⊗ₘ opInvolution.step A)

lemma fork_rot (p : D ⟶ B ⊗ A) (l : opp.obj A ⟶ T) (r : B ⟶ T)
    (m : ∀ i, GrassmannHomH T (l.obj (p.obj (x i)).2) (r.obj (p.obj (x i)).1)) :
    MarkedFamily.diagonal (x := x) (Lift.reach (reverseTarget p) l r) m =
      MarkedFamily.diagonal (p ≫ (r ⊗ₘ rotate l)) m := by
  refine fork_congr ?_ (fun _ => .rfl)
  unfold Lift.reach reverseTarget rotate
  rw [assoc, tensorHom_comp_tensorHom, id_comp]

end

variable {I J : Type} {h : PhaseMode} {Y : J → Manifold.Collars.OrientedManifold 2}

section
variable {P : Topology.Prism} (a : MirrorComparison.Color h Y P) {W : FramedDiagram h Y}
    {t : ComparisonSpan W} {g : W ≅ reverseFramed.obj W}

abbrev dualComparison (a : MirrorComparison.Color h Y P) (t : ComparisonSpan W)
    (g : W ≅ reverseFramed.obj W) :=
  splitDualPair a t.B ≫ (t.main.app (MirrorComparison.singleton a) ⊗ₘ rotate
      ((t.i g).app (MirrorComparison.singleton a)))

lemma eclipse (b : CompatibleComparison t g) (low : DiagonalCriterion b.envelopingDiagram
      (MirrorComparison.singleton a))
    {x : I → ((singletonTest a).evalDiagram t.B).src.Obj}
    (c : ∀ i, b.RelatedIso a (x i)) :
    ∃ aligned, MarkedFamily.Same
      (MarkedFamily.diagonal (x := x) (b.comparisonPair a) (fun i => GrassmannH.pure (c i).val.val))
      (MarkedFamily.twist (dualComparison a t g) aligned) := by
  have eq :=
    low (reverseTarget (splitDualPair a t.B)) x (fun i => (c i).val) (fun i => (c i).property)
  refine ⟨fun i => b.link.match_up (c i).property, ?_⟩
  unfold CommonTarget.comparisonPair MarkedFamily.twist dualComparison
  rw [← fork_rot, ← fork_rot]
  exact eq

end

open CylinderReparam

variable {F : GlobalDiagram h} [IntervalOperations] {r : Mirror F}
    {t : ComparisonSpan (framedDiagram Y F)} (b : CompatibleComparison t (mirrorIso Y r))
    (a : MirrorComparison.Color h Y Topology.Prism.unit)

abbrev markedRepresentable (a : MirrorComparison.Color h Y Topology.Prism.unit)
    (t : ComparisonSpan (framedDiagram Y F))
    {x : I → ((singletonTest a).evalDiagram t.B).src.Obj}
    (m : ∀ i, ((singletonTest a).evalDiagram t.B).PointedHom (x i)) :=
  MarkedFamily.representable (x := x) ((singletonTest a).evalDiagram t.B).arrow
    ((singletonTest a).evalDiagram t.B).basepoint m

lemma totality (c : CupSystem r) (glow : b.PreservesCupClasses c)
    (low : DiagonalCriterion b.envelopingDiagram (MirrorComparison.singleton a))
    {x : I → ((singletonTest a).evalDiagram t.B).src.Obj}
    (kindled : ∀ i, MirrorPair a t.main (x i))
    (m : ∀ i, ((singletonTest a).evalDiagram t.B).PointedHom (x i))
    (lit : ∀ i, RepresentsCup a t.main (x i) c (m i)) :
    ∃ aligned, MarkedFamily.Same
      ((markedRepresentable a t m).shift (weight a))
      (MarkedFamily.twist (dualComparison a t (mirrorIso Y r)) aligned) := by
  obtain ⟨f, hf, warm⟩ := glow a
  choose coal effect using fun i => warm (x i) (m i) (kindled i) (lit i)
  obtain ⟨z, k⟩ := eclipse a b low coal
  refine ⟨z, MarkedFamily.Same.trans ?_ k⟩
  let iso := asIso f
  exact ⟨iso, fun i => eq_of_heq (effect i)⟩

end

end OAI.Geometry.Skein.MirrorComparison

namespace OAI.Geometry.Skein.MirrorComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory OAI.CategoryTheory.DG
open EnhancedSewing PhasedTangle SpatialAlgebra Cylinder CupCap OAI.CategoryTheory.DG.DGCat
attribute [local instance] DGCat.relativeDK

open OAI.CategoryTheory.BigradedDG.MarkedRepresentation
open OAI.CategoryTheory.DG.MarkedDG (strict)
variable {I : Type} {Y : I → Manifold.Collars.OrientedManifold 2} {h : PhaseMode}
  {F : GlobalDiagram h} {P : Topology.Prism}

abbrev compareBoth (a : MirrorComparison.Color h Y P) (t : ComparisonSpan (framedDiagram Y F))
    (p : P) :=
  t.main.app (singletonTest a).src ≫ evaluateBoth a F p

abbrev compareComposite (a : MirrorComparison.Color h Y P) (t : ComparisonSpan (framedDiagram Y F))
    (p : P) :=
  ((singletonTest a).evalDiagram t.B).arrow ≫ evaluatePair a t.main p

variable (a : MirrorComparison.Color h Y P) (t : ComparisonSpan (framedDiagram Y F)) (p : P)

lemma compareBoth_we (s : IsLocal F) : WeakEq (compareBoth a t p) :=
  (t.main_we _).comp (evaluateBoth_we a s p)

lemma compareBoth_composePair (s : IsLocal F) :
    strict (compareBoth a t p) ≫ composePair a s p = strict (compareComposite a t p) := by
  unfold compareBoth compareComposite evaluatePair
  rw [MarkedDG.strict_comp, assoc, evaluateBoth_composePair, ← MarkedDG.strict_comp, ← assoc,
      ← assoc]
  exact congrArg _ (congrArg (· ≫ evaluateSingleton (doubledColor a) F p)
      ((singletonTest a).map t.main).comm.symm)

lemma compareBoth_obj (x : ((singletonTest a).evalDiagram t.B).src.Obj) :
    (compareBoth a t p).obj x = (secondValue a t.main x p, firstValue a t.main x p) :=
  evaluateBoth_obj a F p _

abbrev compareSingleton := t.main.app (MirrorComparison.singleton a) ≫ evaluateSingleton a F p

lemma compareBoth_splitReverse :
    compareBoth a t p = splitReverse a t.B ≫ (compareSingleton (reversedColor a) t p ⊗ₘ
        compareSingleton a t p) := by
  unfold compareBoth evaluateBoth splitReverse
  erw [t.main.split_assoc, tensorHom_comp_tensorHom]; rfl

lemma rotate_pre {A B C : DGCat} (f : A ⟶ B) (g : opp.obj B ⟶ C) :
    rotate (opp.map f ≫ g) = f ≫ rotate g := by
  unfold rotate
  erw [opp.map_comp, opInvolution.natural_assoc]

lemma dualComparison_negativeMap (r : Mirror F) :
    rotate ((t.i (mirrorIso Y r)).app (MirrorComparison.singleton a)) ≫
      opp.map (evaluateSingleton a F p) =
      compareSingleton (reversedColor a) t p ≫ CupSystem.reflectFun r (a.x.get p).rev := by
  change rotate (opp.map (t.main.app (MirrorComparison.singleton (reversedColor a))) ≫
    (mirrorIso Y r).inv.app (MirrorComparison.singleton a)) ≫ _ = _
  erw [rotate_pre, assoc, evaluationSquare a r p]
  exact (assoc _ _ _).symm

lemma dualComparison_splitReverse : splitDualPair a t.B = splitReverse a t.B ≫ (β_ _ _).hom :=
  t.B.flip (firstProjection_cuts a).flip

lemma dualComparison_evaluateSingleton (r : Mirror F) :
    dualComparison a t (mirrorIso Y r) ≫ (evaluateSingleton a F p ⊗ₘ opp.map
        (evaluateSingleton a F p)) =
      compareBoth a t p ≫ pairWithOpposite (CupSystem.reflectFun r (a.x.get p).rev) := by
  unfold dualComparison
  erw [assoc, tensorHom_comp_tensorHom, dualComparison_negativeMap, compareBoth_splitReverse,
      dualComparison_splitReverse]
  unfold pairWithOpposite
  rw [assoc, assoc (splitReverse a t.B), ← BraidedCategory.braiding_naturality, ← assoc (_ ⊗ₘ _),
    tensorHom_comp_tensorHom, comp_id]

end

end OAI.Geometry.Skein.MirrorComparison
