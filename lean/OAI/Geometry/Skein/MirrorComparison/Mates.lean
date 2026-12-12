import OAI.CategoryTheory.BigradedDG.MarkedRepresentations
import OAI.Geometry.Skein.DiskDescent
import OAI.Geometry.Skein.MirrorComparison.DualPairs

/-!
The singleton pairing criterion produces mates for the marked boundary objects.
-/

namespace OAI.Geometry.Skein.MirrorComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory OAI.CategoryTheory.DG
open EnhancedSewing PhasedTangle SpatialAlgebra Cylinder CupCap OAI.CategoryTheory.DG.DGCat
attribute [local instance] DGCat.relativeDK
open OAI.CategoryTheory.BigradedDG.MarkedRepresentation
  OAI.CategoryTheory.BigradedDG.MarkedRepresentation.MarkedFamily CylinderReparam

private lemma sent_of_representsCup {A B : DGCat} (f : A ⟶ B) {a a' b b'}
    (e : f.obj a = b) (k : b' = f.obj a')
    (m : GrassmannHomH A a a') (n : GrassmannHomH B b b')
    (h : HEq (GrassmannH.via f m) n) :
    send f e rfl m = send (𝟙 B) rfl k n := by
  subst b b'
  rw [send_id]
  exact eq_of_heq h

variable {I : Type} {Y : I → Manifold.Collars.OrientedManifold 2} {h : PhaseMode}
  {F : GlobalDiagram h} {r : Mirror F}
    {t : ComparisonSpan (framedDiagram Y F)} (b : CompatibleComparison t (mirrorIso Y r))
    (a : MirrorComparison.Color h Y Topology.Prism.unit) (s : IsLocal F)

local notation "here" => Topology.Prism.unit.point

abbrev negativeMapEdge := (a.x.get here).rev

def EnoughPairs (t : ComparisonSpan (framedDiagram Y F)) : Prop :=
  ∀ x : DecoratedTangle (negativeMapEdge a).signature, ∃ d, MirrorPair a t.main d ∧
    secondValue a t.main d here = x

variable [IntervalOperations] (c : CupSystem r)

include s in
private lemma commonTargetOfRefinement_compareComposite (R : EnoughPairs a t)
    (x : DecoratedTangle (negativeMapEdge a).signature) :
    ∃ (d : ((singletonTest a).evalDiagram t.B).src.Obj)
      (m : ((singletonTest a).evalDiagram t.B).PointedHom d)
      (z : cupTarget x .half = (compareComposite a t here).obj d),
      (compareBoth a t here).obj d = (x, x.mirror) ∧
      MirrorPair a t.main d ∧ RepresentsCup a t.main d c m ∧
      send (evaluatePair a t.main here) (evaluatePair_source ..) rfl m =
        send (𝟙 (single F (.unit (negativeMapEdge a).src))) rfl z
          (GrassmannH.pure (c.cup x .half)) := by
  obtain ⟨d, k, rfl⟩ := R x
  obtain ⟨m, lit⟩ := (unique_representsCup a t.main d c s t.main_we k).exists
  exact ⟨d, m, (k.evaluatePair_target here).symm,
    (compareBoth_obj a t here d).trans (Prod.ext rfl (k here).symm),
    k, lit, sent_of_representsCup _ _ _ _ _ lit⟩

theorem admissible (glow : b.PreservesCupClasses c) (low : DiagonalCriterion b.envelopingDiagram
      (MirrorComparison.singleton a)) (R : EnoughPairs a t) :
    AdmitsComparison s c (negativeMapEdge a) := by
  intro L x
  choose d m z k kindled lit sent using fun i => commonTargetOfRefinement_compareComposite a s c R (x i)
  obtain ⟨aligned, tuned⟩ := totality b a c glow low kindled m lit
  refine ⟨_, compareBoth a t here, compareComposite a t here, d, k, z,
    compareBoth_we _ _ _ s, compareBoth_composePair _ _ _ s, ?_⟩
  have cost : degreeShift (negativeMapEdge a) + weight a = 0 := by
    rw [negativeMapEdge, degreeShift_rev]; exact neg_add_cancel _
  refine (shift_move cost (tuned.trans ?_)).trans ?_
  · exact twist_ff _ _ (evaluateSingleton a F here)
      (evaluateSingleton_we a F here s).1 (dualComparison_evaluateSingleton a t here r)
  · exact representable_ff _ _ (evaluatePair a t.main here)
      ((t.main_we _).comp (evaluateSingleton_we _ F here s)).1
      rfl (evaluatePair_source ..) sent

end

end OAI.Geometry.Skein.MirrorComparison

namespace OAI.Geometry.Skein.MirrorComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory OAI.CategoryTheory.DG
open EnhancedSewing PhasedTangle SpatialAlgebra Cylinder CupCap OAI.CategoryTheory.DG.DGCat
attribute [local instance] DGCat.relativeDK

open DiskDescent CylinderReparam OAI.CategoryTheory.BigradedDG.MarkedRepresentation

variable {h : PhaseMode} {F : GlobalDiagram h} {r : Mirror F}

section
variable {I : Type} (Y : I → Manifold.Collars.OrientedManifold 2) (i : I)

/-- The test color, with reversed edge. -/
abbrev pointColor (e : Cylinder.Boundary h (Y i)) :
    MirrorComparison.Color h Y Topology.Prism.unit :=
  ⟨i, BoundaryPrism.stationary _ e.rev⟩

lemma enoughPairs_pointColor (e : Cylinder.Boundary h (Y i))
    (t : ComparisonSpan (framedDiagram Y F)) (sur : ∀ x, Function.Surjective (t.main.app x).obj) :
    EnoughPairs (pointColor Y i e) t := by
  intro x
  let a := pointColor Y i e
  let u : ((singletonTest a).evalDiagram (framedDiagram Y F)).src.Obj :=
    Fin.cases (ofObject x) (Fin.cases (ofObject x.mirror) (fun j => Fin.elim0 j))
  obtain ⟨d, ed⟩ := sur _ u
  change pairImage a t.main d = u at ed
  refine ⟨d, fun p => ?_, ?_⟩
  · unfold secondValue firstValue
    rw [ed]
    rfl
  · unfold secondValue
    rw [ed]
    rfl

def surfaceContexts (p q : SurfacePoints h (Y i)) : LaunchedContexts h Y :=
  ⟨.op Topology.Prism.unit, ⟨⟨1, fun _ => ⟨i, q, p⟩⟩, trivial⟩⟩

end

variable [IntervalOperations]

def HasComparison (c : CupSystem r) : Prop :=
  ∀ {I : Type} (Y : I → Manifold.Collars.OrientedManifold 2), ContainsDisks Y →
  ∃ (t : ComparisonSpan (framedDiagram Y F)) (b : CompatibleComparison t (mirrorIso Y r)),
    (∀ x, Function.Surjective (t.main.app x).obj) ∧ b.PreservesCupClasses c

def withDisks (Z : Manifold.Collars.OrientedManifold 2) :
    Option ℕ → Manifold.Collars.OrientedManifold 2
  | none => Z
  | some i => DiskDensity.Disks i

omit [IntervalOperations] in
lemma keeps_withDisks (Z : Manifold.Collars.OrientedManifold 2) :
    ContainsDisks (withDisks Z) := ⟨some, rfl⟩

theorem admissible_eye {Z : Manifold.Collars.OrientedManifold 2} (p q : SurfacePoints h Z)
    (s : IsLocal F) (c : CupSystem r)
    (blaze : HasComparison c) (day : SingletonDescent.{0} F) :
    AdmitsComparison s c (label p q) := by
  obtain ⟨t, b, sur, glow⟩ := blaze (withDisks Z) (keeps_withDisks Z)
  exact admissible b (pointColor (withDisks Z) none (label p q)) s c glow
    (litmus_diagonalCriterion (day _ (keeps_withDisks Z)) b.envelopingDiagram b.runs
      (surfaceContexts (withDisks Z) none p q) rfl rfl)
    (enoughPairs_pointColor _ _ _ _ sur)

end

end OAI.Geometry.Skein.MirrorComparison

namespace OAI.Geometry.Skein.MirrorComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory OAI.CategoryTheory.DG
open EnhancedSewing PhasedTangle SpatialAlgebra Cylinder CupCap OAI.CategoryTheory.DG.DGCat
  OAI.CategoryTheory.DG.RoofComparison
attribute [local instance] DGCat.relativeDK
open DiskDescent CylinderReparam OAI.CategoryTheory.BigradedDG.MarkedRepresentation

variable {h : PhaseMode} {F : GlobalDiagram h} {r : Mirror F}

lemma diagonalCriterion_singleton (day : VertexDescent F)
    {I : Type} (Y : I → Manifold.Collars.OrientedManifold 2) (keeps : ContainsDisks Y)
    (k : RoofPair (framedDiagram Y F)) (runs : AgreesOnDisks k)
    (a : MirrorComparison.Color h Y Topology.Prism.unit) :
    DiagonalCriterion k (MirrorComparison.singleton a) :=
  via_diagonalCriterion (k.pull singletonS) (Generation.unary Y a.i a.x)
    (fun d => day Y keeps k runs singletonS (fun _ => rfl) d)

variable [IntervalOperations]

theorem admissible_every
    (s : IsLocal F) (c : CupSystem r)
    (blaze : HasComparison c) (day : VertexDescent F)
    {Z : Manifold.Collars.OrientedManifold 2} (e : Cylinder.Boundary h Z) :
    AdmitsComparison s c e := by
  obtain ⟨t, b, sur, glow⟩ := blaze (withDisks Z) (keeps_withDisks Z)
  exact admissible b (pointColor (withDisks Z) none e) s c glow
    (diagonalCriterion_singleton day _ (keeps_withDisks Z) b.envelopingDiagram b.runs _)
    (enoughPairs_pointColor _ _ _ _ sur)

theorem hasMate
    (s : IsLocal F) (c : CupSystem r)
    (blaze : HasComparison c) (day : VertexDescent F) :
    c.HasMate :=
  fun f => mate s c (admissible_every s c blaze day _) f

end

end OAI.Geometry.Skein.MirrorComparison
