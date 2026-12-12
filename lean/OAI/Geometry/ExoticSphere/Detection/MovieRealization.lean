import OAI.Geometry.ExoticSphere.Detection.Cutting
import OAI.Geometry.ExoticSphere.Detection.SewnEvaluation
import OAI.Geometry.ExoticSphere.Detection.TraceMovies

/-!
Evaluations on the two sides respect edits of a filling and intertwine the actions of boundary
movies. The slot and seam movies give the traces in the cutting formula.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Detection.Cutting
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

set_option maxRecDepth 8192

open Skein.SeparatingCut Skein.RelativeFilling Skein.RelativeFilling.Presentation
  Skein.RelativeFilling.FreeModule Skein.Retiming
open MarkedCylinder (grading)
open CylinderOperators

open Decomposition Skein.EnhancedSewing Skein.TangleCategory
open scoped _root_.Manifold _root_.Topology

variable {r : HeightSplitting}

/-- Transport across identity between atlases. -/
def boundaryFrame (a : PhasedLink closedStage) : Frame boundary :=
  fun x => (a.link.sheet.frame x).comp
    (mfderiv (M' := closedStage.Y) boundary.atlas.I 𝓘(ℝ, Skein.Euclidean 3)
        (fun x : boundary.X => (x : closedStage.Y)) x)

def RealizesDecorations (r : HeightSplitting) : Prop :=
  ∀ a : PhasedLink closedStage, ∃ w : PhasedTangle r.positiveBoundary, w.tangle.w =
    boundaryFrame a ∧ w.phase = a.phaseFn

def RealizesDecorations.tangle (h : RealizesDecorations r) (a : PhasedLink closedStage) :
    PhasedTangle r.positiveBoundary :=
  let w := (h a).choose
  have hw : w.tangle.w = boundaryFrame a := (h a).choose_spec.1
  have hu : w.phase = a.phaseFn := (h a).choose_spec.2
  ⟨⟨boundaryFrame a,
    hw ▸ w.tangle.neat,
    hw ▸ w.tangle.collar,
    hw ▸ w.tangle.relCompact⟩,
    a.phaseFn, by
      change CompatiblePhase _ (boundaryFrame a) _ _
      rw [← hu, ← hw]; exact w.compatiblePhase, hu ▸ w.collar, hu ▸ w.compactSupport⟩

def cutTime (i : Height) : HeightRange :=
  ⟨i.val, (levels_subset_collarInterval i.prop)⟩

def cylinderEmbedding (r : HeightSplitting) (i j : Height) (x : r.positiveBoundary.movieDomain.X) :
    closedStage.X :=
  closedStage.collar (i.val + x.2.val * (j.val - i.val), x.1)

def RepresentsFilling {a b : Boundary closedStage} {α : PhasedBoundary a} {β : PhasedBoundary b}
    {W : OrientedAmbient} (f : W.X → closedStage.X)
    (p : Skein.SeparatingCut.PhasedFilling α β) (q : PhasedDiagram .lifted closedStage.ballData W) :
      Prop :=
  (∀ x, q.diagram.w x = (p.rep.frame (f x)).comp
    (mfderiv W.atlas.I 𝓘(ℝ, Skein.AmbientSpace) f x)) ∧
  q.phase = p.u ∘ f ∧
  List.Forall₂ (fun i j => j.lbl = ⟨i.link, i.deg, i.label⟩ ∧
    ∀ z ∈ Skein.closedDisk 4, f ∘ j.c =ᶠ[𝓝 z] i.port.chart)
    p.rep.slots q.diagram.list

def RespectsEdits {a b : Boundary closedStage} {α : PhasedBoundary a} {β : PhasedBoundary b}
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (f : Skein.SeparatingCut.PhasedFilling α β → V) : Prop :=
  ∀ e : GeneratingRelation α β, linearCombination f e.difference = 0

section
variable {W : OrientedAmbient} {X : Type}

structure FillingRealization {a b : Boundary closedStage} {α : PhasedBoundary a}
    {β : PhasedBoundary b}
    (form : X → PhasedDiagram .lifted closedStage.ballData W) (fee : X → Skein.Bidegree)
    (f : W.X → closedStage.X)
    (put : Skein.SeparatingCut.PhasedFilling α β → X) : Prop where
  represents (p) : RepresentsFilling f p (form (put p))
  degree_eq (p) : fee (put p) = grading.deg p.rep
  respectsEdits {V : Type} [AddCommGroup V] [Module ℂ V]
    (v : X → V) (h : RespectsRelations form v) : RespectsEdits (v ∘ put)

def EvaluationMultiple (form : X → PhasedDiagram .lifted closedStage.ballData W) (x : X) (c : ℂ)
    (y : X) :
    Prop :=
  ∀ {V : Type} [AddCommGroup V] [Module ℂ V] (v : X → V), RespectsRelations form v → v x = c • v y

end

set_option genInjectivity false

structure MovieRealization (r : HeightSplitting) where
  realizesDecorations : RealizesDecorations r
  cylinder {a b i j} : Presentation.Cylinder a b i j → PhasedFilm closedStage.ballData (realizesDecorations.tangle a) (realizesDecorations.tangle b)
  easternFilling {a i} : UpperCap a i → Skein.EnhancedSewing.PhasedFilling closedStage.ballData r.eastPiece (r.reorient (realizesDecorations.tangle a))
  westernFilling {a i} : LowerCap a i → Skein.EnhancedSewing.PhasedFilling closedStage.ballData r.westPiece (realizesDecorations.tangle a)
  realizesCylinder (a b i j) : FillingRealization PhasedFilm.toPhasedDiagram PhasedFilm.eval (cylinderEmbedding r i j) (@cylinder a b i j)
  realizesEast (a i) : FillingRealization PhasedFilling.toPhasedDiagram (fun p => p.diagram.degree)
    ((r.cutAt (cutTime i)).gluing.j ∘ r.eastPiece.toCollaredPiece.interiorInclusion) (@easternFilling a i)
  realizesWest (a i) : FillingRealization PhasedFilling.toPhasedDiagram (fun p => p.diagram.degree)
    ((r.cutAt (cutTime i)).gluing.i ∘ r.westPiece.toCollaredPiece.interiorInclusion) (@westernFilling a i)
  id (a : PhasedLink closedStage) {i j : Height} (h : i < j) : (cylinder (a.identityRep h)).Id
  comp {a b d i j k} (y : Presentation.Cylinder b d j k) (x : Presentation.Cylinder a b i j) :
    ∃ p, (cylinder y).Stacks (cylinder x) p ∧ EvaluationMultiple PhasedFilm.toPhasedDiagram (cylinder (y.glue x)) 1 p
  west {a b i j} (y : Presentation.Cylinder a b i j) (x : LowerCap a i) :
    ∃ p, Applied (cylinder y) (westernFilling x) p ∧ EvaluationMultiple PhasedFilling.toPhasedDiagram (westernFilling (y.glue x)) 1 p
  east {a b i j} (y : UpperCap b j) (x : Presentation.Cylinder a b i j) :
    ∃ (q : PhasedFilm closedStage.ballData (r.reorient (realizesDecorations.tangle b)) (r.reorient (realizesDecorations.tangle a))), ∃ p,
      (cylinder x).MapsTo q (revTime r.positiveBoundary) ∧
      q.eval = grading.deg x.rep ∧
      Applied q (easternFilling y) p ∧
      EvaluationMultiple PhasedFilling.toPhasedDiagram (easternFilling (y.glue x)) (CategoryTheory.BigradedDG.koszulSign (grading.deg y.rep) (grading.deg x.rep)) p
  westVacuum : westernFilling westVacuum = blankAt _ _ rfl
  eastVacuum : easternFilling eastVacuum = blankAt _ _ rfl

end Detection.Cutting

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Detection.Cutting
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

set_option maxRecDepth 8192

open Skein.SeparatingCut Skein.RelativeFilling Skein.RelativeFilling.Presentation
  Skein.RelativeFilling.FreeModule Skein.Retiming
open MarkedCylinder (grading)
open CylinderOperators

variable {X Y Z : Cochain} {a b : Boundary closedStage} {α : PhasedBoundary a}
  {β : PhasedBoundary b}

structure FillingEvaluation {a b : Boundary closedStage} (α : PhasedBoundary a)
    (β : PhasedBoundary b) (X : Cochain) where
  eval : PhasedFilling α β → Morita.Cohomology X
  degree (p) : Morita.Homogeneous (grading.deg p.rep) (eval p)
  respectsEdits : RespectsEdits eval

open Skein.EnhancedSewing

def FillingRealization.evaluation {W : Skein.TangleCategory.OrientedAmbient} {I : Type}
    {form : I → PhasedDiagram .lifted closedStage.ballData W} {fee : I → Skein.Bidegree}
    {f : W.X → closedStage.X}
    {put : Skein.SeparatingCut.PhasedFilling α β → I}
    (m : FillingRealization form fee f put) (v : I → Morita.Cohomology X)
    (h : RespectsRelations form v) (g : ∀ i, Morita.Homogeneous (fee i) (v i)) :
    Cutting.FillingEvaluation α β X where
  eval p := v (put p)
  degree p := m.degree_eq p ▸ g (put p)
  respectsEdits := m.respectsEdits v h

theorem RespectsEdits.postcompose {U V : Type} [AddCommGroup U] [AddCommGroup V]
    [Module ℂ U] [Module ℂ V] {u : Skein.SeparatingCut.PhasedFilling α β → U} (h : RespectsEdits u)
    (f : U →ₗ[ℂ] V) :
    RespectsEdits (fun p => f (u p)) := by
  intro e
  rw [show linearCombination (fun p => f (u p)) = f.comp (linearCombination u) from
    FreeModule.ext_basisVector (by simp),LinearMap.comp_apply,h,map_zero]

abbrev representativeMap (X : Cochain) := (Morita.representatives X).toLinearMap

namespace FillingEvaluation
variable (t : Cutting.FillingEvaluation α β X)

def postcompose (f : Morita.CohomologyMap X Y) : Cutting.FillingEvaluation α β Y where
  eval p := f (t.eval p)
  degree p := f.map_degree (t.degree p)
  respectsEdits := t.respectsEdits.postcompose f.toLinearMap

def cycle (p : Skein.SeparatingCut.PhasedFilling α β) : Cycle X (grading.deg p.rep) where
  x := representativeMap X (t.eval p)
  homogeneous := (Morita.representatives X).degree (t.degree p)
  closed := (Morita.representatives X).closed _

lemma cls (p) : (t.cycle p).classOf = t.eval p := (Morita.representatives X).class_eq _

def edit (e : GeneratingRelation α β) :
    Presentation.Primitive X (e.degree grading) (linearCombination (fun p => (t.cycle p).x)
        e.difference) :=
  ⟨0, Submodule.zero_mem _, (map_zero _).trans (t.respectsEdits.postcompose
        (representativeMap X) e).symm⟩

def primitive (p) {g} {y : X} (gy : y ∈ X.G g) {hy : X.d y = 0}
    (h : t.eval p = X.cl y hy) :
    Presentation.Primitive X g ((t.cycle p).x - y) :=
  let f := Morita.primitiveOfEq ((Morita.representatives X).degree (h.symm ▸ X.cl_G hy gy)) gy
    (((Morita.representatives X).class_eq _).trans h)
  ⟨f.val, f.degree, f.boundary⟩

variable {c : Boundary closedStage} {γ : PhasedBoundary c}

def compPrimitive (r : Cutting.FillingEvaluation α γ Z) (k : Pairing Y X Z)
    (u : Cutting.FillingEvaluation β γ Y) (t : Cutting.FillingEvaluation α β X)
    (y : Skein.SeparatingCut.PhasedFilling β γ) (x : Skein.SeparatingCut.PhasedFilling α β)
      (h : r.eval (y.glue x) = k.H.e (u.eval y) (t.eval x)) :
    Presentation.Primitive Z (grading.deg y.rep + grading.deg x.rep)
      ((r.cycle (y.glue x)).x - k.e (u.cycle y).x (t.cycle x).x) := by
  rw [← t.cls, ← u.cls] at h
  exact r.primitive (y.glue x) (k.deg (u.cycle y).homogeneous (t.cycle x).homogeneous)
    (h.trans (k.H_cl (u.cycle y).closed (t.cycle x).closed))

end FillingEvaluation

end Detection.Cutting

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

namespace Detection.Cutting
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

set_option maxRecDepth 8192

open Skein.SeparatingCut Skein.RelativeFilling Skein.RelativeFilling.Presentation
  Skein.RelativeFilling.FreeModule Skein.Retiming
open MarkedCylinder (grading)
open CylinderOperators

open Skein.EnhancedSewing Decomposition

lemma FillingEvaluation.postcompose_apply {a b : Boundary closedStage} {α : PhasedBoundary a}
    {β : PhasedBoundary b} {X Y : Cochain}
    (t : Cutting.FillingEvaluation α β X) (f : Morita.CohomologyMap X Y) (p) :
    (t.postcompose f).eval p = f (t.eval p) := rfl

theorem pullClass_point {I J : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
    {f : I → J}
    (V : Morita.OppositeAdjunction A B f) {i : I} (m : Morita.PointedLeftModule B (f i)) :
    V.pullClass m.bimodule m.point = (V.pullPointedRight m).point := rfl

namespace MovieRealization
variable {R : PhasedCategories} {r : HeightSplitting} (d : MovieRealization r)

variable (Q : FilmEvaluation closedStage.ballData R)

def cylinderEvaluation (a b : PhasedLink closedStage) (i j) :
    Cutting.FillingEvaluation (a.color i) (b.color j)
    ((R.C r.positiveBoundary).homComplex (d.realizesDecorations.tangle a)
        (d.realizesDecorations.tangle b)) :=
  (d.realizesCylinder a b i j).evaluation Q.eval (Q.respectsRelations ..) Q.degree

theorem cylinder_comp {a b c i j k} (y : Presentation.Cylinder b c j k)
    (x : Presentation.Cylinder a b i j) :
    (d.cylinderEvaluation Q a c i k).eval (y.glue x) =
      (d.cylinderEvaluation Q b c j k).eval y ⋄ (d.cylinderEvaluation Q a b i j).eval x := by
  obtain ⟨p, e, h⟩ := d.comp y x
  exact (h Q.eval (Q.respectsRelations ..)).trans
    ((one_smul ℂ _).trans (Q.comp _ _ _ e))

def boundaryEvaluation : BoundaryCycles (R.C r.positiveBoundary) d.realizesDecorations.tangle where
  cylinder := (d.cylinderEvaluation Q _ _ _ _).cycle
  edit a b i j := (d.cylinderEvaluation Q a b i j).edit
  comp y x := (d.cylinderEvaluation Q _ _ _ _).compPrimitive ((R.C _).compPair ..)
    (d.cylinderEvaluation Q _ _ _ _) (d.cylinderEvaluation Q _ _ _ _) y x (d.cylinder_comp Q y x)
  product a _ _ h :=
    (d.cylinderEvaluation Q _ _ _ _).primitive (a.identityRep h) ((R.C _).id_degree _)
      (hy := (R.C _).id_closed _) (Q.eval_id _ (d.id a h))

section
variable {Q} {H : Morita.LeftModule (R.C r.positiveBoundary)}
  (w : Skein.EnhancedSewing.FillingEvaluation Q r.westPiece H)

def westEvaluation (a : PhasedLink closedStage) (i) :
    Cutting.FillingEvaluation (PhasedBoundary.low closedStage) (a.color i)
      (H.c (d.realizesDecorations.tangle a) ()) :=
  (d.realizesWest a i).evaluation w.eval (w.respectsRelations _) w.degree

theorem west_action {a b i j} (y : Presentation.Cylinder a b i j) (x : LowerCap a i) :
    (d.westEvaluation w b j).eval (y.glue x) =
      (d.cylinderEvaluation Q a b i j).eval y ▷ (d.westEvaluation w a i).eval x := by
  obtain ⟨p, e, h⟩ := d.west y x
  exact (h w.eval (w.respectsRelations _)).trans
    ((one_smul ℂ _).trans (w.eval_action _ _ _ e))

def westCycles : WesternCycles (d.boundaryEvaluation Q) w.pointedModule where
  cycle := (d.westEvaluation w _ _).cycle
  edit a i := (d.westEvaluation w a i).edit
  action y x :=
    (d.westEvaluation w _ _).compPrimitive (H.pairLeft ..) (d.cylinderEvaluation Q _ _ _ _) (d.westEvaluation w _ _)
      y x (d.west_action w y x)
  vacuum_eq :=
    ((d.westEvaluation w _ _).cls _).trans (congrArg w.eval d.westVacuum)

end

variable {Q} {H : Morita.LeftModule (R.C r.negativeBoundary)} (s : SewnEvaluation Q)
  (e : Skein.EnhancedSewing.FillingEvaluation Q r.eastPiece H)
local notation "V" => s.reverseBoundary r

def reversedEvaluation (a : PhasedLink closedStage) (i) :
    Cutting.FillingEvaluation (a.color i) (PhasedBoundary.high closedStage)
      (H.c (r.reorient (d.realizesDecorations.tangle a)) ()) :=
  (d.realizesEast a i).evaluation e.eval (e.respectsRelations _) e.degree

def eastEvaluation (a : PhasedLink closedStage) (i) :
    Cutting.FillingEvaluation (a.color i) (PhasedBoundary.high closedStage)
      ((V).pullRight H |>.c () (d.realizesDecorations.tangle a)) :=
  (d.reversedEvaluation e a i).postcompose ((V).pullClass H)

set_option maxHeartbeats 400000 in
theorem east_action {a b i j} (y : UpperCap b j) (x : Presentation.Cylinder a b i j) :
    (d.eastEvaluation s e a i).eval (y.glue x) =
      (d.eastEvaluation s e b j).eval y ◁ (d.cylinderEvaluation Q a b i j).eval x := by
  obtain ⟨q, p, byQ, deg, ap, h⟩ := d.east y x
  have reflection : (V).functor.mapCohomology (Q.eval (d.cylinder x)) =
      Morita.opposite _ (Q.eval q) :=
    s.sewing.turn_eval r.positiveBoundary Q _ r.opposite _ _ byQ
  have k : Morita.Homogeneous (grading.deg x.rep) (Q.eval q) := deg ▸ Q.degree q
  have l : Morita.Homogeneous (grading.deg y.rep) (e.eval (d.easternFilling y)) :=
    (d.reversedEvaluation e b j).degree y
  unfold eastEvaluation
  rw [FillingEvaluation.postcompose_apply, FillingEvaluation.postcompose_apply]
  change (V).pullClass H (i := d.realizesDecorations.tangle a)
    (e.eval (d.easternFilling (y.glue x))) =
    (V).pullClass H (i := d.realizesDecorations.tangle b) (e.eval (d.easternFilling y)) ◁ Q.eval (d.cylinder x)
  rw [(V).pullClass_action H _ k l reflection, h e.eval (e.respectsRelations _), map_smul,
      e.eval_action _ _ _ ap]

def eastCycles : EasternCycles (d.boundaryEvaluation Q) ((V).pullPointedRight e.pointedModule) where
  cycle := (d.eastEvaluation s e _ _).cycle
  edit a i := (d.eastEvaluation s e a i).edit
  action y x :=
    (d.eastEvaluation s e _ _).compPrimitive (((V).pullRight H).pairRight ..)
      (d.eastEvaluation s e _ _) (d.cylinderEvaluation Q _ _ _ _) y x (d.east_action s e y x)
  vacuum_eq := by
    refine ((d.eastEvaluation s e _ _).cls _).trans ?_
    unfold eastEvaluation
    rw [FillingEvaluation.postcompose_apply]
    have h :=
      congrArg ((V).pullClass H (i := d.realizesDecorations.tangle emptyDecoration))
        (congrArg e.eval d.eastVacuum)
    exact h.trans (pullClass_point (V) (i := d.realizesDecorations.tangle emptyDecoration)
        e.pointedModule)

end MovieRealization

end Detection.Cutting

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Detection.Cutting
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

set_option maxRecDepth 8192

open Skein.SeparatingCut Skein.RelativeFilling Skein.RelativeFilling.Presentation
  Skein.RelativeFilling.FreeModule Skein.Retiming
open MarkedCylinder (grading)
open CylinderOperators

open Skein.EnhancedSewing Decomposition

namespace MovieRealization
variable {R : PhasedCategories} {r : HeightSplitting} (d : MovieRealization r)

def traceMovie (i : SeamTori.TorusFactor) :
    TraceMovie closedStage.ballData (s := r.positiveBoundary) emptyTangle where
  movie := d.cylinder (traceCylinder i)
  degree_zero := ((d.realizesCylinder ..).degree_eq _).trans
    (Insertion.degree_atHeight MarkedCylinder.orientation MarkedCylinder.preservesIdentity i _ _ grading)

def traceMovies : TraceMovies closedStage.ballData (s := r.positiveBoundary) emptyTangle where
  slot j := d.traceMovie (.slot j)
  seam i := d.traceMovie (.seam i)

variable (Q : FilmEvaluation closedStage.ballData R)

theorem evaluate_traceMovie (i : SeamTori.TorusFactor) :
    (d.boundaryEvaluation Q).traceClass i = (d.traceMovie i).evaluate Q :=
  Morita.DegreeZeroClass.ext ((d.cylinderEvaluation Q _ _ _ _).cls (traceCylinder i))

theorem traces :
    (d.boundaryEvaluation Q).traces = d.traceMovies.traces Q :=
  congrArg₂ Traces.mk
    (funext fun j => d.evaluate_traceMovie Q (.slot j))
    (funext fun i => d.evaluate_traceMovie Q (.seam i))

set_option genInjectivity false

structure CutWithRelations {I : Type} {A : Morita.IndexedCategory I} {i : I} (t : Traces A i)
    (n : Morita.PointedRightModule A i) (k : Morita.PointedLeftModule A i) extends CutMap
      (t.markedPairing n k) where
  east : t.EastRelation n
  west : t.WestRelation k

variable {Q} (s : SewnEvaluation Q)
variable {p : SeamDecomposition r} {b : BarDecomposition p} {c : CapDecomposition b}
    {o : WestComplement p} {a : WestPages o} {t : CompressedPages a}

def cutWithRelations (e : EastCharts c) (w : WestCharts t) :
    CutWithRelations (d.traceMovies.traces Q) (s.eastModule e) (s.westModule w) := by
  rw [← d.traces Q]
  let east : EasternCycles (d.boundaryEvaluation Q) (s.eastModule e) :=
    d.eastCycles s (s.east e).toFillingEvaluation
  let west : WesternCycles (d.boundaryEvaluation Q) (s.westModule w) :=
    d.westCycles (s.west w).toFillingEvaluation
  exact ⟨cut east west, (trace_relations east west).1, (trace_relations east west).2⟩

end MovieRealization

end Detection.Cutting

end

end OAI.Geometry.ExoticSphere
