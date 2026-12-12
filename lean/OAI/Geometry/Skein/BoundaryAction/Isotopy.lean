import OAI.Geometry.Skein.BoundaryAction.Families
import OAI.Geometry.Skein.CylinderMovie.MovieWeights

/-!
Transport through successive segments of a boundary isotopy gives compatible movies at either end.
-/

namespace OAI.Geometry.Skein.BoundaryAction

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting
open Function Set Filter _root_.Topology

open EnhancedSewing hiding chargeDifference
open FramedFamily hiding derivAt
open BallGerm CylinderMovie PhasedTangle Skein TangleCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {r : PhasedCategories} {K : BallOperations} {R : FilmEvaluation K r}
variable {W : Manifold.Collars.CompactPiece 3} {h : PhaseMode}
  {H : Morita.LeftModule (r.C (boundarySite h W))}
variable {x y z : EnhancedSewing.PhasedTangle (boundarySite h W)}

variable [HasMovieOperations] {P : GradedEvaluation R}

lemma BoundaryEvaluation.moves (T : BoundaryEvaluation P W H)
    {x : ℝ → EnhancedSewing.PhasedTangle (boundarySite h W)}
    {w : ∀ p, Sheet K (x p)} (hw : SheetFamily FramedFamily.R unitIntervalSet w)
    {a : ∀ p, WireMovie K (x p) y} (ha : PictureFamily FramedFamily.R unitIntervalSet a) :
    P.evaluate (a 0) ▷ T.eval (w 0) = P.evaluate (a 1) ▷ T.eval (w 1) := by
  obtain ⟨_, _, _, h, j, m⟩ := hw.insertions_at_endpoints ha
  exact (T.eval_inserted h).symm.trans (((T.sheetEvaluation _).honest.motion m).trans (T.eval_inserted j))

namespace MovieComposition

omit [HasMovieOperations] in
lemma eased (t) : transition t ∈ unitIntervalSet :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma moves (T : BoundaryEvaluation P W H) {x : ℝ → EnhancedSewing.PhasedTangle (boundarySite h W)}
    {w : ∀ p, Sheet K (x p)} (hw : SheetFamily FramedFamily.R unitIntervalSet w)
    (a : ∀ p ∈ unitIntervalSet, WireMovie K (x p) y)
    (ha : PictureFamily FramedFamily.R unitIntervalSet (fun t => a (transition t) (eased t))) :
    P.evaluate (a 0 zero01) ▷ T.eval (w 0) = P.evaluate (a 1 one01) ▷ T.eval (w 1) := by
  let g (p : unitIntervalSet) := P.evaluate (a p p.2) ▷ T.eval (w p)
  have h : g ⟨_, eased 0⟩ = g ⟨_, eased 1⟩ := T.moves (hw.reparam transition_change) ha
  change g ⟨_, zero01⟩ = g ⟨_, one01⟩
  simpa only [transition_zero, transition_one] using h

variable {A : PhasedSite h} {x : ℝ → EnhancedSewing.PhasedTangle A}
  (hx : DecoratedTangleFamilyOn FramedFamily.R unitIntervalSet (decoratedTangle ∘ x))

def segment (p q : ℝ) (hp : p ∈ unitIntervalSet) (hq : q ∈ unitIntervalSet) :
    ObjectPath (decoratedTangle (x p)) (decoratedTangle (x q)) :=
  ⟨_,by simp [lerp],by simp [lerp],
    hx.reparam (lerp_mem_unitInterval .refl (.const _ hp) (.const _ hq))⟩

omit [HasMovieOperations] in
private lemma jext {x y : EnhancedSewing.PhasedTangle A} (j k : ObjectPath (decoratedTangle x)
      (decoratedTangle y))
    (e : ∀ t, j.curve t = k.curve t) : j = k := by
  cases j; cases k; cases funext e; rfl

lemma seg_idle (K : BallOperations) (p : ℝ) (hp : p ∈ unitIntervalSet) :
    (segment hx _ _ hp hp).trace K = idle K (decoratedTangle (x p)) := by
  have e : segment hx _ _ hp hp = .constant _ := by
    refine jext _ _ fun t => ?_
    exact congrArg (decoratedTangle ∘ x) (by unfold lerp; ring : lerp t p p = p)
  rw [e, pathTrace_const]

abbrev wireMovieOfFamily (K : BallOperations) : WireMovie K (x 0) (x 1) :=
  (segment hx _ _ zero01 one01).trace K

lemma prefix_roll (K : BallOperations) :
    PictureFamily FramedFamily.R unitIntervalSet (fun t => (segment hx _ _ zero01 (eased t)).trace K) :=
  .trace K (hx.reparam (lerp_mem_unitInterval second (.const _ zero01) (transition_change.comp first)))

lemma suffix_roll (K : BallOperations) :
    PictureFamily FramedFamily.R unitIntervalSet (fun t => (segment hx _ _ (eased t) one01).trace K) :=
  .trace K (hx.reparam (lerp_mem_unitInterval second (transition_change.comp first) (.const _ one01)))

end MovieComposition

open MovieComposition

namespace MovieComposition

variable {A B C : PhasedSite h}

lemma pair_idle (K : BallOperations) (e : BinaryOp A B C) (x : EnhancedSewing.PhasedTangle A)
    (y : EnhancedSewing.PhasedTangle B) :
    pairWire e (idle K (decoratedTangle x)) (idle K (decoratedTangle y)) =
      idle K (decoratedTangle (e.obj x y)) :=
  (placeUnary_slotR _ _ _).symm.trans (placeUnary_idle ..)

omit [HasMovieOperations] in
lemma pair_wide (e : BinaryOp A B C) {x : ℝ → EnhancedSewing.PhasedTangle A}
    {y : ℝ → EnhancedSewing.PhasedTangle B}
    (hx : DecoratedTangleFamilyOn FramedFamily.R unitIntervalSet (decoratedTangle ∘ x))
    (hy : DecoratedTangleFamilyOn FramedFamily.R unitIntervalSet (decoratedTangle ∘ y)) :
    DecoratedTangleFamilyOn FramedFamily.R unitIntervalSet (fun t => decoratedTangle (e.obj (x t) (y t))) :=
  (InsertionFamilyOn.const (phasedBinary e)).insert_familyOn (Q := FramedFamily.R) .refl
    (show IsCompact unitIntervalSet from isCompact_Icc)
    (fun t => both (decoratedTangle (x t)) (decoratedTangle (y t)))
    (by intro i; cases i; exact hx; exact hy)

lemma arrives (T : BoundaryEvaluation P W H) (e : BinaryOp B A (boundarySite h W))
    (y : EnhancedSewing.PhasedTangle B)
    {x : ℝ → EnhancedSewing.PhasedTangle A} {w : ∀ p, Sheet K (e.obj y (x p))}
    (hw : SheetFamily FramedFamily.R unitIntervalSet w)
    (hx : DecoratedTangleFamilyOn FramedFamily.R unitIntervalSet (decoratedTangle ∘ x)) :
    T.eval (w 1) = P.evaluate (rightWire e y (wireMovieOfFamily hx K)) ▷ T.eval (w 0) := by
  have : T2Space FramedFamily.R.X := inferInstanceAs (T2Space ℝ)
  have eq := moves T hw (y := e.obj y (x 1))
    (fun _ hp => rightWire e y ((segment hx _ _ hp one01).trace K))
    (.placeBinary (.const _) (suffix_roll hx K) (.const (phasedBinary e))
      (show IsCompact unitIntervalSet from isCompact_Icc))
  rw [seg_idle, rightWire, rightWire, pair_idle, P.idle, Morita.one_leftAction] at eq
  exact eq.symm

lemma departs (T : BoundaryEvaluation P W H) (e : BinaryOp A.minus B (boundarySite h W))
    (y : EnhancedSewing.PhasedTangle B)
    {x : ℝ → EnhancedSewing.PhasedTangle A} {w : ∀ p, Sheet K (e.obj (x p).minus y)}
    (hw : SheetFamily FramedFamily.R unitIntervalSet w)
    (hx : DecoratedTangleFamilyOn FramedFamily.R unitIntervalSet (decoratedTangle ∘ x)) :
    T.eval (w 0) = P.evaluate (leftWire e y (reflectWire (wireMovieOfFamily hx K))) ▷ T.eval (w 1) := by
  have : T2Space FramedFamily.R.X := inferInstanceAs (T2Space ℝ)
  have eq := moves T hw (y := e.obj (x 0).minus y)
    (fun _ hp => leftWire e y (reflectWire ((segment hx _ _ zero01 hp).trace K)))
    (.placeBinary (prefix_roll hx K).mirror (.const _) (.const (phasedBinary e))
      (show IsCompact unitIntervalSet from isCompact_Icc))
  have mi : reflectWire (idle K (decoratedTangle (x 0))) = idle K (decoratedTangle (x 0).minus) :=
    mirror_idle ..
  rw [seg_idle, mi, leftWire, pair_idle, P.idle, Morita.one_leftAction] at eq
  exact eq

end MovieComposition

end

end OAI.Geometry.Skein.BoundaryAction
