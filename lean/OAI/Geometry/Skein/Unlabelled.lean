import OAI.Geometry.ExoticSphere.CapEvaluation
import OAI.Geometry.Skein.FillingDegree

/-!
Glue two arc fillings with no input balls and extend them by the empty exterior. Localization in a
ball computes the evaluation and its degree.
-/

namespace OAI.Geometry.Skein.Unlabelled

open scoped ContDiff _root_.Manifold _root_.Topology Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Skein SeparatingCut Sector Sector.Region
open DiskReading BallSplitting BallSplitting.Substitution BallSplitting.Substitution.BallExterior

variable {S : Ambient} {A B C : Region S}

abbrev Filling (A : Region S) := {p : Region.Filling A // p.slots = []}

namespace Filling

def move (m : PositiveDiffeomorph S) (h : m.SupportedIn A.freeRegion) (p : Unlabelled.Filling A) :
    Unlabelled.Filling A :=
  ⟨p.val.push m h, by simp [p.prop]⟩

lemma puncturedRegion_eq_carrier (p : Unlabelled.Filling A) :
    p.val.puncturedRegion = A.carrier := by
  rw [Filling.puncturedRegion, p.prop, holes_nil, sdiff_empty]

def glue (w : Gluing A B C) (p : Unlabelled.Filling A) (q : Unlabelled.Filling B) :
    Unlabelled.Filling C :=
  ⟨w.glueFilling p.val q.val, by simp [p.prop, q.prop]⟩

end Filling

variable (f : EmbeddedBall S.orientation) (L : FramedLink)

/-- Cut in a ball, frames on its exterior agree with those of `t` (t is in `unmarked` form, all
through the ball, but we only use its exterior). -/
abbrev WithFixedExterior (t : Unlabelled.Filling A) := {p : Unlabelled.Filling A //
  BallCut p.val [] [] f L ∧ EqOn p.val.frame t.val.frame (A.carrier \ f.inside)}

abbrev ballEvaluation {f : EmbeddedBall S.orientation} {L : FramedLink} {t : Unlabelled.Filling A}
    (p : WithFixedExterior f L t) :=
  p.prop.1.innerFilling.list.evaluation

end

end OAI.Geometry.Skein.Unlabelled

namespace OAI.Geometry.Skein.Unlabelled

open Function Set Filter Manifold.PartialDiffeomorph
open scoped _root_.Manifold _root_.Topology ContDiff Function Real DirectSum
noncomputable section

open Skein SeparatingCut ExoticSphere.ParallelCore Sector Sector.Region
open DiskReading CoreLoop CoreLoop.ClosedEvaluation
open ExoticSphere.CapEvaluation ExoticSphere.CapEvaluation.DegreeZero
open ExoticSphere.SectorClosure (emptyProfile pairedProfile semicircle)
open Sector.Meridian Sector.Meridian.Arc Sector.Meridian.Transport
  Sector.Meridian.Transport.Bidegree
open BallSplitting BallSplitting.Substitution

private def tubeExterior {S : Ambient} (T : FramedTube S.X) (p : ℝ) (h : p < 1) : Region S :=
  (fullSlice S).piece.complement (tubeRegion T p h)

private theorem trivialBoundary_exterior {S : Ambient} {T : FramedTube S.X} {p : ℝ} {h : p < 1} :
    TrivialBoundary (tubeExterior T p h) :=
  TrivialBoundary.idle

private theorem gluesTo_full {S : Ambient} (T : FramedTube S.X) (p : ℝ) (h : p < 1) :
    Region.Gluing (tubeRegion T p h) (tubeExterior T p h) (fullSlice S).piece := by
  refine gluing_with_complement TrivialBoundary.idle (⟨?_, ?_⟩ : TrivialBoundary
      (fullSlice S).piece) (full_free.symm ▸ subset_univ _)
  · exact fun _ i => (i.2 (full_free.symm ▸ mem_univ _)).elim
  exact fun _ i => (i.2 (full_free.symm ▸ mem_univ _)).elim

def extendByEmpty {S : Ambient} {T : FramedTube S.X} {p : ℝ} {h : p < 1}
    (v : Unlabelled.Filling (tubeRegion T p h)) :
    Unlabelled.Filling (fullSlice S).piece :=
  Filling.glue (gluesTo_full T p h) v ⟨(TrivialBoundary.empty trivialBoundary_exterior).underlying,
      rfl⟩

theorem bandFilling_eq_extension {S : Ambient} (T : FramedTube S.X) (p : ℝ) (h : p < 1) (J : Band)
    (w : closedRegion T p ⊆ S.gap J.lo J.hi) (F : Region.PhasedFilling (tubeRegion T p h)) :
    ClosedEvaluation.extendToAmbient J w F = Tube.Filling.extendByEmpty F.underlying := by
  apply Region.Filling.ext
  · rw [ClosedEvaluation.extendToAmbient_slots, Tube.Filling.extendByEmpty_slots]
  apply FramedSubmanifold.ext_frame; funext x
  by_cases k : x ∈ closedRegion T p
  · exact (ClosedEvaluation.extendToAmbient_agrees _ _ _ _ k).trans
      (Tube.Filling.extendByEmpty_on _ k).self_of_nhds.symm
  exact (ClosedEvaluation.extendToAmbient_off _ _ _ _ k).trans (Tube.Filling.extendByEmpty_off _
      (mt (fun u => openRegion_subset T p u) k)).self_of_nhds.symm

open Unlabelled.Filling
namespace Gluing
variable {S : Ambient} {T : FramedTube S.X} {J : Band} {w : closedRegion T Tube.tubeRadius ⊆
    S.gap J.lo J.hi}
    {D : PhasedBoundaryLink Tube.tubeRadius}
    (F : SectorDrawing (S := S) T D semicircle.complement) (G : SectorDrawing
        (S := S) T D semicircle)
variable (empty : F.underlying.slots=[]) (empty' : G.underlying.slots=[])

abbrev tubeFilling :=
  glue (semicircle.completes_complement.phasedGluing T Tube.tubeRadius_lt_one D D)
    (⟨F.underlying, empty⟩ : Unlabelled.Filling _) ⟨G.underlying, empty'⟩

abbrev closedFilling := extendByEmpty (tubeFilling F G empty empty')

variable (B : EvaluationBall T J w D)
    (i : PairEnclosure.LocalizedPair (T := T) (K := sectorWall T) F G)

private def localization : Tube.Filling.SectorMoves F.underlying G.underlying B :=
  ⟨i.firstMotion, i.first_supported, i.secondMotion, i.second_supported, i.first_localized,
      i.second_localized⟩

private lemma present_eq_localized :
    i.closedDiagram (w := w) F G = Tube.Filling.SectorMoves.closure F.underlying G.underlying B
      (localization F G B i) :=
  bandFilling_eq_extension T Tube.tubeRadius Tube.tubeRadius_lt_one _ _ _

abbrev movedTubeFilling :=
  glue (semicircle.completes_complement.phasedGluing T Tube.tubeRadius_lt_one D D)
  (move i.firstMotion i.first_supported.within (⟨F.underlying, empty⟩ : Unlabelled.Filling _))
    (move i.secondMotion i.second_supported.within (⟨G.underlying, empty'⟩ : Unlabelled.Filling _))

abbrev movedClosedFilling :=
  (extendByEmpty (movedTubeFilling F G empty empty' i)).move B.motion B.isotopic.within

lemma localized_eq_movedClosedFilling :
    (localization F G B i).movedClosure F.underlying G.underlying B =
      (movedClosedFilling F G empty empty' B i).val := rfl

lemma degreeShift_eq_fieldDegree (e : EulerShift.HasEulerShift S.ballData) :
    Tube.Filling.degreeShift B = requiredDegree B := by
  change -bidegree (fill B 0 0) = _
  rw [← Tube.Filling.representative_degree e, degree_fill B e, zero_add]

private lemma reference_slots_empty :
    (ClosedEvaluation.background (T := T) (h := Tube.tubeRadius_lt_one) D J w).slots=[] := by
  rw [background, extendToAmbient_slots]; rfl

abbrev exteriorReference : Unlabelled.Filling (fullSlice S).piece :=
  Filling.move B.motion B.isotopic.within (⟨background (T := T) (h := Tube.tubeRadius_lt_one) D J w,
        reference_slots_empty⟩ : Unlabelled.Filling _)

def localizedFilling : WithFixedExterior B.ball B.link (exteriorReference B) := by
  let r := i.cuts_closedDiagram F G B
  let a := movedClosedFilling F G empty empty' B i
  have h : (i.closedDiagram (w:=w) F G).push B.motion B.isotopic.within = a.val := by rw [present_eq_localized F G B i]; rfl
  refine ⟨a, ?_, fun y p => ?_⟩
  · have v : BallCut a.val [] a.val.slots B.ball B.link := by rw [←h]; exact r
    rwa [a.prop] at v
  have m : y ∈ B.ball.insideᶜ := p.2
  rw [←h]
  change ((i.closedDiagram (w := w) F G).push B.motion B.isotopic.within).frame _ =
    ((ClosedEvaluation.background (T := T) (h := Tube.tubeRadius_lt_one) D J w).push B.motion
      B.isotopic.within).frame _
  rw [Filling.push_frame, Filling.push_frame]
  rw [(i.localized_closedDiagram F G).2 (show B.motion.f.symm y ∈ (sectorWall T)ᶜ from fun p => m
        (B.image_subset_interior ⟨_, p, B.motion.f.apply_symm_apply y⟩))]

lemma innerFilling_eq : let K := localizedFilling F G empty empty' B i
    K.prop.1.innerFilling = ((localization F G B i).diagram F.underlying G.underlying
        B).innerFilling := by
  intro K
  let J := localization F G B i
  have g {Z : List (SeparatingCut.Slot S)} {D₁ : Region.Filling
        (ClosedEvaluation.fullSlice S).piece} (l : Z=[])
      (k : D₁ = K.val.val) (v : BallCut D₁ [] Z B.ball B.link) : K.prop.1.innerFilling = v.innerFilling := by
    subst D₁ Z; rfl
  apply g _ (localized_eq_movedClosedFilling F G empty empty' B i)
  exact (movedClosedFilling F G empty empty' B i).prop

lemma ballEvaluation_eq :
    ballEvaluation (localizedFilling F G empty empty' B i) =
      PairEnclosure.LocalizedPair.innerEvaluation F G B i := by
  let v := localizedFilling F G empty empty' B i
  suffices v.prop.1.innerFilling = (i.cuts_closedDiagram F G B).innerFilling by
    exact congrArg (fun W => IndexedFilling.list W |>.evaluation) this
  have g {Z : List (SeparatingCut.Slot S)} {d : Region.Filling (ClosedEvaluation.fullSlice S).piece}
      (h : d = v.val.val)
      (w : BallCut d [] Z B.ball B.link) : v.prop.1.innerFilling = w.innerFilling := by
    subst d; have e : Z=[] := by simpa [v.val.prop] using w.slots_eq.symm
    subst Z; rfl
  refine g ?_ _
  rw [present_eq_localized F G B i]; exact localized_eq_movedClosedFilling F G empty empty' B i

lemma degree_innerFilling (e : EulerShift.HasEulerShift S.ballData)
    (j : totalDegree (S := S) (P := D) T F G = 0) :
    (localizedFilling F G empty empty' B i).prop.1.innerFilling.degree = requiredDegree B := by
  let v := localization F G B i
  change bidegree F.underlying+bidegree G.underlying = 0 at j
  rw [innerFilling_eq, Tube.Filling.SectorMoves.diagram_degree e, j, add_zero,
      degreeShift_eq_fieldDegree B e]

/-- It's literally a signed nullary ball evaluation. -/
lemma readLocal_eq_ballEvaluation (e : EulerShift.HasEulerShift S.ballData)
    (j : totalDegree (P := D) T F G = 0) :
    includeLabel S.ballData (boundaryLink B) (requiredDegree B) (evaluate F G B i) =
      ballEvaluation (localizedFilling F G empty empty' B i) := by
  let v := localizedFilling F G empty empty' B i
  rw [evaluate, ← ballEvaluation_eq F G empty empty', ballEvaluation, Filling.evaluation_list]
  have h := degree_innerFilling F G empty empty' B i e j
  suffices g : ∀ z (t : S.ballData.Label (boundaryLink B) z), z = requiredDegree B →
    includeLabel S.ballData _ _ (projectLabel B (includeLabel S.ballData _ _ t))=includeLabel _ _ _ t by exact g _ _ h
  intro z t q; subst z
  change includeLabel S.ballData _ _ (DirectSum.component _ _ _ _ (includeLabel _ _ _ t)) = _
  rw [show (projectLabel B) (includeLabel _ _ _ t) = t from DirectSum.component.lof_self ..]

end Gluing

end

end OAI.Geometry.Skein.Unlabelled
