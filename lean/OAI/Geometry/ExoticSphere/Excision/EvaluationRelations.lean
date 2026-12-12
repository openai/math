import OAI.Geometry.ExoticSphere.Excision.ComparingCuts
import OAI.Geometry.Skein.BallGerm.ReplacementRelations

/-!
The evaluation obtained by cutting a tangle respects the local relations and grading on both pieces.
-/

/-! ## `BallGerm.RespectsRelations` evaluation -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Excision.SeamIsotopy
open Manifold.Gluing Manifold.Cutting
open Function Set Filter _root_.Topology

open Skein.EnhancedSewing hiding chargeDifference
open Skein.FramedFamily hiding derivAt
open Skein.BallGerm Skein.CylinderMovie Skein.PhasedTangle Skein Skein.TangleCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Skein.BoundaryAction
open Skein.PrismEvaluation (SmoothProbe PointedManifold)

variable {W : Manifold.Collars.CompactPiece 3} {h : PhaseMode} {K : BallOperations}
  {s : Manifold.Collars.CornerCut W}

variable {p : Marks h s} {l : LeftTangle s p} {n : RightTangle s p} {m : SeamTangle s p}

namespace GluedStraight

variable {c : Gluing} (hc : c.PreservesSeam)
variable {a : Sheet K (leftPieceWire c l m)} {b : Sheet K (rightPieceWire c m n)}
variable {w : Sheet K (whole c l n)}

include hc

lemma exists_leftExtension (h : GluedStraight w a b) :
    ∃ F, InducedByPlacement (pieceInclusion s false) F ∧ F a = w ∧ ∀ x,
      GluedStraight (F x) x b := by
  have p : Placed (pieceInclusion s false).f 1 [] (placedLabels s true b.val) a.val w.val :=
    ⟨h.2.left, h.2.pins⟩
  obtain ⟨F, f, rfl, hF⟩ := exists_inducedByPlacement .refl p (disjoint_right.mpr (by
    rintro _ ⟨j, hj, rfl⟩
    exact not_over_placedLabels (i := true) hj))
  exact ⟨F, f, rfl, fun x =>
    h.leftAction hc (f.out x a) (hF x).field (hF x).labeledGerms⟩

lemma exists_rightExtension (h : GluedStraight w a b) :
    ∃ F, InducedByPlacement (pieceInclusion s true) F ∧ F b = w ∧ ∀ x, GluedStraight (F x) a x := by
  have p : Placed (pieceInclusion s true).f 1 (placedLabels s false a.val) [] b.val w.val :=
    ⟨h.2.right, by rw [List.append_nil]; exact h.2.pins⟩
  obtain ⟨F, f, rfl, hF⟩ := exists_inducedByPlacement .refl p (disjoint_right.mpr (by
    rw [List.append_nil]
    rintro _ ⟨j, hj, rfl⟩
    exact not_over_placedLabels (i := false) hj))
  exact ⟨F, f, rfl, fun x =>
    h.rightAction hc (f.out x b) (hF x).field ((hF x).labeledGerms.trans (List.append_nil _))⟩

end GluedStraight

variable [HasMovieOperations] {r : PhasedCategories} {R : FilmEvaluation K r}
variable {P : GradedEvaluation R} {B : GluingAdjoints r}
variable {HL : Morita.LeftModule (r.C (boundarySite h s.L))}
  {HR : Morita.LeftModule (r.C (boundarySite h s.R))}
variable {J : SewnModule B (round s).toCutTriple HL HR}

variable [IsotopyAndCompression]

namespace PieceEvaluations

variable {C : PieceEvaluations P J} {f : Evaluation (K := K) J l n} {d : OpenUnit}
variable {w : Sheet K (whole B.gluing l n)}
variable {a : Sheet K (leftPieceWire B.gluing l m)} {b : Sheet K (rightPieceWire B.gluing m n)}

namespace RepresentsEvaluation

omit [IsotopyAndCompression] in
lemma pairEvaluations (hf : RepresentsEvaluation C d f) (h : GluedStraight w a b) :
    f w = C.pairEvaluations m a b :=
  (hf.evaluateStraight h.1).trans (C.evaluateStraight_gluesPieces h.1 h.2)

lemma tests_left (hf : RepresentsEvaluation C d f) (h : GluedStraight w a b) (x) :
    RespectsEditsAt f w ((pieceInclusion s false).f x) := by
  obtain ⟨F, t, rfl, ht⟩ := h.exists_leftExtension C.rigid
  have e : f ∘ F =
      (J.pairingLinear l n m).flip (C.right.eval b) ∘ (C.left.sheetEvaluation _).eval :=
    funext fun _ => hf.pairEvaluations (ht _)
  apply (t.respectsEditsAt_iff hf.isotopy_and_swap).mp
  rw [e]
  exact ((C.left.sheetEvaluation _).honest.respectsEdits a x).linear _

lemma tests_right (hf : RepresentsEvaluation C d f) (h : GluedStraight w a b) (x) :
    RespectsEditsAt f w ((pieceInclusion s true).f x) := by
  obtain ⟨F, t, rfl, ht⟩ := h.exists_rightExtension C.rigid
  have e : f ∘ F =
      J.pairingLinear l n m (C.left.eval a) ∘ (C.right.sheetEvaluation _).eval :=
    funext fun _ => hf.pairEvaluations (ht _)
  apply (t.respectsEditsAt_iff hf.isotopy_and_swap).mp
  rw [e]
  exact ((C.right.sheetEvaluation _).honest.respectsEdits b x).linear _

lemma local_relations (hf : RepresentsEvaluation C d f) (h : GluedStraight w a b) :
    RespectsEdits f w := by
  apply respectsEdits_of
  intro t ht
  rcases pieceInclusion_cover s t (disjoint_right.mp h.1.noLabels ht) with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact hf.tests_left h _
  · exact hf.tests_right h _

lemma respects_relations (hf : RepresentsEvaluation C d f) : BallGerm.RespectsRelations f := by
  apply hf.isotopy_and_swap.respectsRelations
  intro w
  obtain ⟨_, _, _, _, _, h, hm, _, e⟩ := gluedStraight_rep C.rigid w
  exact ((hf.local_relations h).signedPermutation hf.isotopy_and_swap e.symm).motion
    hf.isotopy_and_swap hm.symm

lemma graded [BallRealization] (hf : RepresentsEvaluation C d f)
    (w : Sheet K (whole B.gluing l n)) :
    Morita.Homogeneous w.val.degree (f w) := by
  obtain ⟨_, ⟨q⟩⟩ := some_sliceEvaluation hf.productBoundaryCollar w
  rw [hf.reads _ _ q, (q.retimed.motion hf.productBoundaryCollar).degree]
  exact C.evaluateStraight_graded q.straight

end RepresentsEvaluation

theorem exists_seamEvaluation [BallRealization] (I : ∀ V, MovieAction K h V)
    (pm : C.StraightIsotopyInvariant) :
    ∃ D, AgreesOnStraight C D := by
  have step (p : Marks h s) (l : LeftTangle s p) (n : RightTangle s p) :
      ∃ d, ∃ f : Evaluation (K := K) J l n, RepresentsEvaluation C d f :=
    let ⟨_, hd⟩ := (productBoundaryCollar C.rigid l n).exists
    ⟨_, representsEvaluation pm (C.two_cuts I pm) hd⟩
  choose d f hf using step
  exact ⟨(fun p l n => ⟨f p l n, (hf p l n).respects_relations, (hf p l n).graded⟩),
    fun _ _ _ _ _ h => (hf ..).evaluateStraight h⟩

end PieceEvaluations
end Excision.SeamIsotopy

end

end OAI.Geometry.ExoticSphere
