import OAI.Geometry.Skein.Collar.CupsAndCaps
import OAI.Geometry.Skein.SeamAction.Attachment
import OAI.Geometry.Skein.SeamAction.JoiningPieces
import OAI.Geometry.Skein.SeamNormalization.CylinderInsertion
import OAI.Geometry.Skein.SeamNormalization.InsertionProfiles

/-!
Collar rescaling preserves the left and right cylinder attachments.
-/

namespace OAI.Geometry.Skein

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Filter
open Skein EnhancedSewing PhasedTangle Collar SeamAction CylinderMovie Cylinder CupCap
  CylinderReparam
open _root_.CategoryTheory OAI.CategoryTheory.DG Manifold.Cutting.ProperCut

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {P Q : BoundaryPiece Y}
variable {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat} {p q : SurfacePoints h Y}
variable {K : BallOperations}

namespace SeamAction.Cutting

variable (S : Cutting P Q)

def both (x : MarkedObject E (P.west p)) (y : MarkedObject E (Q.east p)) :
    MarkedObject E (S.wholeContext h) :=
  (x.two (S.pair p) y).rewire (gluingSystem.join S.split p x.wire y.wire)
    (congrArg (fun t => t.obj x.wire y.wire) (S.pair_two p))

def inclusion (x : MarkedObject E (P.west p)) (y : MarkedObject E (Q.east p))
    (d : SeamNormalization.Depth) :
    ctx⟦intervalColor p p⟧ ⟶ ctx⟦S.wholeContext h⟧ :=
  termArrow (c := Q.east p) ((Q.rightAttachment p p (d.step true)).right
      y.closedExpression).expression.erase ≫
    termArrow ((S.pair p).left x.closedExpression).expression.erase

theorem inclusion_active (x : MarkedObject E (P.west p)) (y : MarkedObject E (Q.east p))
    (d : SeamNormalization.Depth) :
    Active (S.inclusion x y d) :=
  (UnaryExpression.erased _).comp (UnaryExpression.erased _)

end SeamAction.Cutting

namespace SeamAction.BoundaryPiece

def attachWest (P : BoundaryPiece Y) (a : MarkedObject E (intervalColor p q))
    (d : SeamNormalization.Depth) :
    UnaryExpression (P.west p) (P.west q) :=
  (P.leftAttachment p q (d.step false)).left a.closedExpression

def attachEast (P : BoundaryPiece Y) (a : MarkedObject E (intervalColor q p))
    (d : SeamNormalization.Depth) :
    UnaryExpression (P.east p) (P.east q) :=
  (P.rightAttachment q p (d.step true)).left a.closedExpression

end SeamAction.BoundaryPiece

namespace Collar.MovieEvaluation

variable [HasMovieOperations] [IntervalOperations]

def HasSeamEvaluation (T : MovieEvaluation K E) : Prop :=
  ∀ {Y : Manifold.Collars.OrientedManifold 2} {P Q : BoundaryPiece Y} (S : Cutting P Q)
    {p q : SurfacePoints h Y} (x : MarkedObject E (P.west p)) (y : MarkedObject E (Q.east p)),
  ∀ᶠ d in SeamNormalization.nearZero,
    ∀ {a : MarkedObject E (intervalColor p q)} {a' : MarkedObject E (intervalColor q p)}
      (C : T.DualityData a a') {s : SmoothCutoff}, Covers s a.configuration.flat →
    ∀ {b}, SeamNormalization.SweepLift s d b →
      let x' := x.one (P.attachWest a d)
      let y' := y.one (Q.attachEast a' d)
      ∃ F : WireMovie K (S.both x y).wire (S.both x' y').wire,
        SeamNormalization.SeamMovie (S.seam h) a.configuration d b F ∧
        T.evaluatedArrow (S.both x y) (S.both x' y') F =
          (BarGluing.BundledDGHom.put C.adj.η).map (E.map (S.inclusion_active x y d))

end Collar.MovieEvaluation

namespace SeamAction

theorem AttachmentLaws.fixed_above_depth {b : Bool} {d : SeamNormalization.Depth} {l g}
    (h : AttachmentLaws P (d.step b) l g) (z)
    (hz : d.val ≤ (P.sideChamber b).interiorDepth z) :
    g.f z = z := by
  by_cases e : z ∈ Set.range (P.window b).slot
  · obtain ⟨⟨x, t⟩, rfl⟩ := e
    have ht : d.val ≤ (SeamGrammar.deep b t).val :=
      hz.trans_eq ((P.sideChamber b).interiorDepth_innerCollar ..)
    rw [h.slot]
    exact congrArg (fun u => (P.window b).slot (x, u))
      (d.sideProfile_fixedDeep b t ht)
  exact h.core e

theorem BoundaryPiece.attachEast_squeezes (P : BoundaryPiece Y)
    (a : MarkedObject E (intervalColor q p)) (d : SeamNormalization.Depth) :
    SeamNormalization.CompressesCollar (p := p) (q := q) d (M := P.cell)
      (phasedUnary (P.attachEast a d).uno) := by
  refine ⟨rfl, ?_⟩
  change ∀ z, _ → (P.attachEast a d).uno.embedding.f z = z
  rw [attachEast, BinaryExpression.left_e]
  exact (P.eastAttaches q p (d.step true)).two.fixed_above_depth

end SeamAction

end

end OAI.Geometry.Skein
