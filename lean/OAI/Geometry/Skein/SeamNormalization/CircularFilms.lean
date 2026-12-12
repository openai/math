import OAI.Geometry.Skein.SeamNormalization.CupCapFactorization
import OAI.Geometry.Skein.SeamNormalization.SliceFlattening

/-!
A straight sheet around the meridian factors as a composite of placed bends.
-/

namespace OAI.Geometry.Skein.SeamNormalization

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder BallGerm CylinderMovie
open OAI.Geometry.Skein.CupCap hiding constantParam
open scoped ContDiff

variable {K : BallOperations} {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}

variable {p q : SurfacePoints h Y} {a : SeamNormalization.CylinderTangle p q} {s : SmoothCutoff}

lemma LocalMovie.insertedMovie {w : PhasedSite h}
    {e : Manifold.Collars.OrientedEmbedding Y.cylinder.inside w.piece.inside}
    {u : SeamNormalization.CylinderTangle p q} {x : DecoratedTangle (site w)}
      {A : Picture K Y.cylinder} {B : Picture K w.piece}
    {f : Unary (label p q).signature (site w)}
    (slot : (f.placements ()).f = e.f) (gauge : f.gauges () = 1) (unit : applyUnary f u = x)
    (hB : UnaryPlaced f A B) (pins : A.labeledGerms = []) :
    LocalMovie e x A.field B where
  marks := by rw [hB.pins,pins]; rfl
  chart := by
    have r := hB.field
    rw [slot, gauge] at r
    exact r
  off z hz t := by
    rw [← unit]
    exact hB.out u (show z ∉ _ from slot.symm ▸ hz)

variable {Z : Manifold.Collars.CollaredPiece 2} {m : CircleProduct Y Z.inside}
variable {x y z : DecoratedTangle (site (nil h Z))}
variable {F : Movie K x y}

lemma LocalMovie.withoutBoundary {e : Manifold.Collars.OrientedEmbedding Y.cylinder.inside Z.inside}
    {P} {A : Picture K Z} (hA : LocalMovie e x P A) :
    LocalMovie e (inWithoutBoundary x) P A :=
  ⟨hA.marks, hA.chart, hA.off⟩

lemma CircularMovie.withoutBoundary (hF : CircularMovie m a F) :
    CircularMovie (Z := Z.inside.withoutBoundary) m a (filmWithoutBoundary F) :=
  ⟨hF.marks, hF.band, hF.join⟩

variable [HasMovieOperations] {A : CylinderAlgebra h}

theorem CircularMovie.factor_circularMovie (hF : CircularMovie m a F) (D : SkeinPresentation K A)
    (ha : Covers s a.flat)
    {d : Depth} {b : ℝ × ℝ → ℝ} (hb : SweepLift s d b) {P : Movie K x z}
    (hP : LocalMovie m.band x (render a b) P.val) {z'}
    {G : Movie K z' y} (hG : LocalMovie m.join y (render a (s.capFlow d.capFork)) G.val) :
    ∃ e : z = z',
      classOf F = classOf (splice G (castEnds P rfl e)) := by
  have pt : SeamMovie (m.zeroSeam h) a d b (filmWithoutBoundary P) :=
    LocalMovie.seamMovie hP.withoutBoundary hb
  obtain ⟨e, h⟩ :=
    hF.withoutBoundary.factor_after_idle ha hb pt (G := filmWithoutBoundary G) hG.withoutBoundary
  refine ⟨inWithoutBoundary_injective e, eval_filmWithoutBoundary.mp
      ((eval_splice_id D _).trans (h.trans ?_))⟩
  rw [filmWithoutBoundary_splice]
  rfl

variable [CylinderReparam.IntervalOperations] {f : CylinderOperation Z p}
  {g : CylinderOperation Z q}

omit [CylinderReparam.IntervalOperations] in
lemma RealizesInsertion.localMovie {e : Manifold.Collars.OrientedEmbedding Y.cylinder.inside Z.inside}
    (hf : RealizesInsertion f e x) {u v : SeamNormalization.CylinderTangle p p}
    (G : Movie K u v) (pins : G.val.labeledGerms = []) :
    LocalMovie e x G.val.field (placeUnary f G).val :=
  LocalMovie.insertedMovie hf.slot hf.phase hf.unit (placeUnary_spec _ _) pins

theorem CircularMovie.product (hF : CircularMovie m a F) (D : SkeinPresentation K A) (d : Depth)
    (hf : RealizesInsertion f m.band x) (hg : RealizesInsertion g m.join y) :
    CupCapFactorization d a F hf hg := by
  obtain ⟨e, price⟩ :=
    hF.factor_circularMovie D (covers_some a.flat).choose_spec (SweepLift.cup _ d)
    (P := castEnds (placeUnary f (cupMovie K a d.cupFork)) hf.unit rfl)
    (hf.localMovie (cupMovie K a d.cupFork) rfl)
    (G := castEnds (placeUnary g (capMovie K a d.capFork)) rfl hg.unit)
    (hg.localMovie (capMovie K a d.capFork) rfl)
  exact ⟨e, price⟩

end

end OAI.Geometry.Skein.SeamNormalization
