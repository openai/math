import OAI.Geometry.Skein.BoundaryAction.Generation
import OAI.Geometry.Skein.SeamAction.JoiningPieces
import OAI.Geometry.Skein.SeamNormalization.CupCapFactorization
import OAI.Geometry.Skein.SeamNormalization.PairFactorization
import OAI.Geometry.Skein.SeamNormalization.SliceFlattening

/-!
Product form near a separating seam yields a resolution by diagrams on its two sides.
-/

/-! Resolution at a separating seam. -/

namespace OAI.Geometry.Skein.SeamNormalization

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder BallGerm CylinderMovie
open _root_.OAI.Geometry.Skein.CupCap hiding constantParam
open scoped ContDiff

variable {K : BallOperations} {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}

open SeamAction
variable {L M : BoundaryPiece Y} {c : Gluing}

lemma span_productNearSeam (gc : c.PreservesSeam) (S : Cutting L M)
    (p : SurfacePoints h Y) (l m) :
    ∃ r, 0 < r ∧ ProductNearSeam (S.seam h) p r (decoratedTangle (c.join S.split p l m)) :=
  let ⟨u, h⟩ := gc.collar S.split p l m
  ⟨u, u.property.1, fun _ => h _ _⟩

variable {S : Cutting L M} {p : SurfacePoints h Y} {r : ℝ}

lemma ProductNearSeam.joins {x : DecoratedTangle (site (closedSite h S.whole))}
    (hx : ProductNearSeam (S.seam h) p r x) (hr : 0 < r) (gc : c.PreservesSeam) :
    ∃ l m, x = decoratedTangle (c.join S.split p l m) := by
  obtain ⟨d, hd⟩ := Depth.exists_lt hr
  obtain ⟨l, m, e⟩ := gc.exists_join S.split p (basedTangle _ x)
    ⟨⟨d, d.pos, d.lt_one⟩, fun _ _ h => hx _ (h.trans hd)⟩
  exact ⟨l, m, congrArg decoratedTangle e⟩

variable [HasMovieOperations] {A : CylinderAlgebra h}

lemma StationaryAtSeam.pair {l m j n} {G : WireMovie K (c.join S.split p l m)
      (c.join S.split p j n)}
    (hG : StationaryAtSeam (S.seam h) p r G) (D : SkeinPresentation K A) (hr : 0 < r) :
    ∃ (X : WireMovie K l j) (U : WireMovie K m n) (z : ℂ),
      classOf G = z • classOf (splice (rightWire (c.pair S.split p) j U)
        (leftWire (c.pair S.split p) m X)) := by
  refine StationaryAtSeam.binary D (f := phasedBinary (c.pair S.split p)) (x := decoratedTangle l)
    (u := decoratedTangle m) (y := decoratedTangle j) (v := decoratedTangle n) (G := G) hG ?_
  intro z hz
  change z ∈ range (c.pair S.split p).leftEmbedding.f ∪ range (c.pair S.split p).rightEmbedding.f
  rw [(c.embeddings_eq S.split p).1, (c.embeddings_eq S.split p).2]
  rcases S.cover z with (⟨x,rfl⟩|⟨(_|_),e⟩)
  · exact (hz ⟨(x, 0), abs_zero.trans_lt hr, rfl⟩).elim
  · exact .inl e
  exact .inr e

variable [CylinderReparam.IntervalOperations]

theorem resolution_of_rigid (D : SkeinPresentation K A)
    (gc : c.PreservesSeam) (S : Cutting L M) : BoundaryAction.Resolution K h c S := by
  intro p q l m j n u
  have hx := span_productNearSeam gc S p l m
  obtain ⟨a, fac⟩ := factor D hx (span_productNearSeam gc S q j n) u
  obtain ⟨t, ha⟩ := covers_some a.flat
  obtain ⟨r, hr, hx⟩ := hx
  refine ⟨a, t, ha, ?_⟩
  filter_upwards [fac, nearZero_lt hr] with d f hd b hb
  obtain ⟨y, P, hP⟩ := ProductNearSeam.lift (K := K) (hx.mono hd.le) ha hb
  obtain ⟨G, hG, e⟩ := f t ha b hb y P hP
  have pos : 0 < d.val/3 := by linarith [d.pos]
  obtain ⟨l', m', rfl⟩ := hG.start.joins pos gc
  obtain ⟨X, U, z, pair⟩ := hG.pair D pos
  exact ⟨l', m', P, hP, X, U, z, e.trans (eval_continue D P pair)⟩

theorem resolution (D : SkeinPresentation K A)
    (S : Cutting L M) : BoundaryAction.Resolution K h gluingSystem S :=
  resolution_of_rigid D gluingSystem_rigid S

end

end OAI.Geometry.Skein.SeamNormalization
