import OAI.Geometry.Skein.Cylinder.BasicOperations
import OAI.Geometry.Skein.EnhancedSewing.PhaseErasure

/-!
The underlying embeddings determine the phase erasure of supported placements.
-/

namespace OAI.Geometry.Skein.EnhancedSewing

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {h : PhaseMode} {s t u : PhasedSite h}

lemma UnaryOp.forget_eq {p : UnaryOp s t} {q : UnaryOp s.forget t.forget}
    (hp : p.Supported) (hq : q.Supported) (he : p.embedding.f = q.embedding.f) :
    p.forget = q :=
  bare_ext (Cylinder.unary_bare_unique he hp.1 hq.1)

lemma BinaryOp.forget_eq {p : BinaryOp s t u} {q : BinaryOp s.forget t.forget u.forget}
    (hp : p.Supported) (hq : q.Supported) (hl : p.leftEmbedding.f = q.leftEmbedding.f)
      (hr : p.rightEmbedding.f = q.rightEmbedding.f) :
    p.forget = q :=
  bare_ext (Cylinder.binary_bare_unique hl hr hp.1 hq.1)

namespace PhaseErasure.Traces

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology

variable {P : TangleCategories} {L : PhaseLift P} {d : PhaseErasure L.phased}

lemma erase_toEnd (tr : d.Traces L)
    {s t : PhasedSite .lifted} (p : UnaryOp s t) {q : UnaryOp s.forget t.forget}
    (e : p.forget = q)
    {x y} (g : p.obj x = y) (h : q.obj x.forget = y.forget)
    (a : (L.phased.C s).cohomHom x x) :
    (d.forgetPhase t).mapCohomology (((L.phased.one p).toEnd x y g).mapCohomology (i := ())
        (i' := ()) a) =
      ((L.phased.one q).toEnd x.forget y.forget h).mapCohomology (i := ()) (i' := ())
        ((d.forgetPhase s).mapCohomology a) := by
  cases g
  cases e
  change (d.forgetPhase t).mapCohomology (((L.phased.one p).endAt x).mapCohomology (i := ())
      (i' := ()) a) =
    ((L.phased.one p.forget).endAt x.forget).mapCohomology (i := ()) (i' := ()) _
  erw [Morita.QuasiFunctor.endAt_h, Morita.QuasiFunctor.endAt_h]
  exact tr.erase_one p a

lemma erase_post (tr : d.Traces L)
    {M N : Manifold.Collars.CollaredPiece 2} (e : Manifold.Collars.OrientedEmbedding M.inside
        N.inside)
    (a : (L.phased.emptyBoundaryCategory .lifted M).cohomHom emptyTangle emptyTangle) :
    (d.forgetPhase (nil .lifted N)).mapCohomology (i := emptyTangle) (i' := emptyTangle)
      ((L.phased.post .lifted M N e).mapCohomology (i := ()) (i' := ()) a) =
      (L.phased.post .bare M N e).mapCohomology (i := ()) (i' := ())
        ((d.forgetPhase (nil .lifted M)).mapCohomology (i := emptyTangle) (i' := emptyTangle) a) :=
  tr.erase_toEnd (q := L.phased.emptyBoundaryOps.one .bare _ _ e) (y := emptyTangle)
    (L.phased.emptyBoundaryOps.one .lifted _ _ e) (UnaryOp.forget_eq
      (L.phased.emptyBoundaryOps.unary_supported ..).2
      (L.phased.emptyBoundaryOps.unary_supported ..).2
    (by rw [(L.phased.emptyBoundaryOps.unary_supported ..).1,(L.phased.emptyBoundaryOps.unary_supported ..).1]))
    (L.phased.emptyBoundaryOps.unary_empty ..) (L.phased.emptyBoundaryOps.unary_empty ..) _

end PhaseErasure.Traces

end

end OAI.Geometry.Skein.EnhancedSewing
