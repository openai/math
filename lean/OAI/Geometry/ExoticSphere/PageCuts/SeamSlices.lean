import OAI.Geometry.ExoticSphere.PageCuts.StrandTransport
import OAI.Geometry.Skein.Collar.ZeroExtension
import OAI.Geometry.Skein.SeamAction.MarkingTransport
import OAI.Geometry.Skein.SeamRestriction

/-!
Restriction to the two sides of a separating seam recovers the induced placement and framing at the
boundary.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace PageCuts
open Manifold.Gluing Manifold.Cutting Set Function Filter
open Manifold.Collars.InteriorCuts Skein.TangleCategory Skein.EnhancedSewing Skein.PhasedTangle
  Skein.SeamAction Skein.Collar Skein.FramedFamily
open Skein.FramedCurve (PushesFrame)

variable {L : EndpointPairings}

open scoped Classical in
def endpointConfiguration {Y : Manifold.Collars.OrientedManifold 2} (p : Configuration Y) :
    SurfacePoints .bare Y where
  points := p
  phase := 1
  compatiblePhase := ⟨fun _ => rfl, fun _ _ _ => continuousWithinAt_const, by simp⟩
  compactSupport := by simp
  emptyDecidable := inferInstance

lemma endpointConfiguration_routed {Y Z : Manifold.Collars.OrientedManifold 2}
    {j : Manifold.Collars.OrientedEmbedding Y Z} {p : Configuration Y} {q : Configuration Z}
    (g : PushesFrame j p.w q.w) : PushesMarking j (endpointConfiguration p)
      (endpointConfiguration q) :=
  ⟨fun y => by
    symm
    rw [send_eq]
    exact Fiber.ext (congrFun g.back' y) (div_one _),
    fun z hz => Fiber.ext (g.off z hz) rfl⟩

private def start {M : Manifold.Collars.OrientedManifold 3} (w : Link M) :
    Tangle M.withoutBoundary (FramedPoints.empty _) where
  w := w.w
  neat := w.neat
  collar := ⟨⟨1/2, by norm_num⟩, fun x => by cases x.1⟩
  relCompact := by
    have := M.hausdorff
    change IsClosed (Skein.TangleCategory.support w.w) ∧ IsCompact (closure (id '' Skein.TangleCategory.support w.w))
    rw [image_id, w.cp.isClosed.closure_eq]
    exact ⟨w.cp.isClosed, w.cp⟩

namespace SeparatingDiagram
variable (C : SeparatingDiagram L)

def endpointsAt (ν : Bool) : SurfacePoints .bare C.cutSurface.Y :=
  endpointConfiguration (C.endpoints.endpoints ν)

def linkAction (ν : Bool) : DecoratedTangle (C.cut.span.wholeContext .bare).background :=
  unphasedDecoratedTangle _ (start (C.links ν))

abbrev endpointAction (d ν : Bool) := (C.page d).markedBoundary d (C.endpointsAt ν)

private lemma far_linkAction (ν : Bool) :
    ∀ᶠ z in cocompact C.ambient.X, (C.linkAction ν).field z = 0 :=
  (C.linkAction ν).trivialAtInfinity.filter_mono (map_le_iff_le_comap.mp tendsto_id)

private lemma far_side (d ν : Bool) :
    Tendsto (C.side d).f (atInfinity (C.endpointAction d ν).region.chamber)
      (cocompact C.ambient.X) := by
  cases d
  · exact C.cut.span.split.far_left
  · exact C.cut.span.split.far_right

namespace Compatible
variable {C}

lemma thin (u : C.Compatible) (ν y t) :
    gaugePull (slab C.cutSurface.Y).toOpenManifold C.cut.split.tube 1 (C.linkAction ν).field
      (y, t) =
    gaugePull (slab C.cutSurface.Y).toOpenManifold Prod.fst 1 (labelField (C.endpointsAt ν))
      (y, t) := by
  rw [C.cut.run_split]
  exact Fiber.ext (congrFun (u.through ν) _) rfl

def sleeve (u : C.Compatible) (d ν : Bool) : DecoratedTangle (C.endpointAction d ν).background :=
  realize ((C.linkAction ν).compatible.pull (place_here (C.side d)))
    (((far_side C d ν).eventually (far_linkAction C ν)).mono fun _ e => gaugePull_one_zero e)
    ⟨⟨1/2, by norm_num⟩, by
      cases d
      · exact fun z _ => (C.cut.span.split.from_left rfl _ _ _).mp (u.thin ν _ _)
      · exact fun z _ => (C.cut.span.split.from_right rfl _ _ _).mp (u.thin ν _ _)⟩

lemma wrap (u : C.Compatible) (ν) {q : Gluing} (r : q.PreservesSeam) :
    q.join C.cut.span.split (C.endpointsAt ν)
      (basedTangle _ (u.sleeve false ν))
      (basedTangle _ (u.sleeve true ν)) = basedTangle _ (C.linkAction ν) := by
  symm
  exact r.eq_join rfl rfl (fun y => u.thin ν y 0)

end Compatible
end SeparatingDiagram

lemma act_eq {M : Manifold.Collars.CollaredPiece 2} {b : Background .bare M}
    {x y : DecoratedTangle b}
    (e : x.tangle.w = y.tangle.w) : x = y :=
  DecoratedTangle.ext (funext fun _ => Fiber.ext (congrFun e _)
      (congrFun (x.phase_one.trans y.phase_one.symm) _))

namespace DiagramEmbedding.Compatible
variable {A B : SeparatingDiagram L} {f : DiagramEmbedding A B}

lemma route (h : f.Compatible) (u : A.Compatible) (v : B.Compatible) (ν) :
    PushesMarking f.port.inc (A.endpointsAt ν) (B.endpointsAt ν) :=
  endpointConfiguration_routed (h.carries_row u v ν)

lemma glide (h : f.Compatible) (u : A.Compatible) (v : B.Compatible) (d ν) :
    ((h.pageMap d).route d (h.route u v ν)).compatibleEmbeddings.op.insert (fun _ => u.sleeve d ν) =
    v.sleeve d ν := by
  apply act_eq
  refine (((h.pageMap d).route d (h.route u v ν)).carries
    (fun _ => surjective_id) (u.sleeve d ν)).unique ?_
  exact ⟨(h.carries_strand d ν).back', (h.carries_strand d ν).off⟩

end DiagramEmbedding.Compatible
end PageCuts

end

end OAI.Geometry.ExoticSphere
