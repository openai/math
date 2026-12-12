import OAI.Geometry.ExoticSphere.Annulus.LocalPairings
import OAI.Geometry.ExoticSphere.PageCuts.StrandTransport

/-!
The merge of two collections of strands respects their framings and labels.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace PageCuts
open Manifold.Collars.InteriorCuts Skein.TangleCategory Skein.FramedCurve Skein.FramedFamily
open Manifold.Gluing Manifold.Cutting Set Function Filter
open Annulus.ParallelCores.PlanarLines

lemma BlackboardFramed.glaze {U : Manifold.Collars.OrientedManifold 3}
    {j : Manifold.Collars.OrientedEmbedding U (slab Manifold.Collars.planeDisk)}
    {w : Frame U.toOpenManifold}
    (h : PageCuts.BlackboardFramed j w) {v} (g : PushesFrame j w v) : PlanarProjection v where
  clear := by
    rw [g.supp_eq]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e
    exact congrArg _ (h.clear hx hy e)
  frameNormal := by
    rw [g.supp_eq]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, r, pos, e, hv⟩ := h.lapel x hx
    rw [← g.back', pullFrame_eq, ContinuousLinearMap.comp_apply, e, map_smul] at hv
    exact ⟨(mul_pos_iff_of_pos_left pos).mp hv.1,
      (mul_eq_zero.mp hv.2).resolve_left pos.ne'⟩

variable {L : EndpointPairings}

lemma PairedColorings.matches_side {X : Type} [TopologicalSpace X] {K : Set X}
    {d ν} {v : L.All → X}
    (h : PairedColorings K (v ∘ Sigma.mk ν) (L.tau d ν)) :
    Matches K {x | x.1 = ν} v (baseChangeMapPair L d) where
  mem := by rintro ⟨_,x⟩ rfl; exact h.mem x
  unique c b hc hb e :=
    h.separates c b hc hb (funext fun x => e (x := ⟨ν, x⟩) rfl)
  colors p := by
    constructor
    · rintro ⟨c, hc, e⟩ ⟨_, x⟩ rfl
      exact (h.attainable (p ∘ Sigma.mk _)).mp
        ⟨c, hc, funext fun _ => e (x := ⟨_, _⟩) rfl⟩ x
    · intro a
      obtain ⟨c, hc, e⟩ := (h.attainable (p ∘ Sigma.mk ν)).mpr fun x => a ⟨ν, x⟩ rfl
      exact ⟨c, hc, by rintro ⟨_, x⟩ rfl; exact congrFun e x⟩

lemma SeparatingDiagram.Compatible.skin {C : SeparatingDiagram L} (h : C.Compatible) (d ν) {v}
    (g : PushesFrame (C.sectorMerge d).merge (C.strand d ν) v) :
    PlanarProjection v ∧ MatchesNearEnds v {x | x.1 = ν} (placedPoint C.endpoints (C.sectorMerge d).mergedPort) (fun _ => !d)
      (baseChangeMapPair L d) := by
  refine ⟨(h.blackboardFramed d ν).glaze g, ?_⟩

  filter_upwards [eventually_gt_atTop (0 : Band)] with t ht
  let a : OpenUnit := ⟨1-t.val, by have : 0 < t.val := ht; constructor <;> linarith [t.2.2]⟩
  let u (x : L.All) := (C.collar d).innerCollar (C.endpoints.point _ x.2, a)
  refine Matches.push (PairedColorings.matches_side (v := u) (h.allPairedColorings d ν a))
    (Manifold.Collars.OrientedEmbedding.embedding _)
    g.supp_eq.symm ?_
  rintro ⟨l, x⟩ -
  dsimp only [comp_apply, u]
  rw [(C.sectorMerge d).compatible.eqn]
  refine Prod.ext rfl (Subtype.ext ?_)
  cases d <;> simp [seamX, tip, a]
  ring

end PageCuts

end

end OAI.Geometry.ExoticSphere
