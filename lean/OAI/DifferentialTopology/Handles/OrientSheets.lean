module

public import OAI.DifferentialTopology.Handles.StableTransport
public import OAI.DifferentialTopology.Handles.TrivialTransport

/-! Consistency of meridian orientations on a regular sheet. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]
variable {U : Set X} {G : Type} [Group G] {H : (timeParameter → X) → G}

variable {x : X}

lemma locallyTrivialHolonomy_along {S : Set X}
 (p : IsPreconnected S) (c :∀ x ∈ S, HasProductPatch U x ∧ x ∉ U)
 (h : IsPathTransport U H) (i : x ∈ S) (t : LocallyTrivialHolonomy U H x) :
 ∀ y ∈ S, LocallyTrivialHolonomy U H y := by
   intro y j
   refine p.induction₂' (fun x y=> LocallyTrivialHolonomy U H x→LocallyTrivialHolonomy U H y) ?_
     (fun _ _ _ _ _ _ X Y t => Y (X t)) i j t
   intro z e
   obtain ⟨⟨W, w, m⟩, r⟩ := c z e
   filter_upwards [(m.isOpen.eventually_mem w).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with a n b
   let a := (m.locallyTrivialHolonomy h w r).trans (m.locallyTrivialHolonomy h n (c a b).2).symm
   exact ⟨a.mp, a.mpr⟩

variable {V R : Set X}
lemma trivialHolonomyOn_of_local_meridians (h : IsPathTransport U H) (s : ThinDifference U V R)
    (q : InessentialIn V V)
   (t :∀ x ∈ V\U, x ∈ R → LocallyTrivialHolonomy U H x) :
   TrivialHolonomyOn H U := by
 intro p i l
 refine mem_singleton_iff.mp (loop_value_generated_by_meridians h s singleton_one ?_ i rfl l.symm
     (q.trivialTransport (i.mono s.subset) l.symm))
 intro f z n w
 obtain ⟨_, d⟩ := w.hasDefiningFunction
 have v := t _ ⟨n.2, d.exterior_iff.self_of_nhds.2 d.zero⟩ n.1
 exact (v.eventually_trivial_meridian w.smoothAt w.isolated).mono fun _ e _ _ => by simp[e]

end DifferentialTopology.Handles

end

end

end OAI
