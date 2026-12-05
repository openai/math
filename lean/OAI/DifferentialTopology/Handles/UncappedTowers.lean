module

public import OAI.DifferentialTopology.Handles.ParallelHeights

/-! Height translations on towers with partially capped outgoing circles. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

namespace CollaredTower

variable {V : Set complexTwoSpace} {t : CollaredTower V} {d : t.TerminalFamily}

def cappedSupport (t : CollaredTower V) (d : t.TerminalFamily) : Set complexTwoSpace :=
    t.tower.support ∪ diskImages d univ
def cappedCircles (t : CollaredTower V) (d : t.TerminalFamily) : Set complexTwoSpace :=
    t.tower.attachingCircles ∪ diskImages d univ

lemma cappedSupport_subset : t.cappedSupport d ⊆ t.singletonFamily.cappedSupport d :=
    union_subset_union
    (t.image.trans t.singletonFamily_w.ge) Subset.rfl
lemma inlet_subset_sheetUnion : t.collar.boundary.support ⊆ t.tower.attachingCircles :=
    t.sameBoundary.framedCircle_image_eq ▸ Tower.inlet_subset_sheets _
lemma support_subset_cappedSupport : t.tower.support ⊆ t.cappedSupport d := subset_union_left
lemma cappedCircles_in : t.cappedCircles d ⊆ t.cappedSupport d :=
    union_subset_union t.tower.attachingCircles_in Subset.rfl

namespace AdmissibleCaps
variable (b : t.AdmissibleCaps d)
include b

lemma compact : IsCompact (t.cappedSupport d) :=
    t.tower.compact_support.union b.terminals.compact_support
lemma compact_cappedCircles : IsCompact (t.cappedCircles d) :=
    t.tower.compact_sheets.union b.terminals.compact_support

lemma preimage_subset_circle {i} {x : ℂ}
    (a : x ∈ closedUnitDisk) (m : diskMap (d i) x ∈ t.support) : x ∈ unitCircleSet := by
 rcases (mem_closedUnitDisk_iff.mp a).eq_or_lt with w|w
 · exact mem_unitCircleSet.mpr w
 exact ((b.terminals.framed i).image x w).2 (t.singletonFamily_w.symm ▸ m) |>.elim

lemma intersection_subset_sheets : t.support ∩ diskImages d univ ⊆ t.tower.attachingCircles := by
 rintro x ⟨n, p, i, rfl⟩
 exact Tower.outlet_subset_sheets _ _ <| b.terminals.rim (mem_unitCircleSet.mp (b.preimage_subset_circle i.2 n))

lemma circleIntersection_subset_sheets : t.cappedCircles d ∩ t.support ⊆ t.tower.attachingCircles := fun _ a => a.1.elim
    id (fun h => b.intersection_subset_sheets ⟨a.2, h⟩)

lemma inter_collar_eq : t.cappedSupport d ∩ t.collar.support = t.collar.boundary.support := by
 refine Subset.antisymm ?_ (subset_inter ((t.sameBoundary.framedCircle_image_eq.symm ▸ t.tower.inlet_subset).trans support_subset_cappedSupport) t.collar.containsBoundary)
 rw[←t.union_at]
 rintro x ⟨(m|m), w⟩
 · exact ⟨w, m⟩
 exact ⟨w, t.tower.attachingCircles_in (b.intersection_subset_sheets ⟨t.collarAgreement w, m⟩)⟩

lemma exists_adapted_translation :
   ∃ q : HeightTranslation, q.TranslatesNear t.tower.attachingCircles (t.cappedSupport d) ∧ q.AdaptedCircle t.collar.boundary := by
 obtain ⟨q, k, u, v⟩ := t.admissible.exists_adapted_translation
 refine ⟨q, ⟨k.translates,?_⟩, u.congrNear t.sameBoundary.symm⟩
 intro x a
 have h(i:t.singletonFamily.Terminal): ∀ᶠy in 𝓝 x,∀z∈closedUnitDisk,
    diskMap (d i) z = y → q.height (diskMap (d i) z) = 0 := by
   apply isCompact_closedUnitDisk.eventually_forall_fiber (b.terminals.genericDisks.continuousOn_diskMap trivial)
   intro z m g
   have w := b.preimage_subset_circle m (g.symm ▸ t.image (t.tower.attachingCircles_in a))
   have s : q.HeightChart (d i) (z, 0) := ((v i.2) _ (boundary_subset_attachingCircle w)).congrNear
       ((b.terminals.boundaryMatches i).compactOpenNhds (boundary_subset_attachingCircle w))
   filter_upwards[eventually_nhdsWithin_of_eventually_nhds <|
       (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually s.height_eq]
     with k r using r
 filter_upwards[k.heightZero x a, eventually_all.mpr h] with _ e f a'
 rcases a' with g|⟨p, j, rfl⟩
 · exact e g
 exact f p.1 p.2 j.2 rfl

lemma extend_adapted_translation {T : Set complexTwoSpace}
  (c : IsCompact T) (a : T ⊆ t.collar.support)
  {q : HeightTranslation} (s : q.TranslatesNear T T) (g : q.AdaptedCircle t.collar.boundary) :
   ∃ r : HeightTranslation, r.GlobalTranslation ∧
     r.TranslatesNear (t.tower.attachingCircles ∪ T) (t.cappedSupport d ∪ T) ∧ r.SameGerm q T := by
 obtain ⟨p, m, f⟩ := b.exists_adapted_translation
 have o : t.cappedSupport d ∩ T ⊆ t.collar.boundary.support := by rw[←b.inter_collar_eq]; exact inter_subset_inter Subset.rfl a
 obtain ⟨v, n, _, k⟩ := m.glue s (t.tower.compact_sheets) (b.compact) c c
    inter_subset_right
    (by rw[inter_comm]; exact o.trans inlet_subset_sheetUnion)
    ((f.agree g).mono ((inter_subset_inter (t.tower.attachingCircles_in.trans support_subset_cappedSupport) Subset.rfl).trans o))
 obtain ⟨r, j, l, h⟩ := n.extend (t.tower.compact_sheets.union c)
 exact ⟨_, h, j, (l.mono subset_union_right).trans k⟩

/-- Disjointness of the attaching circles and the capped support under distinct small translations. -/
lemma separate {T : Set complexTwoSpace}
  (c : IsCompact T)
  {q : HeightTranslation} (h : q.TranslatesNear (t.tower.attachingCircles ∪ T) (t.cappedSupport d ∪ T)) (s : q.GlobalTranslation) :
   ∀ᶠp in 𝓝 (0:ℝ×ℝ),p.1≠p.2→
       Disjoint (q.shift p.1 '' (t.tower.attachingCircles ∪ T)) (q.shift p.2 '' (t.cappedSupport d ∪ T)) ∧
       Disjoint (q.shift p.1 '' t.cappedCircles d) (q.shift p.2 '' (t.tower.support ∪ T)) := by
 have w : t.cappedCircles d ∩ (t.tower.support ∪ T) ⊆ t.tower.attachingCircles ∪ T := by
   rintro x ⟨l, (m|m)⟩
   · exact Or.inl (b.circleIntersection_subset_sheets ⟨l, t.image m⟩)
   exact Or.inr m
 filter_upwards[h.separate s (t.tower.compact_sheets.union c) (b.compact.union c)
    (union_subset_union (t.tower.attachingCircles_in.trans support_subset_cappedSupport) Subset.rfl) Subset.rfl inter_subset_left,
   h.separate s b.compact_cappedCircles (t.tower.compact_support.union c)
    (cappedCircles_in.trans subset_union_left) (union_subset_union support_subset_cappedSupport Subset.rfl) w] with p i j n using ⟨i n, j n⟩

end AdmissibleCaps
end CollaredTower
end DifferentialTopology.Handles

end

end

end OAI
