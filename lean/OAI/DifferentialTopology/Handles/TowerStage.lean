module

public import OAI.DifferentialTopology.Handles.AssembleSurface

/-! A single framed stage with optional caps at the outgoing circles. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

/--
Connected intersection of the core with each attached piece. Distinct pieces may meet only on
the core.
-/
lemma HasInessentialNeighborhood.iUnion {X I : Type}[TopologicalSpace X]
   [LocallyPathConnectedSpace X][T2Space X]
   {V K : Set X} {a : I → Set X} {S : Set I}
   (k : IsCompact K) (h : S.Finite) (c :∀ i ∈ S, IsCompact (a i))
   (p :∀ i ∈ S, IsPreconnected (K ∩ a i))
   (g :∀ i ∈ S,∀ j ∈ S, i ≠ j → a i ∩ a j ⊆ K)
   (w : HasInessentialNeighborhood V K) (t :∀ i ∈ S, HasInessentialNeighborhood V (a i)) :
   HasInessentialNeighborhood V (K ∪ ⋃i ∈ S, a i) := by
 induction S, h using Finite.induction_on with
 | empty => simpa using w
 | @insert i S n f ih =>
   have s := subset_insert i S
   have u := ih (fun _ x => c _ (s x)) (fun _ x => p _ (s x))
     (fun _ x _ y => g _ (s x) _ (s y)) (fun _ x => t _ (s x))
   rw[biUnion_insert, union_left_comm, union_comm]
   refine HasInessentialNeighborhood.union (k.union (f.isCompact_biUnion (fun j x => c _ (s x)))) (c _ (mem_insert ..))
     ?_ u (t _ (mem_insert ..))
   convert p i (mem_insert ..) using 1
   apply Subset.antisymm _ (inter_subset_inter_left _ subset_union_left)
   rintro x ⟨(y|z), e⟩
   · exact ⟨y, e⟩
   obtain ⟨j, m, z⟩ := mem_iUnion₂.mp z
   exact ⟨g _ (mem_insert ..) _ (s m) (fun v => n (v.symm ▸ m)) ⟨e, z⟩, e⟩

namespace FramedSurface
variable {t : FramedSurface} {U : Set complexTwoSpace}
lemma span_by (r : TorusFactor)
   (u : t.image ⊆ U)
   (g :∀ p : t.sites.sites, TrivialBoundaryTransport U (t.outgoingBoundary (p, r)).circle) :
   TrivialBoundaryTransport U t.attachingBoundary.circle :=
   t.circle_attachingBoundary.symm ▸ t.sites.trivial_boundary_transport t.continuousOn_parametrization (t.mapsTo_image.mono_right u) (fun _ h => ⟨r, t.circle_outgoingBoundary (⟨_, h⟩, r) ▸ g ⟨_, h⟩⟩)

lemma inessentialNeighborhood (o : IsOpen U) (u : t.image ⊆ U)
   (g :∀ i : t.Outlet, TrivialBoundaryTransport U (t.outgoingBoundary i).circle) :
   HasInessentialNeighborhood U t.image := by
 apply t.sites.inessentialNeighborhood t.continuousOn_parametrization t.embeddingOn_parametrization.injOn (t.mapsTo_image.mono_right u) o
 intro p i r
 rw[← t.circle_outgoingBoundary (⟨p, i⟩, r)]; exact g _

lemma no_ports (e : t.sites.sites =∅) : IsEmpty t.Outlet :=
 ⟨fun i => Set.notMem_empty _ (Set.mem_of_subset_of_mem (le_of_eq e) i.1.prop)⟩
lemma empty_span (e : t.sites.sites =∅) (u : t.image ⊆ U) :
    TrivialBoundaryTransport U t.attachingBoundary.circle :=
 t.span_by .second u fun p => ((t.no_ports e).false (p,.second)).elim
end FramedSurface

namespace TowerStage
variable {m : StageType} (r : TowerStage m) {p q : ScaledDisk} {V : Set complexTwoSpace}
abbrev Outlet := {i : r.surface.Outlet // IsFreeFactor m i.2}

def outletCircle (i : r.Outlet) : FramedCircle := r.surface.outgoingBoundary i.1
def support := r.surface.image ∪ r.capInteriors
lemma body : r.surface.image ⊆ r.support := subset_union_left
lemma inlet_subset : r.surface.attachingBoundary.support ⊆ r.support :=
    r.surface.attachingBoundary_subset_image.trans r.body
lemma interiorSupport_eq : r.interiorSupport = r.support\r.surface.attachingBoundary.support := by
   have d : Disjoint r.capInteriors r.surface.image := by
     refine disjoint_left.mpr ?_
     rintro x ⟨u, p, y, h⟩
     exact disjoint_right.mp (r.disjointFromSurface u p y) h
   rw[support, union_sdiff_distrib,
      sdiff_eq_left.mpr (d.mono_right r.surface.attachingBoundary_subset_image)]
   rfl

lemma nostrict : r.interiorSupport ⊆ r.support := by rw [r.interiorSupport_eq]; exact sdiff_subset
lemma support_eq_union : r.support = r.interiorSupport ∪ r.surface.attachingBoundary.support := by
   rw[r.interiorSupport_eq, sdiff_union_of_subset r.inlet_subset]

lemma direct (i : r.surface.Outlet) :
    (r.surface.outgoingBoundary i).support ⊆ r.interiorSupport :=
    (r.surface.outgoingBoundary_subset_interior _).trans r.surface_interior_subset
lemma tips (i : r.Outlet) : (r.outletCircle i).support ⊆ r.interiorSupport := r.direct i.1

lemma caps_attach (e : m =.partiallyCapped) (i : p ∈ r.surface.sites.sites) :
   (r.cap p).attachingBoundary.support ⊆ r.surface.interiorImage := by
 rw[(show SameBoundaryGerm (r.cap p).attachingBoundary.chart _ from r.boundaryMatches e ⟨_, i⟩).framedCircle_image_eq]
 exact r.surface.outgoingBoundary_subset_interior _

lemma caps (e : m =.partiallyCapped) (i : p ∈ r.surface.sites.sites) :
    (r.cap p).image ⊆ r.interiorSupport := by
  rw[(r.cap p).image_eq_interior_union_boundary]
  exact union_subset (r.cap_interior_subset e i)
    ((r.caps_attach e i).trans r.surface_interior_subset)

lemma contact (e : m =.partiallyCapped) (i : p ∈ r.surface.sites.sites) :
  r.surface.image ∩ (r.cap p).image = (r.cap p).attachingBoundary.support := by
  apply Subset.antisymm _ (subset_inter ((r.caps_attach e i).trans sdiff_subset) (r.cap p).attachingBoundary_subset_image)
  rintro x ⟨y, z⟩
  by_contra d
  exact disjoint_left.mp (r.disjointFromSurface e p i) y ⟨z, d⟩

lemma border (e : m =.partiallyCapped) (i : p ∈ r.surface.sites.sites)
    (j : q ∈ r.surface.sites.sites) (d : p ≠ q) :
  (r.cap p).image ∩ (r.cap q).image ⊆ r.surface.image := by
  rintro x ⟨y, z⟩
  by_contra n
  exact disjoint_left.mp (r.disjointCaps e i j d)
    ⟨y, fun x => n (r.caps_attach e i x).1⟩ ⟨z, fun x => n (r.caps_attach e j x).1⟩

lemma support_eq_caps_union (e : m =.partiallyCapped) :
    r.support = r.surface.image ∪ ⋃p ∈ r.surface.sites.sites, (r.cap p).image := by
 apply Subset.antisymm _ (union_subset r.body (iUnion₂_subset
      fun _ i => (r.caps e i).trans r.nostrict))
 rintro x (i|⟨_, p, j, w⟩)
 · exact Or.inl i
 exact Or.inr (mem_iUnion₂.mpr ⟨_, j, w.1⟩)
lemma support_of_single_sheet (n : m ≠.partiallyCapped) :
    r.support = r.surface.image := by simp [support, capInteriors, n]

lemma compact_support : IsCompact r.support := by
  by_cases e : m =.partiallyCapped
  · rw[r.support_eq_caps_union e]
    exact r.surface.isCompact_image.union (r.surface.sites.finite.isCompact_biUnion fun p _ => (r.cap p).isCompact_image)
  rw[r.support_of_single_sheet e]; exact r.surface.isCompact_image

lemma cap_trivialBoundaryTransport (e : m =.partiallyCapped) (p : r.surface.sites.sites)
  (v : r.support ⊆ V) :
  TrivialBoundaryTransport V (r.surface.outgoingBoundary (p,.first)).circle :=
 (r.boundaryMatches e p).circle_eq ▸ FramedSurface.empty_span (r.capsHaveNoSites e p p.prop)
     (((r.caps e p.prop).trans r.nostrict).trans v)

lemma trivialBoundaryTransport_of_closed (e : m =.partiallyCapped) (v : r.support ⊆ V) :
  TrivialBoundaryTransport V r.surface.attachingBoundary.circle :=
 r.surface.span_by .first (r.body.trans v) fun p => r.cap_trivialBoundaryTransport e p v

lemma trivialBoundaryTransport
    (v : r.surface.image ⊆ V) (c :∀ i : r.Outlet, TrivialBoundaryTransport V (r.outletCircle i).circle) :
    TrivialBoundaryTransport V r.surface.attachingBoundary.circle :=
  r.surface.span_by .second v fun p => c ⟨(p,.second), Or.inr rfl⟩

lemma inessentialNeighborhood (o : IsOpen V)
    (v : r.support ⊆ V)
    (g :∀ i : r.Outlet, TrivialBoundaryTransport V (r.outletCircle i).circle) :
   HasInessentialNeighborhood V r.support := by
 have h : HasInessentialNeighborhood V r.surface.image := by
   apply FramedSurface.inessentialNeighborhood o (r.body.trans v)
   intro i
   by_cases d : IsFreeFactor m i.2
   · exact g ⟨i, d⟩
   obtain ⟨p, u⟩ := i
   obtain ⟨e, rfl⟩ := stage_and_factor_of_not_isFreeFactor d
   exact r.cap_trivialBoundaryTransport e p v

 by_cases e : m =.partiallyCapped
 · rw[r.support_eq_caps_union e]
   exact HasInessentialNeighborhood.iUnion r.surface.isCompact_image r.surface.sites.finite (fun p _ => (r.cap p).isCompact_image)
     (fun p i => by rw[r.contact e i]; exact FramedCircle.isPreconnected_image _)
     (fun _ i _ j => r.border e i j)
     h (fun p i => FramedSurface.inessentialNeighborhood o
       (((r.caps e i).trans r.nostrict).trans v)
       (fun k => ((FramedSurface.no_ports (r.capsHaveNoSites e p i)).false k).elim))
 rwa[r.support_of_single_sheet e]

end TowerStage

end DifferentialTopology.Handles

end

end

end OAI
