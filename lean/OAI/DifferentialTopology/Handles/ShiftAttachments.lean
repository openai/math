module

public import OAI.DifferentialTopology.Handles.UncappedTowers
public import OAI.DifferentialTopology.Handles.ThickenFillings
public import OAI.DifferentialTopology.Handles.PairedFamilies

/-! Crossing paths for translated attaching circles. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

namespace CollaredTower
variable {V O : Set complexTwoSpace} {t : CollaredTower V} {d : t.TerminalFamily}

structure CrossingPath (S F : Set complexTwoSpace) (z : circleMap) (a : Finset circleMap) : Prop where
    path : ContinuousInto z S
    auxiliaryPaths :∀ x ∈ a, ContinuousInto x S
    implication : BoundaryTransportRelation S z a
    boundsDisks :∀ x ∈ a, TrivialBoundaryTransport F x

lemma CrossingPath.crossingPath_of_surface
   {c : FramedSurface}
   {S F : Set complexTwoSpace}
   {f : complexTwoSpace → complexTwoSpace}
   (n : Continuous f)
   (s : f '' c.image ⊆ S)
   (v :∀ i : c.Outlet, TrivialBoundaryTransport F (f ∘ (c.outgoingBoundary i).circle)) :
   ∃ a, CrossingPath S F (f ∘ c.attachingBoundary.circle) a := by
 set x := fun i : c.Outlet => f ∘ (c.outgoingBoundary i).circle
 set a := (show (range x).Finite from finite_range _).toFinset
 have r :∀ i : c.Outlet, x i ∈ a := fun i => (Set.Finite.mem_toFinset _).mpr (mem_range_self i)
 have c₀ :∀ y ∈ a,∃ i : c.Outlet, x i = y := fun y w => show y ∈ range x from (Set.Finite.mem_toFinset _).mp w
 refine ⟨a, ⟨⟨n.comp c.attachingBoundary.continuous_circle, fun _ => s (mem_image_of_mem _ (c.attachingBoundary_subset_image (c.attachingBoundary.circle_mem_image _)))⟩, ?_, ?_, ?_⟩⟩
 · intro y w; obtain ⟨i, rfl⟩ := c₀ y w
   exact ⟨n.comp (c.outgoingBoundary _).continuous_circle, fun _ => s (mem_image_of_mem _
         ((c.outgoingBoundary_subset_interior _ ((c.outgoingBoundary _).circle_mem_image _)).1))⟩
 · intro G _ H h w
   rw[c.circle_attachingBoundary]
   refine c.sites.boundary_holonomy_eq_one (h.pullback (n.comp_continuousOn c.continuousOn_parametrization)
      (fun _ i => s (mem_image_of_mem f (c.mapsTo_image i)))) ?_
   intro p i
   have := w _ (r (⟨p, i⟩,.first)) _ (r (⟨p, i⟩,.second)) (by
      unfold x; rw[c.circle_outgoingBoundary, c.circle_outgoingBoundary]; rfl)
   unfold x at this; rw [c.circle_outgoingBoundary, c.circle_outgoingBoundary] at this
   exact this
 intro y w; obtain ⟨i, rfl⟩ := c₀ y w; exact v i

lemma AdmissibleCaps.exists_crossingPath
 (b : t.AdmissibleCaps d) {f : complexTwoSpace → complexTwoSpace} (h : Continuous f)
 {S F : Set complexTwoSpace}
 (s : f '' t.tower.attachingCircles ⊆ S) (e : f '' t.cappedCircles d ⊆ F) :
 ∃ a, CrossingPath S F (f ∘ t.collar.boundary.circle) a := by
 obtain ⟨r, k, u, _⟩ := Tower.exists_attachment_of_depth_cons b.uncappedRoot.choose_spec
 have g : (Tower.attach r k).Admissible := u ▸ t.admissible
 have p :∀ i : (Tower.attach r k).Terminal, TrivialBoundaryTransport (t.cappedCircles d) ((Tower.attach r k).terminalBoundary i).circle := by

   rw[←u]
   exact fun i => (b.terminals.trivialBoundaryTransport ⟨(), i⟩).mono subset_union_right
 rw[←t.sameBoundary.circle_eq, u]
 rw[u] at s
 apply CrossingPath.crossingPath_of_surface h ((image_mono (show r.surface.image ⊆ _ from subset_union_left)).trans s)

 intro i
 let l : r.Outlet := ⟨i, Or.inl rfl⟩
 rw [show (r.surface.outgoingBoundary i).circle = (k l).attachingBoundary.circle from (g.entry l).symm.circle_eq]
 apply TrivialBoundaryTransport.map _ h.continuousOn (image_subset_iff.mp e)
 exact (g.sub l).trivialBoundaryTransport
   ((subset_iUnion (fun j => (k j).attachingCircles) l).trans (subset_union_right.trans
       ((show (Tower.attach r k).attachingCircles ⊆ t.cappedCircles d from u ▸ subset_union_left))))
   (fun j => p ⟨l, j⟩)

def movedBoundary (t : CollaredTower V) (f : complexTwoSpace → complexTwoSpace) : circleMap :=
    f ∘ t.collar.boundary.circle

lemma AdmissibleCaps.exists_relative_perturbation {J : Type}[Finite J]
   (b : t.AdmissibleCaps d)
   {f : J → complexTwoSpace → complexTwoSpace} {R : J → Set complexTwoSpace}
   (cs :∀ j, Continuous (f j))
   (o : IsOpen O)
   (y : O ⊆ V\t.support)
   (c :∀ j, IsCompact (R j))
   (w :∀ j, CountablyParametrized 2 (R j))
   (u :∀ j, f j '' t.tower.attachingCircles ⊆ R j)
   (e :∀ j, f j '' t.cappedCircles d ⊆ O)
   (a : Pairwise (Disjoint on R))
   (s : Pairwise (fun j k => Disjoint (f j '' t.cappedCircles d) (R k)))
   (l :∀ j, Disjoint (R j) (diskImages d univ)) :
 ∃ (g : t.TerminalFamily) (K : J → Set complexTwoSpace),
   t.singletonFamily.TerminalDisks g ∧ RelativeDiskPerturbation d g univ O ∧
   Pairwise (Disjoint on K) ∧
   ∀ j, R j ⊆ K j ∧ K j ⊆ R j ∪ O ∧ Disjoint (K j) (diskImages g univ) ∧ IsCompact (K j) ∧ TrivialBoundaryTransport (K j) (t.movedBoundary (f j)) := by
 choose i h using fun j => b.exists_crossingPath (cs j)
       (subset_inter ((image_mono subset_union_left).trans (e j))
        (u j))
       (fun x (p : x ∈ f j '' t.cappedCircles d) => show x ∈ availableOpenSet O R j from ⟨e j p, fun m => by
          obtain ⟨k, v, n⟩ := mem_iUnion₂.mp m; exact disjoint_left.mp (s v) p n⟩)
 have z : RelativeFillingData O R (fun j => t.movedBoundary (f j)) i := ⟨o, c, w, a, fun j => (h j).path,
        fun j => (h j).auxiliaryPaths, fun j => (h j).boundsDisks, fun j => (h j).implication⟩
 rw[← t.singletonFamily_w] at y
 obtain ⟨g, K, v, _, n, k, r⟩ := z.realize_fillings (b.terminals.genericDisks.mono .rfl y)
    (fun j m p => b.terminals.edges j m (y p)) l
 exact ⟨_, _, b.terminals.update n y v, n, k, fun j =>
    let p := r j; ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.mono inter_subset_left⟩⟩

end CollaredTower

lemma FramedSurface.parametrizable_image (c : FramedSurface) : CountablyParametrized 2 c.image := by
 apply countablyParametrized_source _ c.embeddingOn_parametrization.smoothAt
 intro x n
 have e := (c.diffeoOn.localDiffeoAt (x, 0) ⟨n, rfl⟩).same
 rw[localDim_split, localDim_eq_finrank, Complex.finrank_real_complex, localDim_complexTwoSpace] at e
 change localDim x+2 = 4 at e; omega

lemma Tower.parametrizable_sheets (x : Tower) : CountablyParametrized 2 x.attachingCircles := by
 induction x with
 | terminal g => exact g.parametrizedDimension.mono (by decide)
 | attach r h i => exact r.surface.parametrizable_image.union (countablyParametrized_iUnion i)

end DifferentialTopology.Handles

end

end

end OAI
