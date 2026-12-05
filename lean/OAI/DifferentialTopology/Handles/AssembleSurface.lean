module

public import OAI.DifferentialTopology.Handles.GluingValues

/-! Inserting framed surfaces into the punctures of a larger disk. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

namespace TowerStage
variable {m : StageType}
variable {T : HandleSites} {q : ScaledDisk → TowerStage m} {p l : ScaledDisk} {f : ambientSelfMap} {w : BaseFraming T q}

abbrev outletTwist := ScaledDisk → TorusFactor → unitCircle → unitCircle
variable {y : outletTwist} {g : ScaledDisk → FramedSurface}

structure CompatibleTwists (T : HandleSites) (q : ScaledDisk → TowerStage m) (y : outletTwist)
    (g : ScaledDisk → FramedSurface) : Prop where
   matchesTwists : ∀ p ∈ T.sites,∀ l ∈ (q p).surface.sites.sites, y (p.compose l) = (q p).surface.twists l
   matchesCaps : ∀ p ∈ T.sites,∀ l ∈ (q p).surface.sites.sites, g (p.compose l) = (q p).cap l

lemma exists_compatibleTwists (T : HandleSites)
    (q : ScaledDisk → TowerStage m) :∃ y g, CompatibleTwists T q y g := by
 have r (x : ScaledDisk) :∃ y g,∀ p ∈ T.sites,∀ l ∈ (q p).surface.sites.sites, p.compose l = x →
    y = (q p).surface.twists l ∧ g = (q p).cap l := by
    by_cases e : x ∈ (assembledSites T q).sites
    · obtain ⟨u, i, v, h, rfl⟩ := (T.mem_assembled_sites (insertedSites q)).mp e
      refine ⟨(q u).surface.twists v, (q u).cap v, fun p k l m t =>?_⟩
      have := T.compose_unique (insertedSites q) k i m h t
      subst p
      obtain rfl := u.injective_compose t
      exact ⟨rfl, rfl⟩
    exact ⟨fun _ => id, Classical.ofNonempty, fun _ i _ j t =>
     (e (t ▸ T.continuousInto (insertedSites q) i j)).elim⟩
 choose y g a using r
 exact ⟨y, g, fun _ i _ j => (a _ _ i _ j rfl).1,
   fun _ i _ j => (a _ _ i _ j rfl).2⟩

def assembledSurface (c : FramedAttachments.CompatibleCharts T q f w)
    (b : FramedAttachments T q f) (h : CompatibleTwists T q y g) : FramedSurface where
  sites := assembledSites T q
  chart := w
  diffeoOn := c.diffeoOn b
  boundaryFraming := b.frameLoop.congrNear c.attaching_germ_eq.symm
  twists := y
  smoothTwists := by
    intro x v
    obtain ⟨p, i, l, j, rfl⟩ := (T.mem_assembled_sites (insertedSites q)).mp v
    rw [h.matchesTwists _ i _ j]
    exact (q p).surface.smoothTwists _ j
  outletFraming := by
    intro x v r
    obtain ⟨p, i, l, j, rfl⟩ := (T.mem_assembled_sites (insertedSites q)).mp v
    rw [h.matchesTwists _ i _ j]
    exact (c.outgoing_germ_eq i (⟨_, j⟩, r)).symm.left_nullFrameLoop

lemma cap_matches_outgoingBoundary
   (c : FramedAttachments.CompatibleCharts T q f w) (b : FramedAttachments T q f) (h : CompatibleTwists T q y g)
   (e : m =.partiallyCapped) (x : (assembledSurface c b h).sites.sites) :
   SameBoundaryGerm (g x).attachingBoundary.chart ((assembledSurface c b h).outgoingBoundary (x,.first)).chart := by
 rcases x with ⟨v, z⟩
 obtain ⟨p, i, l, j, rfl⟩ := (T.mem_assembled_sites (insertedSites q)).mp z
 change SameBoundaryGerm _ (w ∘ (assembledSites T q).outletChart (p.compose l) .first (y (p.compose l) .first))
 rw[h.matchesTwists _ i _ j, show g ↑(⟨p.compose l, z⟩ : (assembledSurface c b h).sites.sites) = (q p).cap l from h.matchesCaps _ i _ j]
 exact ((q p).boundaryMatches e ⟨l, j⟩).trans (c.outgoing_germ_eq i (⟨_, j⟩, TorusFactor.first))

lemma cap_interior_subset (d : TowerStage m) (e : m =.partiallyCapped)
    (i : p ∈ d.surface.sites.sites) :
    (d.cap p).interiorImage ⊆ d.interiorSupport := fun _ h => Or.inr ⟨e, _, i, h⟩
lemma surface_interior_subset (d : TowerStage m) :
    d.surface.interiorImage ⊆ d.interiorSupport := subset_union_left

lemma disjoint_cap_interior
   (c : FramedAttachments.CompatibleCharts T q f w) (b : FramedAttachments T q f) (h : CompatibleTwists T q y g)
   (e : m =.partiallyCapped) {x} (a : x ∈ (assembledSurface c b h).sites.sites) :
   Disjoint (assembledSurface c b h).image (g x).interiorImage := by
 obtain ⟨p, i, l, j, rfl⟩ := (T.mem_assembled_sites (insertedSites q)).mp a
 rw[h.matchesCaps _ i _ j, FramedSurface.image_eq]
 change Disjoint (w '' (assembledSites T q).zeroSection) _
 rw[c.image b, disjoint_union_left]
 refine ⟨(b.avoidsBase p i).mono_right ((q p).cap_interior_subset e j),?_⟩
 apply disjoint_left.mpr; intros z k
 obtain ⟨u, v, d⟩ := mem_iUnion₂.mp k
 by_cases t : u = p
 · subst u; exact disjoint_left.mp ((q p).disjointFromSurface e l j) d.1
 exact disjoint_left.mp ((b.disjoint v i t).mono_right ((q p).cap_interior_subset e j)) (Or.inl d)

def assemble
   (c : FramedAttachments.CompatibleCharts T q f w) (b : FramedAttachments T q f) (h : CompatibleTwists T q y g) : TowerStage m where
   surface := assembledSurface c b h
   cap := g
   freeFactorUntwisted := by
      rintro ⟨⟨x, r⟩, s⟩ k
      obtain ⟨p, i, l, j, rfl⟩ := (T.mem_assembled_sites (insertedSites q)).mp r
      change y (p.compose l) s = 1
      rw[h.matchesTwists _ i _ j]
      exact (q p).freeFactorUntwisted (⟨l, j⟩, s) k
   capsHaveNoSites := by
      intro e x r
      obtain ⟨p, i, l, j, rfl⟩ := (T.mem_assembled_sites (insertedSites q)).mp r
      rw[h.matchesCaps _ i _ j]
      exact (q p).capsHaveNoSites e l j
   boundaryMatches := cap_matches_outgoingBoundary c b h
   disjointCaps := by
      intro e x r z a k
      obtain ⟨p, i, l, j, rfl⟩ := (T.mem_assembled_sites (insertedSites q)).mp r
      obtain ⟨u, v, d, z, rfl⟩ := (T.mem_assembled_sites (insertedSites q)).mp a
      rw[Function.onFun, h.matchesCaps _ i _ j, h.matchesCaps _ v _ z]
      by_cases l : p = u
      · subst u; exact (q p).disjointCaps e j z (mt (congrArg _) k)
      exact (b.disjoint i v l).mono ((q p).cap_interior_subset e j) ((q u).cap_interior_subset e z)
   disjointFromSurface e _ := disjoint_cap_interior c b h e

lemma assembled_interior_eq_union
   (c : FramedAttachments.CompatibleCharts T q f w) (b : FramedAttachments T q f) (h : CompatibleTwists T q y g) :
   (assemble c b h).interiorSupport = f '' zeroSlice (T.puncturedDisk \ unitCircleSet) ∪ ⋃p ∈ T.sites, (q p).interiorSupport := by
 have n : (assemble c b h).surface.interiorImage = f '' zeroSlice (T.puncturedDisk \ unitCircleSet) ∪ ⋃p ∈ T.sites, (q p).surface.interiorImage := by
   rw[FramedSurface.interiorImage, FramedSurface.image_eq, FramedCircle.support,
     (show SameBoundaryGerm (assemble c b h).surface.attachingBoundary.chart f from c.attaching_germ_eq).image_attachingCircle_eq]
   exact c.interior_eq_union b

 rw [interiorSupport, n, union_assoc]
 simp only [interiorSupport, iUnion_union_distrib,←union_assoc]
 congr 1
 ext x
 simp only [mem_iUnion]
 constructor
 · rintro ⟨e, t, a, u⟩
   obtain ⟨p, i, l, j, rfl⟩ := (T.mem_assembled_sites (insertedSites q)).mp a
   exact ⟨p, i, e, _, j, h.matchesCaps _ i _ j ▸ show x ∈ (g (p.compose l)).interiorImage from u⟩
 rintro ⟨p, i, e, l, j, u⟩
 exact ⟨e, _, T.continuousInto (insertedSites q) i j, show x ∈ (g _).interiorImage from (h.matchesCaps _ i _ j).symm ▸ u⟩

/-- Attach framed stages to the punctures in a larger disk. -/
theorem FramedAttachments.exists_assembled_stage (b : FramedAttachments T q f) :
   ∃ r : TowerStage m, SameBoundaryGerm r.surface.attachingBoundary.chart f ∧
    r.interiorSupport = f '' zeroSlice (T.puncturedDisk \ unitCircleSet) ∪ ⋃p ∈ T.sites, (q p).interiorSupport ∧
    ∀ i : r.surface.Outlet,∃ p ∈ T.sites, (r.surface.outgoingBoundary i).support ⊆ (q p).interiorSupport := by
 obtain ⟨y, g, h⟩ := exists_compatibleTwists T q
 obtain ⟨w, c⟩ := b.exists_compatibleCharts
 refine ⟨assemble c b h, c.attaching_germ_eq, assembled_interior_eq_union c b h,?_⟩
 rintro ⟨⟨x, z⟩, s⟩
 obtain ⟨p, i, l, j, rfl⟩ := (T.mem_assembled_sites (insertedSites q)).mp z
 refine ⟨p, i,?_⟩
 have a : SameBoundaryGerm ((((q p).surface).outgoingBoundary (⟨l, j⟩, s)).chart)
    (((assemble c b h).surface).outgoingBoundary (⟨_, z⟩, s)).chart := by
    change SameBoundaryGerm _ (w ∘ (assembledSites T q).outletChart (p.compose l) s (y (p.compose l) s))
    rw[h.matchesTwists _ i _ j]; exact c.outgoing_germ_eq i (⟨_, j⟩, s)
 rw[←SameBoundaryGerm.framedCircle_image_eq a]
 exact ((q p).surface.outgoingBoundary_subset_interior _).trans (q p).surface_interior_subset

end TowerStage

end DifferentialTopology.Handles

end

end

end OAI
