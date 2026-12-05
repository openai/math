module

public import OAI.DifferentialTopology.Handles.TowerCoordinates
public import OAI.DifferentialTopology.Handles.MoveOutlets

namespace OAI

@[expose] public section

/-! Replacing a base. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

namespace FramedSurface
/-- Reparametrization preserving the twists and germs of the outgoing circles. -/
structure Reparametrization (t k : FramedSurface) (φ : ScaledDisk → ScaledDisk) : Prop where
 bijOn : BijOn φ k.sites.sites t.sites.sites
 matchesTwists :∀ p ∈ k.sites.sites, k.twists p = t.twists (φ p)
 matchesOutlets :∀ p ∈ k.sites.sites,∀ r,
    SameBoundaryGerm (k.chart ∘ k.sites.outletChart p r (k.twists p r))
         (t.chart ∘ t.sites.outletChart (φ p) r (t.twists (φ p) r))
end FramedSurface

namespace TowerStage
variable {m : StageType} (r : TowerStage m) {k : FramedSurface} {φ : ScaledDisk → ScaledDisk}

def replaceSurface (K : Set complexTwoSpace) := K ∪ r.capInteriors

def reparametrize (j : r.surface.Reparametrization k φ)
  (p : Disjoint k.image r.capInteriors) :
   TowerStage m where
   surface := k
   freeFactorUntwisted := by
     rintro ⟨⟨x, i⟩, u⟩ b
     change k.twists x u = 1
     rw[j.matchesTwists _ i]
     exact r.freeFactorUntwisted (⟨_, j.bijOn.mapsTo i⟩, u) b
   cap y := r.cap (φ y)
   capsHaveNoSites := fun e _ i => r.capsHaveNoSites e _ (j.bijOn.mapsTo i)
   boundaryMatches := fun e y => (r.boundaryMatches e ⟨_, j.bijOn.mapsTo y.2⟩).trans
      (j.matchesOutlets _ y.2 .first).symm
   disjointCaps := fun e _ i _ n d => r.disjointCaps e (j.bijOn.mapsTo i) (j.bijOn.mapsTo n)
     (mt (j.bijOn.injOn i n) d)
   disjointFromSurface := fun e _ i => Disjoint.mono_right (fun y w => show y ∈ r.capInteriors from
      ⟨e, _, j.bijOn.mapsTo i, w⟩) p

lemma replace_framedSurface (j : r.surface.Reparametrization k φ)
    (p : Disjoint k.image r.capInteriors) :
   ∃ s : TowerStage m, s.surface = k ∧ s.support = r.replaceSurface k.image ∧
      ∃ D : s.Outlet → r.Outlet, Bijective D ∧ ∀ i, SameBoundaryGerm (s.outletCircle i).chart (r.outletCircle (D i)).chart := by
 let s := r.reparametrize j p
 refine ⟨s, rfl,?_, (fun i => ⟨(⟨_, j.bijOn.mapsTo i.val.1.2⟩, i.val.2), i.prop⟩), ⟨?_,?_⟩,
    (fun z => j.matchesOutlets _ z.1.1.2 z.1.2)⟩
 · change k.image ∪ s.capInteriors = k.image ∪ r.capInteriors
   congr 1
   ext q
   constructor
   · rintro ⟨e, x, y, w⟩; exact ⟨e, _, j.bijOn.mapsTo y, w⟩
   rintro ⟨e, x, y, w⟩
   obtain ⟨b, u, rfl⟩ := j.bijOn.surjOn y
   exact ⟨e, _, u, w⟩
 · intro x y e
   replace e := congrArg Subtype.val e
   exact Subtype.ext (Prod.ext
     (Subtype.ext (j.bijOn.injOn x.1.1.prop y.1.1.prop
       (congrArg Subtype.val (Prod.ext_iff.mp e).1)))
     (Prod.ext_iff.mp e).2)
 rintro ⟨⟨⟨x, h⟩, u⟩, v⟩
 obtain ⟨q, t, rfl⟩ := j.bijOn.surjOn h
 exact ⟨⟨(⟨q, t⟩, u), v⟩, rfl⟩

end TowerStage
namespace Tower
variable {m : StageType} (r : TowerStage m)
   (h : r.Outlet → Tower)
   {k : FramedSurface} {φ : ScaledDisk → ScaledDisk}

def replaceBase (A : Set complexTwoSpace)
     := r.replaceSurface A ∪ ⋃i, (h i).interiorSupport

lemma use_image (o : (attach r h).Admissible) :
   replaceBase r h r.surface.image = (attach r h).support := by
  unfold replaceBase TowerStage.replaceSurface
  change r.support ∪ _ = _
  rw[support]
  apply Subset.antisymm <| union_subset_union (Subset.refl _)
    (iUnion_mono fun i => (h i).nostrict)
  refine union_subset subset_union_left <| iUnion_subset fun i =>?_
  rw [(h i).support_eq_union]
  exact union_subset (fun _ v => Or.inr <| mem_iUnion.mpr ⟨_, v⟩)
      ((o.entry_interiorSupport i).trans (r.nostrict.trans subset_union_left))

def upperStages :=
   r.capInteriors ∪ ⋃i, (h i).interiorSupport
lemma before (A) : replaceBase r h A = A ∪ upperStages r h := union_assoc ..

lemma upperStages_interiorSupport (o : (attach r h).Admissible) :
   upperStages r h ⊆ (attach r h).interiorSupport :=
   union_subset (subset_union_right.trans (stageInterior_subset h))
    (iUnion_subset fun i => (h i).nostrict.trans (o.inside i))

lemma dis_upperStages (o : (attach r h).Admissible) :
   Disjoint r.surface.image (upperStages r h) := by
 apply disjoint_union_right.mpr
 refine ⟨disjoint_right.mpr ?_, disjoint_iUnion_right.mpr fun i => (o.interior_disjoint i).symm.mono_left r.body⟩
 rintro x ⟨e, y, i, z⟩ d
 exact disjoint_left.mp (r.disjointFromSurface e _ i) d z

lemma adjust (o : (attach r h).Admissible) (t : r.surface.Reparametrization k φ)
    (safe : Disjoint k.image (upperStages r h)) :
    ∃ x : Tower, x.Admissible ∧ x.attachingBoundary = k.attachingBoundary ∧
        x.support = replaceBase r h k.image ∧ ∀ l, (attach r h).HasLevels l → x.HasLevels l := by
 obtain ⟨s, rfl, a, d, i, p⟩ := r.replace_framedSurface t (safe.mono_right subset_union_left)
 have b : (attach s (h ∘ d)).Admissible := by
   refine Admissible.make (fun j => o.sub (d j))
     (fun j => (o.entry (d j)).trans (p j).symm) ?_
     (fun _ _ e => o.apart (mt (i.injective ·) e))
   intro j
   rw[a]
   exact disjoint_union_right.mpr
      ⟨(safe.mono_right (show (h (d j)).interiorSupport ⊆ upperStages r h from
          fun _ w => Or.inr <| mem_iUnion.mpr ⟨_, w⟩)).symm,
        (o.interior_disjoint (d j)).mono_right subset_union_right⟩
 refine ⟨_, b, rfl,?_,?_⟩
 · rw [←use_image _ _ b]
   change s.support ∪ ⋃j, (h (d j)).interiorSupport = _
   rw [a, i.surjective.iUnion_comp (g := fun z => (h z).interiorSupport)]; rfl
 intro l k
 obtain ⟨n, rfl, m⟩ := k
 exact depth_attach.mpr ⟨rfl, fun j => m (d j)⟩

end Tower

end DifferentialTopology.Handles

end

end

end OAI
