module

public import OAI.DifferentialTopology.Handles.DisjointRegions

/-! A common radius for punctures around finitely many disk intersections. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

namespace TowerFamily.CrossingResolution

variable {V Y : Set complexTwoSpace} {I : Type} {G : TowerFamily I V} {d : G.Terminal → ambientSelfMap} {l : StageType}
variable (g : CrossingResolution G d Y)

def incidentCrossings (j : G.Terminal) : Set (G.Crossing d) := {b|(g.charts b).firstParam.1 = j}
def center (b : G.Crossing d) : ℂ := (g.charts b).firstParam.2

lemma inj (j : G.Terminal) : InjOn g.center (g.incidentCrossings j) := by
   intro b y a v e
   have t : (g.charts b).firstParam = (g.charts a).firstParam := Prod.ext ((show (g.charts b).firstParam.1 = j from y).trans
     (show (g.charts a).firstParam.1 = j from v).symm) e
   exact Subtype.ext ((g.charts b).surjectiveDifferential.symm.trans (t.symm ▸ (g.charts a).surjectiveDifferential))

def aperture {r : ℝ} (y : 0<r) (b : G.Crossing d) : ScaledDisk := ⟨g.center b, r, y⟩

/-- A common radius for compatible handle sites around the prescribed punctures. -/
structure CompatibleSurfaces (l : StageType) (r : ℝ) (T : G.Terminal → HandleSites) : Prop where
    pos : 0<r
    sites :∀ j, (T j).sites = g.aperture pos '' g.incidentCrossings j
    chartRadius :∀ b, ∀ z : ℂ, ‖z‖<r → (z, 0) ∈ (g.charts b).domain
    transferSupport :∀ b, ∀ M ⊆ G.cappedSupport d, IsOpen (g.regions b\M) →
      (∀ z : ℂ, z ≠ 0 →‖z‖<r → (g.charts b).chart (z, 0) ∉ M) →
      ∃ h : TowerStage l, SameBoundaryGerm h.surface.attachingBoundary.chart ((g.charts b).firstDiskMap ∘ radialScaling r) ∧ h.interiorSupport ⊆ g.regions b\M

lemma exists_sites [Finite I] (m : G.TerminalDisks d) (j : G.Terminal) :
   ∀ᶠr in 𝓝[>] (0:ℝ),∀e:0<r,∃T:HandleSites,T.sites=g.aperture e '' g.incidentCrossings j:=by
 have w : MapsTo g.center (g.incidentCrossings j) (ball 0 1) := by
    intro b h
    exact mem_ball_zero_iff.mpr (m.edges _ (g.charts b).first_mem (by rw[CrossingChart.surjectiveDifferential]; exact b.property.2))
 have : Finite (G.Crossing d) := m.fin.to_subtype
 exact ((exists_handleSites_with_small_radii (toFinite _) (g.inj j) w).filter_mono nhdsWithin_le_nhds).mono
       fun r a e => a _ (fun _ _ => ⟨rfl, le_rfl⟩)

lemma argumentLift (b:G.Crossing d):∀ᶠr in 𝓝[>] (0:ℝ),
    ∀ z : ℂ, ‖z‖<r → (z, 0) ∈ (g.charts b).domain := by
 obtain ⟨a, p, t⟩ := Metric.mem_nhds_iff.mp ((immersionAt_column _).smoothAt.continuousAt
   ((g.charts b).isOpen.mem_nhds (show ((0 : ℂ), (0 : ℂ)) ∈ _ from (g.charts b).containsOrigin)))
 filter_upwards[(eventually_lt_nhds p).filter_mono nhdsWithin_le_nhds] with _ i
 exact fun _ h => t (mem_ball_zero_iff.mpr (h.trans i))

lemma exists_disjoint_cuts [Finite I] (m : G.TerminalDisks d) (l : StageType) :
    ∃ r T, g.CompatibleSurfaces l r T := by
 have : Finite (G.Crossing d) := m.fin.to_subtype
 have t := fun (b : G.Crossing d) => kills_local_meridian l (W := G.cappedSupport d) (g.charts b).diffeoOn (g.charts b).isOpen
    ((g.charts b).thickening m) (fun _ => (g.charts b).outside_diskUnion) (g.admissible b).pos (g.regionsOpen b)
    (fun z s => ⟨(g.admissible b).staysIn _ s, g.segmentSubset _ (mem_image_of_mem _ s)⟩)
    (g.supportAt b).compact (g.supportSubset _) (fun h =>
      (g.admissible b).ne
       ((mem_singleton_iff.mp ((g.supportAt b).intersectionSubset ⟨(g.charts b).imageCenter ▸ h, (g.charts b).mem_diskUnion⟩)).symm))
    (g.supportAt b).killsMeridian
 obtain ⟨r, ⟨⟨u, x⟩, i⟩, y⟩ := ((((eventually_all.mpr t).and (eventually_all.mpr g.argumentLift)).and
     (eventually_all.mpr (g.exists_sites m))).and self_mem_nhdsWithin).exists
 choose T e using fun j => i j y
 exact ⟨_, _, y, e, x, u⟩

variable (d)
def resolvedSupport (T : G.Terminal → HandleSites) : Set complexTwoSpace :=
    G.support ∪⋃j, d j '' zeroSlice (T j).puncturedDisk
variable {d} {r : ℝ} {g} {T : G.Terminal → HandleSites}

lemma Mess.compact_puncturedDisk (j) (m : G.TerminalDisks d) : IsCompact
    (d j '' zeroSlice (T j).puncturedDisk) := by
   refine ((T j).isCompact_puncturedDisk.prod isCompact_singleton).image_of_continuousOn ?_
   rintro ⟨x, z⟩ ⟨y, rfl⟩
   exact (m.genericDisks.localDiffeoAt (j, x) ⟨trivial, y.1⟩).smoothAt.continuousAt.continuousWithinAt

lemma resolvedSupport_sub : resolvedSupport d T ⊆ G.cappedSupport d := by
 apply union_subset subset_union_left (iUnion_subset fun j =>?_ )

 rintro _ ⟨⟨x, z⟩, ⟨a, rfl⟩, rfl⟩
 exact Or.inr ⟨(j, x), ⟨trivial, a.1⟩, rfl⟩
lemma proper [Finite I] (m : G.TerminalDisks d) (o : IsOpen V) : IsOpen (V\resolvedSupport d T) := by
  rw [resolvedSupport,←sdiff_sdiff]
  exact (G.proper o).sdiff (isCompact_iUnion (fun j => Mess.compact_puncturedDisk j m)).isClosed

namespace CompatibleSurfaces
variable (s : g.CompatibleSurfaces l r T)
include s

lemma attachingRegion (b : G.Crossing d) : g.aperture s.pos b ∈ (T (g.charts b).firstParam.1).sites :=
 (s.sites _).symm ▸ mem_image_of_mem _ (show b ∈ _ from rfl)

lemma deleted (b : G.Crossing d) (z : ℂ) (i :‖z‖<r) :
   (g.charts b).firstParam.2 + z ∉ (T (g.charts b).firstParam.1).puncturedDisk := by
 set u := r⁻¹ • z
 have w :‖u‖<1 := by
    unfold u
    rw[norm_smul, norm_inv, inv_mul_lt_iff₀, Real.norm_eq_abs, abs_of_pos s.pos,
      mul_one]
    · exact i
    exact norm_pos_iff.mpr s.pos.ne'
 have e : (g.aperture s.pos b).parametrize u = (g.charts b).firstParam.2 + z := by
   exact congr_arg _ (smul_inv_smul₀ s.pos.ne' z)
 rw[←e]
 intro n
 exact w.not_ge (((T _).mem_puncturedPlane_iff_of_disk (s.attachingRegion b) (w.le.trans one_le_two)).mp n.2)

lemma absent (b : G.Crossing d) : (g.charts b).firstParam.2 ∉
    (T (g.charts b).firstParam.1).puncturedDisk := by
 simpa using s.deleted b 0 (by simpa using s.pos)

lemma outside_puncturedImages (b : G.Crossing d) (z : ℂ) (w : z ≠ 0) (i :‖z‖<r) :
    (g.charts b).chart (z, 0) ∉ resolvedSupport d T := by
 have a := (g.charts b).incidence _ (s.chartRadius _ _ i)
 rintro (m|m)
 · exact a.1.2 m
 obtain ⟨j, ⟨x, y⟩, ⟨u, rfl⟩, p⟩ := mem_iUnion.mp m
 rcases a.2.2 (j, x) ⟨trivial, u.1⟩ p with ⟨_, h⟩|⟨n, _⟩
 · cases h
   exact s.deleted _ _ i u
 exact w n

lemma surjectiveDifferential (m : G.TerminalDisks d)
    {p q : G.Terminal× ℂ}
    (i : p.2 ∈ (T p.1).puncturedDisk) (j : q.2 ∈ (T q.1).puncturedDisk)
    (u :‖p.2‖<1)
    (e : evaluateDiskFamily d p = evaluateDiskFamily d q) : p = q := by
 by_contra w
 have a : p ∈ diskParameters (univ : Set G.Terminal) := ⟨trivial, i.1⟩
 have b : q ∈ diskParameters (univ : Set G.Terminal) := ⟨trivial, j.1⟩
 have h := (m.iff a).mpr u
 let z : G.Crossing d := ⟨_, ⟨_, a, _, b, w, rfl, e.symm⟩, h⟩
 apply s.absent z
 rcases (m.genericDisks.doublePoints a b w h e).2 _ (g.charts z).first_mem (g.charts z).surjectiveDifferential with t|t
 · rw[t]; exact i
 rw[t]; exact j

lemma embedded_puncturedDisk (m : G.TerminalDisks d) (j : G.Terminal) : DiffeoOn (d j)
    (zeroSlice (T j).puncturedDisk) := by
 constructor
 · rintro ⟨x, y⟩ ⟨w, rfl⟩
   exact m.genericDisks.localDiffeoAt (j, x) ⟨trivial, w.1⟩
 rintro ⟨x, u⟩ ⟨a, rfl⟩ ⟨y, v⟩ ⟨b, rfl⟩ n
 rcases (mem_closedUnitDisk_iff.mp a.1).eq_or_lt with w|w
 · rcases (mem_closedUnitDisk_iff.mp b.1).eq_or_lt with t|t
   · have c : attachingCircle (x, 0) := boundary_subset_attachingCircle (mem_unitCircleSet.mpr w)
     have d : attachingCircle (y, 0) := boundary_subset_attachingCircle (mem_unitCircleSet.mpr t)
     exact (G.terminalBoundary j).diffeoOn.injOn c d (Eq.trans ((m.boundaryMatches j).eqOn_attachingCircle c).symm
        (Eq.trans n ((m.boundaryMatches j).eqOn_attachingCircle d)))
   exact Prod.ext (congr_arg Prod.snd (s.surjectiveDifferential m (p := (j, y)) (q := (j, x)) b a t n.symm).symm) rfl
 exact Prod.ext (Prod.mk.inj (s.surjectiveDifferential m (p := (j, x)) (q := (j, y)) a b w n)).2 rfl
end CompatibleSurfaces

def baseInteriors (d : G.Terminal → ambientSelfMap) (T : G.Terminal → HandleSites)
    (j : G.Terminal) : Set complexTwoSpace := d j '' zeroSlice ((T j).puncturedDisk\unitCircleSet)
lemma norm_lt_one {z : ℂ} {j : G.Terminal} (w : z ∈ (T j).puncturedDisk\unitCircleSet) :‖z‖<1 :=
  lt_of_le_of_ne (mem_closedUnitDisk_iff.mp w.1.1) (mt mem_unitCircleSet.mpr w.2)
lemma puncturedImage_subset (j : G.Terminal) : d j '' zeroSlice
    (T j).puncturedDisk ⊆ resolvedSupport d T :=
   fun _ x => Or.inr (mem_iUnion.mpr ⟨j, x⟩)
lemma remainder_subset (j : G.Terminal) : baseInteriors d T j ⊆ resolvedSupport d T :=
   (image_mono (prod_mono sdiff_subset Subset.rfl)).trans (puncturedImage_subset j)
lemma remainder_subset_complement (m : G.TerminalDisks d) (j : G.Terminal) :
    baseInteriors d T j ⊆ V\G.support := by
   rintro _ ⟨⟨x, _⟩, ⟨w, rfl⟩, rfl⟩
   exact (m.framed j).image _ (norm_lt_one w)

lemma CompatibleSurfaces.pairwise_disjoint_remainders (s : g.CompatibleSurfaces l r T)
    (m : G.TerminalDisks d) : Pairwise (Disjoint on baseInteriors d T) := by
   refine fun j k n => disjoint_left.mpr ?_
   rintro _ ⟨⟨x, _⟩, ⟨w, rfl⟩, rfl⟩ ⟨⟨y, _⟩, ⟨z, rfl⟩, h⟩
   exact n (Prod.mk.inj (s.surjectiveDifferential m (p := (j, x)) (q := (k, y)) w.1 z.1 (norm_lt_one w) h.symm)).1

end TowerFamily.CrossingResolution

end DifferentialTopology.Handles

end

end

end OAI
