module

public import OAI.DifferentialTopology.Handles.RegularSheets
public import OAI.DifferentialTopology.Handles.AdditiveContour
public import OAI.DifferentialTopology.Handles.MarkedPoints

/-! Inessential neighborhoods of a surface from conditions at its boundary circles. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X Z Y : Type}
 [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
 {f : X → Y} {K : Set X}

lemma continuousOn_image_of_comp [T2Space Y] (k : IsCompact K)
    (c : ContinuousOn f K) {h : Y → Z} (d : ContinuousOn (h ∘ f) K) :
 ContinuousOn h (f '' K) := by
 rw [continuousOn_iff_isClosed] at *
 intro t b
 obtain ⟨u, w, g⟩ := d t b
 rw [←continuousOn_iff_isClosed] at c
 refine ⟨_, ((k.inter_left w).image_of_continuousOn (c.mono inter_subset_right)).isClosed,?_⟩
 rw[←g, preimage_comp, image_preimage_inter]
 simp [inter_assoc]

lemma invFunOn_spec [Nonempty X][T2Space Y] (k : IsCompact K) (c : ContinuousOn f K)
   (i : InjOn f K) :
   ContinuousOn (invFunOn f K) (f '' K) ∧
   MapsTo (invFunOn f K) (f '' K) K ∧
   EqOn id (f ∘ invFunOn f K) (f '' K) :=
 ⟨continuousOn_image_of_comp k c (continuousOn_id.congr (fun _ a => i.leftInvOn_invFunOn a)),
   by rintro _ ⟨x, a, rfl⟩; rwa [i.leftInvOn_invFunOn a],
   by rintro _ ⟨x, a, rfl⟩; rw[comp_apply, i.leftInvOn_invFunOn a]; rfl⟩

variable [SmoothRetract Y] {V : Set Y} {s : X → Y}

lemma HasInessentialNeighborhood.of_homotopic_image [Nonempty X]
    (k : IsCompact K) (o : IsOpen V) (i : InjOn f K)
    (q : HomotopicOn f s K V) (w : HasInessentialNeighborhood V (s '' K)) :
    HasInessentialNeighborhood V (f '' K) := by
 have l := k.image_of_continuousOn q.cont
 obtain ⟨A, a, r, u⟩ := exists_compact_between l o (image_subset_iff.mpr q.maps)
 have ⟨g, m, e⟩ := invFunOn_spec k q.cont i
 obtain ⟨p, d, j⟩ := HomotopicOn.extend a l continuousOn_id o (f := id) u
       (e.mono inter_subset_left) (q.front g m)
 obtain ⟨B, b, t, _, z⟩ := w
 refine ⟨_, (d.swap.cont.mono interior_subset).isOpen_inter_preimage isOpen_interior b,
    subset_inter r (fun x n =>?_), inter_subset_left.trans (interior_subset.trans u),
    fun H h y v r => h.homotopicOn (p := y) (f := id) d
       (v.mono (inter_subset_left.trans interior_subset)) r
       (z _ h (v.comp (d.swap.cont.mono (inter_subset_left.trans interior_subset))
                inter_subset_right) (congr_arg p r))⟩
 rw[mem_preimage, j n]; exact t (mem_image_of_mem _ (m n))

omit [SmoothRetract Y] in
lemma HasInessentialNeighborhood.mono {W K L : Set Y} (a : HasInessentialNeighborhood V L)
    (x : K ⊆ L) (v : V ⊆ W) : HasInessentialNeighborhood W K :=
 let ⟨P, p, h, r, m⟩ := a
 ⟨P, p, x.trans h, r.trans v, m.restrict v Subset.rfl⟩

lemma inessentialNeighborhood_singleton {y} (o : IsOpen V) (i : y ∈ V) :
    HasInessentialNeighborhood V {y} := by
 obtain ⟨W, w, m⟩ := inessentialIn_near (o.mem_nhds i)
 exact ⟨_, isOpen_interior.inter o, singleton_subset_iff.mpr ⟨mem_interior_iff_mem_nhds.mpr w, i⟩,
   inter_subset_right,
   m.restrict Subset.rfl (inter_subset_left.trans interior_subset)⟩

lemma Null.inessentialNeighborhood [Nonempty X]
    (j : NullhomotopicIn V f K) (k : IsCompact K) (o : IsOpen V) (i : InjOn f K) :
    HasInessentialNeighborhood V (f '' K) := by
 obtain ⟨u, h, w⟩ := j
 exact HasInessentialNeighborhood.of_homotopic_image k o i w ((inessentialNeighborhood_singleton o h).mono
   (image_subset_iff.mpr fun _ _ => rfl) .rfl)

lemma TrivialBoundaryTransport.inessentialNeighborhood {a : unitCircle → Y}
    (d : TrivialBoundaryTransport V a) (o : IsOpen V) (i : Injective a) :
    HasInessentialNeighborhood V (range a) := by
 obtain ⟨g, c⟩ := d.exists_spanningDisk
 have m : NullhomotopicIn V a univ := c.boundary_eq ▸
    NullhomotopicIn.to ((closedUnitDisk_homotopicOn.swap.join c.continuousOn c.mapsTo).front continuous_subtype_val.continuousOn
       (fun x _ => circle_mem_closedDisk x)) (c.mapsTo (by simp))
 rw [←image_univ]
 exact Null.inessentialNeighborhood m isCompact_univ o i.injOn

/-- An inessential neighborhood obtained by retraction. -/
lemma HasInessentialNeighborhood.of_retraction_and_trivial_holonomy
    {r : Y → X}
    (o : IsOpen V)
    (m : MapsTo f K V) (c : ContinuousOn f K)
    (a:∀y∈f '' K,f (r y)=y ∧ ∀ᶠz in 𝓝 y,ContinuousAt r z∧r z∈K)
    (q :∀ {G : Type}[Group G] (H : (timeParameter → Y) → G), IsPathTransport V H → TrivialHolonomyOn (fun l => H (f ∘ l)) K) :
    HasInessentialNeighborhood V (f '' K) := by
 let A := interior {y|ContinuousAt r y ∧ r y ∈ K}
 have d : ContinuousOn (f ∘ r) A := c.comp
     (fun _ i => (interior_subset i).1.continuousWithinAt)
     (fun _ i => (interior_subset i).2)
 let B := interior {y|∀ t ∈ timeInterval, SmoothAt interpolateTriple ((t, y), f (r y)) ∧ interpolateTriple ((t, y), f (r y)) ∈ V}
 let U := A ∩ B ∩ V
 have w : HomotopicOn id (f ∘ r) U V := HomotopicOn.intro (interpolateMaps id (f ∘ r))
    (by intro p i
        have j : ContinuousAt (f ∘ r) p.2 := d.continuousAt (isOpen_interior.mem_nhds i.2.1.1)
        exact ((interior_subset i.2.1.2 _ i.1).1.continuousAt.comp
          (f := fun p : ℝ×Y => (p, f (r p.2)))
          (continuousAt_id.prodMk (j.comp continuousAt_snd))).continuousWithinAt
       )
    (fun _ i => (interior_subset i.2.1.2 _ i.1).2)
    (fun _ _ => interpolatePoints_zero ..) (fun _ _ => interpolatePoints_one ..)

 refine ⟨U, (isOpen_interior.inter isOpen_interior).inter o,?_, inter_subset_right,?_⟩
 · intro y i
   have v : image _ _ ⊆ _ := image_subset_iff.mpr m
   obtain ⟨e, b⟩ := a y i
   have j : y ∈ A := mem_interior_iff_mem_nhds.mpr b
   refine ⟨⟨j, mem_interior_iff_mem_nhds.mpr (isCompact_Icc.eventually_uniform_on_compact ?_)⟩, v i⟩
   intro t _
   have l : ContinuousAt (fun p : Y×ℝ => (p.swap, f (r p.1))) (y, t) := continuousAt_snd.prodMk continuousAt_fst
     |>.prodMk ((d.continuousAt (isOpen_interior.mem_nhds j)).comp (g := f ∘ r) (f := Prod.fst) continuousAt_fst)
   refine l.eventually (p := fun b => SmoothAt interpolateTriple b ∧ interpolateTriple b ∈ V) ?_
   simp only [e, Prod.swap_prod_mk]
   exact (mix_smoothAt y t).eventually.and <| (mix_smoothAt y t).continuousAt.eventually (o.eventually_mem
      (show interpolateTriple ((t, y), y) ∈ V by change interpolatePoints t y y ∈ V; simp[v i]))

 intro G _ H h p i e
 refine h.homotopicOn (f := id) (p := p) w i e (q _ h (p := r ∘ p) ?_ (congr_arg r e))
 exact i.comp (fun _ j => (interior_subset j.1.1).1.continuousWithinAt)
     (fun _ j => (interior_subset j.1.1).2)

variable (C : HandleSites) {f : C.ambientSurface → Y}
lemma HandleSites.inessentialNeighborhood_baseImage
    (c : ContinuousOn f C.surface) (m : MapsTo f C.surface V) (o : IsOpen V) (i : InjOn f C.surface)
    (a :∀ p ∈ C.sites,∀ r, TrivialBoundaryTransport V (f ∘ C.generatingCircle p r)) :
    HasInessentialNeighborhood V (f '' (C.planeInclusion '' C.puncturedDisk)) := by
 rw[←image_comp]
 let g := f ∘ C.planeInclusion
 have v : MapsTo C.planeInclusion C.puncturedDisk C.surface := fun _ => C.plane_mem_surface
 have b : ContinuousOn g C.puncturedDisk := c.comp C.puncturedDisk_cont v
 have ⟨x, d, h⟩ := invFunOn_spec C.isCompact_puncturedDisk b (i.comp (C.diffeoOn_planeInclusion.injOn.mono C.puncturedDisk_subset_chart) v)
 obtain ⟨j, r, w⟩ := tietze_flat (C.isCompact_puncturedDisk.image_of_continuousOn b).isClosed x
 refine HasInessentialNeighborhood.of_retraction_and_trivial_holonomy (r := C.avoidSites ∘ j) o (m.comp v) b ?_ ?_
 · intro y u
   have n : j y ∈ C.puncturedDisk := by rw[w u]; exact d u
   refine ⟨?_,?_⟩
   · rw[comp_apply, comp_apply, C.avoidSites_puncturedDisk n, w u]; exact (h u).symm
   filter_upwards[r.continuousAt.eventually (C.finite_siteCenters.isClosed.isOpen_compl.eventually_mem
     (C.puncturedPlane_avoids_centers n.2 : j y ∉ C.siteCenters))] with z k
   exact ⟨(C.avoidSites_cont.continuousAt (C.finite_siteCenters.isClosed.isOpen_compl.mem_nhds k)).comp
      r.continuousAt, C.avoidSites_mem_puncturedDisk k⟩
 intro G _ H k
 apply C.cycle_trivialTransport (k.pullback c m)
 intro p z
 change Commute (H (circlePath (f ∘ C.generatingCircle p .first))) _
 rw[(a p z .first).trivialTransport _ k]
 exact Commute.one_left _

end DifferentialTopology.Handles

end

end

end OAI
