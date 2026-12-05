module

public import OAI.DifferentialTopology.Handles.DiskMarks
public import OAI.DifferentialTopology.Handles.OrientSheets

/-! Marked points in the charts of a punctured surface. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

namespace HandleSites
variable (C : HandleSites) {p q : ScaledDisk} {x : ℂ}
open scoped Classical

def siteCenters := ScaledDisk.center '' C.sites
lemma finite_siteCenters : C.siteCenters.Finite := C.finite.image _
lemma puncturedPlane_avoids_centers (d : x ∈ C.puncturedPlane) : x ∉ C.siteCenters := by
 rintro ⟨p, i, rfl⟩
 exact (p.not_mem_openDisk_iff.mpr (C.mem_puncturedPlane_iff.mp d p i)) p.center_mem_openDisk

def avoidSites (x : ℂ) : ℂ :=
   if e :∃ p ∈ C.sites, x ∈ p.doubleDisk then e.choose.projectOut x
   else clampRadius 1 x

lemma avoidSites_eq_projectOut (i : p ∈ C.sites) (a : x ∈ p.doubleDisk) :
    C.avoidSites x = p.projectOut x := by
 let h : ∃ p ∈ C.sites, x ∈ p.doubleDisk := ⟨_, i, a⟩
 rw[avoidSites, dite_eq_left h, C.doubleDisk_eq h.choose_spec.1 i h.choose_spec.2 a]

lemma projectOut_eq (i : p ∈ C.sites) (a : x ∉ p.openDisk) (b : x ∈ p.doubleDisk) :
    p.projectOut x = clampRadius 1 x := by
 rw [p.projectOut_eq_self a, clampRadius_of_norm_le one_pos (C.norm_lt_one_on_doubleDisk i b).le]
lemma avoidSites_planeChartSource (x : ℂ) (i : x ∈ C.puncturedPlane) :
    C.avoidSites x = clampRadius 1 x := by
 dsimp[avoidSites]
 split
 next e => exact C.projectOut_eq e.choose_spec.1 (ScaledDisk.not_mem_openDisk_iff .. |>.mpr (C.mem_puncturedPlane_iff.mp i _ e.choose_spec.1))
              e.choose_spec.2
 rfl
lemma avoidSites_puncturedDisk {x} (i : x ∈ C.puncturedDisk) : C.avoidSites x = x :=
  (C.avoidSites_planeChartSource _ i.2).trans (clampRadius_of_norm_le one_pos (mem_closedUnitDisk_iff.mp i.1))

lemma avoidSites_mem_puncturedDisk (i : x ∉ C.siteCenters) : C.avoidSites x ∈ C.puncturedDisk := by
 by_cases a : x ∈ C.puncturedPlane
 · rcases le_total ‖x‖ 1 with k|k
   · have j : x ∈ C.puncturedDisk := ⟨mem_closedUnitDisk_iff.mpr k, a⟩
     exact (C.avoidSites_puncturedDisk j).symm ▸ j
   rw [C.avoidSites_planeChartSource _ a]
   exact C.unitCircle_subset_puncturedDisk (mem_unitCircleSet.mpr (norm_clampRadius_of_ge one_pos k))

 obtain ⟨p, w, g⟩ := mem_iUnion₂.mp (notMem_compl_iff.mp a)
 have b := p.openDisk_subset_closedDisk g
 rw [C.avoidSites_eq_projectOut w (p.closedDisk_doubleDisk b)]
 obtain ⟨_, m, f⟩ := p.projectOut_mem_attachingEdge b (fun r => i ⟨_, w, r.symm⟩)
 rw[←f]
 exact C.circle_mem_puncturedDisk w m

lemma avoidSites_cont : ContinuousOn C.avoidSites C.siteCentersᶜ := by
 intro x i
 by_cases a :∃ p ∈ C.sites, x ∈ p.closedDisk
 · obtain ⟨p, w, d⟩ := a
   let k := p.diffeoOn _ |>.image (@isOpen_ball ℂ _ (0 : ℂ) 2)
   have s : p.parametrize '' ball 0 2 ⊆ p.doubleDisk := image_mono ball_subset_closedBall
   obtain ⟨y, z, rfl⟩ := d
   let h := k.mem_nhds (mem_image_of_mem p.parametrize (mem_ball_zero_iff.mpr
       ((mem_closedUnitDisk_iff.mp z).trans_lt one_lt_two)))
   exact ((p.cont_projectOut (fun q => i ⟨_, w, q.symm⟩)).congr
      (mem_of_superset h (fun _ j => (C.avoidSites_eq_projectOut w (s j)).symm))).continuousWithinAt

 have h := (C.finite.isCompact_biUnion (fun p _ => show IsCompact p.closedDisk from
      isCompact_closedUnitDisk.image p.continuous_parametrize)).isClosed.isOpen_compl.mem_nhds (show x ∈ _ from fun g => a (by obtain ⟨p, i, f⟩ := mem_iUnion₂.mp g; exact ⟨p, i, f⟩))
 refine ((continuous_clampRadius one_pos).continuousAt.congr ?_).continuousWithinAt
 filter_upwards[h] with y i
 exact (C.avoidSites_planeChartSource _ (fun g => i ((iUnion₂_mono fun p _ => ScaledDisk.openDisk_subset_closedDisk p) g))).symm

end HandleSites

lemma thin_difference_compl_finite (A : Set ℂ) (F : A.Finite) : ThinDifference Aᶜ univ univ := by
 refine ⟨F.isClosed.isOpen_compl, isOpen_univ, subset_univ _, fun x e _ =>?_, 0, by simp [CountablyParametrized.empty], by simp⟩
 let L := Complex.equivRealProdCLM
 let a : ℂ → ℂ := fun y => y-x
 let b : LocalDiffeoAt a x := by
   have h : InverseGerms a (·+x) x :=
     ⟨⟨by unfold a; fun_prop, by fun_prop, Eventually.of_forall fun _ => sub_add_cancel ..⟩,
       Eventually.of_forall fun _ => add_sub_cancel_right ..⟩
   exact h.localDiffeoAt
 let t := b.join (LocalDiffeoAt.lin L _)
 refine ⟨_, t.smoothAt, t.surjectiveDifferential, by rw[comp_apply]; show L (x-x) = 0; rw[sub_self, map_zero], ?_⟩
 filter_upwards[(show (A \ {x}).Finite from F.sdiff).isClosed.isOpen_compl.mem_nhds (x := x) (by simp)] with y i
 rw[notMem_compl_iff, comp_apply, map_eq_zero_iff _ L.injective,
    show a y = y-x from rfl, sub_eq_zero]
 exact ⟨fun h => Classical.byContradiction fun n => i ⟨h, n⟩, by rintro rfl; exact notMem_compl_iff.mp e.2⟩

namespace HandleSites
variable (C : HandleSites) {G : Type} [Group G]

lemma puncturedDisk_trivialHolonomy {H : (timeParameter → ℂ) → G}
 (h : IsPathTransport C.puncturedDisk H)
 (s :∀ p ∈ C.sites, TrivialHolonomyOn H p.attachingEdge) :
 TrivialHolonomyOn H C.puncturedDisk := by
 have q := h.pullback C.avoidSites_cont (fun _ i => C.avoidSites_mem_puncturedDisk i)
 have w : TrivialHolonomyOn _ _ := trivialHolonomyOn_of_local_meridians q (thin_difference_compl_finite _ C.finite_siteCenters) (convex_inessentialIn convex_univ)
   (by intro x i _
       obtain ⟨p, a, rfl⟩ := notMem_compl_iff.mp i.2
       refine ⟨_, p.openDisk_open.mem_nhds p.center_mem_openDisk,?_⟩
       intro y u e
       refine s p a (u.comp (C.avoidSites_cont.mono inter_subset_left) ?_) (congr_arg C.avoidSites e)
       intro z j
       have b := p.openDisk_subset_closedDisk j.2
       rw [C.avoidSites_eq_projectOut a (p.closedDisk_doubleDisk b)]
       exact p.projectOut_mem_attachingEdge b (fun f => j.1 ⟨p, a, f.symm⟩))
 intro y u e
 have v := w (u.mono (fun _ i => C.puncturedPlane_avoids_centers i.2)) e
 simpa only [comp_def, C.avoidSites_puncturedDisk (u.mapsInto _)] using v

variable {H : (timeParameter → C.ambientSurface) → G}
def CommutingGenerators (H : (timeParameter → C.ambientSurface) → G) :=
 ∀ p ∈ C.sites, Commute (H (circlePath (C.generatingCircle p .first))) (H (circlePath (C.generatingCircle p .second)))

lemma puncturedDisk_cont : ContinuousOn C.planeInclusion C.puncturedDisk :=
    C.diffeoOn_planeInclusion.cont.mono C.puncturedDisk_subset_chart

lemma cycle_trivialTransport (h : IsPathTransport C.surface H) (a : C.CommutingGenerators H) :
 TrivialHolonomyOn (fun p => H (C.planeInclusion ∘ p)) C.puncturedDisk := by
 apply C.puncturedDisk_trivialHolonomy (h.pullback C.puncturedDisk_cont (fun _ => C.plane_mem_surface))
 intro p i l j d
 have m := h.pullback ((C.diffeoOn_torusInclusion i).cont.mono puncturedTorus_subset_chart) (fun _ => C.torus_mem_surface i _)
 let b := punctureDisk.parametrize ∘ p.inverse.parametrize
 have t := trivialHolonomy_puncturedSquare m (a p i)
      (j.comp ((punctureDisk.continuous_parametrize.comp p.inverse.continuous_parametrize).continuousOn) (fun {x} w => by
           have n := ScaledDisk.mem_image_iff.mp w
           have e := mem_image_of_mem punctureDisk.parametrize n
           exact ⟨openUnitSquare_subset (seam_subset_openSquare e), punctureDisk.attachingEdge_avoids_openDisk e⟩ :
          MapsTo b p.attachingEdge puncturedSquare))
      (congr_arg b d)
 have u : C.torusInclusion p ∘ torusParam ∘ (b ∘ l) = C.planeInclusion ∘ l := by
    funext z
    exact (C.circle_identification i (ScaledDisk.mem_image_iff.mp (j.mapsInto z))).symm.trans
       (congr_arg C.planeInclusion (p.parametrize_op ..))
 exact (congr_arg H u).symm.trans t

def boundaryCircle : unitCircle → C.ambientSurface := restrictedFamily C.planeInclusion

lemma boundaryCircle_mem_surface (u : unitCircle) : C.boundaryCircle u ∈ C.surface :=
    C.plane_mem_surface (C.unitCircle_subset_puncturedDisk u.prop)
lemma boundaryCircle_mem_boundary (u : unitCircle) : C.boundaryCircle u ∈ C.boundary :=
    mem_image_of_mem _ u.prop
@[fun_prop] lemma continuous_boundaryCircle : Continuous C.boundaryCircle := C.puncturedDisk_cont.comp_continuous continuous_subtype_val
    (fun u => C.unitCircle_subset_puncturedDisk u.prop)

lemma boundary_holonomy_eq_one (h : IsPathTransport C.surface H) (a : C.CommutingGenerators H) :
    H (circlePath C.boundaryCircle) = 1 :=
 C.cycle_trivialTransport h a (p := circlePath Subtype.val)
    (ContinuousInto.continuousInto_circlePath ⟨continuous_subtype_val, fun u => C.unitCircle_subset_puncturedDisk u.prop⟩)
    (by simp[circlePath])

variable {X : Type} [TopologicalSpace X] {f : C.ambientSurface → X} {U : Set X}
lemma continuousInto_comp_boundaryCircle (c : ContinuousOn f C.surface)
    (m : MapsTo f C.surface U) : ContinuousInto (f ∘ C.boundaryCircle) U :=
 ContinuousInto.comp ⟨C.continuous_boundaryCircle, C.boundaryCircle_mem_surface⟩ c m

lemma trivial_boundary_transport (c : ContinuousOn f C.surface) (m : MapsTo f C.surface U)
    (i :∀ p ∈ C.sites,∃ r, TrivialBoundaryTransport U (f ∘ C.generatingCircle p r)) : TrivialBoundaryTransport U (f ∘ C.boundaryCircle) := by
 refine ⟨C.continuousInto_comp_boundaryCircle c m, fun H h => C.boundary_holonomy_eq_one (h.pullback c m) ?_⟩
 intro p j
 obtain ⟨r, k⟩ := i p j
 unfold circlePath
 simp only [←comp_assoc]
 have x := k.trivialTransport _ h; unfold circlePath at x
 cases r <;> rw[x]
 · exact Commute.one_left _
 exact Commute.one_right _

end HandleSites

end DifferentialTopology.Handles

end

end

end OAI
