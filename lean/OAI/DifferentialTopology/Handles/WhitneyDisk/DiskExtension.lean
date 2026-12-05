module

public import OAI.DifferentialTopology.Handles.WhitneyDisk.RightEndpoint

namespace OAI

@[expose] public section

/-! Extension across the bigon. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles.WhitneyDisk

variable {M : Type}
 [TopologicalSpace M] [SmoothRetract M]

variable {N : Type}
 {A B D : Set M} {q : M → complexTwoSpace}
 {J : N → complexTwoSpace → M}
 {r : ℝ} {U : Set complexTwoSpace}

namespace FramedNeighborhood
variable (h : FramedNeighborhood A B D q J r U)
include h

lemma agrees_on_disk [Nonempty M]
    {i:N}{d:complexTwoSpace≃ₜcomplexTwoSpace}
    (c : SameBoundaryGerm d (h.boundaryCircle i).chart)
    (v : MapsTo (diskMap d) (ball 0 1) (exteriorImage A B q)) :
    ∃H:complexTwoSpace→M, H=ᶠ[𝓝ˢ (truncatedBigon r)] J i ∧ ∀z∈closedUnitDisk,
     LocalHomeoAt H (scaledDiskChart r (z, 0)) ∧ H (scaledDiskChart r (z, 0)) ∈ commonExterior A B ∧
      q (H (scaledDiskChart r (z, 0))) = diskMap d z := by
  obtain ⟨e, a, b, l⟩ := h.sheets.exists_exterior_chart
  let g : complexTwoSpace → M := e.symm ∘ d ∘ inverseDiskChart r
  have j:∀x∈truncatedBigon r∩scaledDiskChart r '' zeroSlice closedUnitDisk, g=ᶠ[𝓝 x] J i:=by
    rintro x ⟨u, y, ⟨n, w⟩, rfl⟩
    have f : y ∈ attachingCircle := attachingCircle_iff.mpr ⟨antisymm (mem_closedUnitDisk_iff.mp n)
          ((scaledDiskChart_truncatedBigon h.radius_pos).mp u).1, w⟩
    refine mem_of_superset ((inverseGerms_scaledDiskChart h.radius_pos y).localDiffeoAt.image_mem_nhds (inter_mem (c.compactOpenNhds f)
      <| ((inverseGerms_scaledDiskChart h.radius_pos y).smoothAt.continuousAt.eventually <|
          (isOpen_modelExterior h.openDomain).eventually_mem (h.collar_subset_modelExterior (h.mapsTo_collar f))))) ?_

    rintro _ ⟨z, ⟨u, t⟩, rfl⟩
    show e.symm (d (inverseDiskChart r _)) = _
    change d z = q (J i (scaledDiskChart r z)) at u
    rw [inverseDiskChart_scaledDiskChart h.radius_pos, u,←l, e.left_inv (a.symm ▸ h.mapsTo_commonExterior i t)]
  obtain ⟨H, L, R⟩ := glue_germs (isCompact_truncatedBigon r) ((isCompact_zeroSlice isCompact_closedUnitDisk).image_of_continuousOn
      (diffeoOn_scaledDiskChart h.radius_pos _).cont) (fun _ s => (j _ s).symm)
  refine ⟨_, L, fun z m =>?_⟩
  have u : d (z, 0) ∈ exteriorImage A B q := by
    rcases eq_or_lt_of_le (mem_closedUnitDisk_iff.mp m) with t | t
    · have w : (z, 0) ∈ attachingCircle := attachingCircle_iff.mpr ⟨t, rfl⟩
      rw [c.eqOn_attachingCircle w]; exact h.mapsTo_exteriorImage i (h.collar_subset_modelExterior (h.mapsTo_collar w))
    exact v (mem_ball_zero_iff.mpr t)
  have n := h.radius_pos
  have r' : H=ᶠ[𝓝 (scaledDiskChart r (z,0))] g:=
    R.filter_mono <| nhds_le_nhdsSet <| mem_image_of_mem _ ⟨m, rfl⟩

  have m : d (z, 0) ∈ e.target := b.symm ▸ u
  refine ⟨((inverseGerms_scaledDiskChart n (z, 0)).flip.localDiffeoAt.localHomeoAt.join
      (g := e.symm ∘ d) ?_).congrNear r',?_⟩
  · rw[inverseDiskChart_scaledDiskChart n]
    exact (localHomeoAt_home d _).join ⟨e.symm, m, EventuallyEq.rfl⟩
  rw [r'.eq_of_nhds]
  dsimp only [g, comp_apply]
  rw[inverseDiskChart_scaledDiskChart n,←l]
  exact ⟨a ▸ e.map_target m, e.right_inv m⟩

omit h in lemma mem_collar_or_inner_disk (p : 0<r) {x} (u : x ∈ inFirstPlane closedBigon) :
  x ∈ truncatedBigon r ∨ ∃ z ∈ ball 0 1, scaledDiskChart r (z, 0) = x := by
 rw[←scaledDiskChart_closedBigon p] at u
 rcases u with h|⟨⟨z, w⟩, ⟨i, m⟩, rfl⟩
 · exact .inl h
 obtain rfl : w = 0 := m
 rcases eq_or_lt_of_le (mem_closedUnitDisk_iff.mp i) with e|e
 · exact .inl (scaledDiskChart_side p (attachingCircle_iff.mpr ⟨e, rfl⟩))
 exact .inr ⟨z, mem_ball_zero_iff.mpr e, rfl⟩

variable [Finite N][Nonempty M]
lemma extend_sheetNeighborhood (b : TowerDiskFilling) : ∃ H :
    N → complexTwoSpace → M, SheetNeighborhood A B D H (inFirstPlane closedBigon) := by
 obtain ⟨d, a, L⟩ := h.ambientTowerDomain.exists_disk_fillings b
 choose H m w using fun i => h.agrees_on_disk (i := i) (a i).1 <|
   ((a i).2.mono_right (show exteriorImage A B q\_ ⊆ exteriorImage A B q from sdiff_subset))
 have M (i) {x} (s : x ∈ truncatedBigon r) : H i x = J i x := (m i).self_of_nhdsSet s
 have u (i) (x) (t : x ∈ inFirstPlane closedBigon) :
    LocalHomeoAt (H i) x ∧ ∀ᶠy in 𝓝 x,CompatibleCharts A B D (H i) y:= by
   rcases mem_collar_or_inner_disk h.radius_pos t with j|⟨z, b, rfl⟩

   · have v := (m i).filter_mono (nhds_le_nhdsSet j)
     refine ⟨((h.compatible.homeoOn i).localHomeoAt x (h.containsCollar j)).congrNear v,?_⟩
     filter_upwards[v, h.openDomain.eventually_mem (h.containsCollar j)] with y b u
     unfold CompatibleCharts; rw[b]; exact h.compatibleCharts i u
   obtain ⟨d, y,-⟩ := w i z (ball_subset_closedBall b)
   refine ⟨d,?_⟩
   filter_upwards[d.cont.eventually (h.sheets.isOpen_commonExterior.eventually_mem y),
       continuousAt_fst.eventually (isOpen_openBigon.eventually_mem <| scaledDiskChart_fst_mem (r := r) (z, 0))]
      with x u t
   exact ⟨iff_of_false u.1 (openBigon_avoids_sheets t).1, iff_of_false u.2 (openBigon_avoids_sheets t).2,
      fun c => u.1 (h.sheets.subset c)⟩
 have k (i j : N) {x} (t : x ∈ truncatedBigon r) {z} (v : z ∈ ball 0 1) : H i x ≠ H j (scaledDiskChart r (z, 0)) := by
    rw[M i t]
    obtain ⟨e, l⟩ := (w j z (ball_subset_closedBall v)).2
    intro r'
    exact ((a j).2 v).2 <| mem_iUnion.mpr ⟨i, x, (h.mem_collar_iff i t).mpr (r'.symm ▸ e),
        (congr_arg q r').trans l⟩

 have unique (i j : N) {x y} (s : x ∈ inFirstPlane closedBigon) (t : y ∈ inFirstPlane closedBigon) (e : H i x = H j y) :
      i = j ∧ x = y := by
    rcases mem_collar_or_inner_disk h.radius_pos s with l|⟨v, v1, rfl⟩ <;>
      rcases mem_collar_or_inner_disk h.radius_pos t with g|⟨z, b, rfl⟩
    · rw[M i l, M j g] at e
      obtain rfl : i = j := by_contra fun n => disjoint_left.mp (h.compatible.disjoint n)
         ⟨_, h.containsCollar l, e⟩ ⟨_, h.containsCollar g, rfl⟩
      exact ⟨rfl, (h.compatible.homeoOn i).injOn (h.containsCollar l) (h.containsCollar g) e⟩

    · exact (k i j l b e).elim
    · exact (k j i g v1 e.symm).elim
    have q := congr_arg q e
    rw [(w _ _ (ball_subset_closedBall v1)).2.2, (w _ _ (ball_subset_closedBall b)).2.2] at q
    obtain rfl : i = j := by_contra fun n => disjoint_left.mp (L n) ⟨_, v1, q⟩ ⟨_, b, rfl⟩
    exact ⟨rfl, congr_arg (scaledDiskChart r) ((d i).injective q)⟩
 refine ⟨H,
    fun i => ⟨fun x e => (u i x e).1, fun _ a _ b w => (unique i i a b w).2⟩,
    fun i => eventually_nhdsSet_iff_forall.mpr fun x s => (u i x s).2,
    ?_, h.compatible.coversIntersections.trans ?_⟩
 · refine fun _ _ n => disjoint_left.mpr ?_

   rintro _ ⟨x, u, rfl⟩ ⟨y, v, e⟩
   exact n (unique _ _ u v e.symm).1
 exact union_subset_union_right _ (iUnion_mono fun i => range_subset_iff.mpr fun x =>
     ⟨x, M i <| bigonBoundary_truncatedBigon (corner_mem_both_sheets x).1⟩)

lemma separatesSheets_of_filling [CompactSpace M]
    (b : TowerDiskFilling) :∃ k, SeparatesSheets A B D k :=
 let ⟨_, e⟩ := h.extend_sheetNeighborhood b; e.exists_separation

end FramedNeighborhood

end DifferentialTopology.Handles.WhitneyDisk

end

end

end OAI
