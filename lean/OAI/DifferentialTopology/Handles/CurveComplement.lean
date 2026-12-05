module

public import OAI.DifferentialTopology.Handles.TorusCircles

namespace OAI

@[expose] public section

/-! Connectedness after deleting symplectic curves. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

lemma preconnected_inter_of_union {X : Type*} [TopologicalSpace X] {K A B : Set X}
   (k : IsPreconnected K) (a : IsClosed A) (b : IsClosed B)
   (w : K ⊆ A ∪ B) (l : IsPreconnected (K ∩ A ∩ B)) :
   IsPreconnected (K ∩ A) := by
 rw [isPreconnected_closed_iff] at *
 have claim {u v} (x : IsClosed u) (y : IsClosed v)
    (c : K ∩ A ⊆ u ∪ v) (e : (K ∩ A ∩ u).Nonempty) (d : (K ∩ A ∩ v).Nonempty) (n : ¬(K ∩ A ∩ B ∩ v).Nonempty) :
    (K ∩ A ∩ (u ∩ v)).Nonempty := by
   obtain ⟨z, g, h, v, a⟩ := k _ _ (x.union b) (y.inter a)
     (fun z i => (w i).elim (fun j => (c ⟨i, j⟩).elim
         (fun h => Or.inl (Or.inl h)) (fun h => Or.inr ⟨h, j⟩)) fun j => Or.inl (Or.inr j))
     (let ⟨z, ⟨g, _⟩, h⟩ := e; ⟨z, g, Or.inl h⟩)
     (let ⟨z, ⟨g, h⟩, f⟩ := d; ⟨z, g, f, h⟩)
   exact ⟨z, ⟨g, a⟩, h.resolve_right (fun r => n ⟨z, ⟨⟨g, a⟩, r⟩, v⟩), v⟩

 intro u v x y c e d
 by_cases h : (K ∩ A ∩ B ∩ v).Nonempty
 · by_cases i : (K ∩ A ∩ B ∩ u).Nonempty
   · obtain ⟨z, ⟨t, _⟩, r⟩ := l _ _ x y (inter_subset_left.trans c) i h
     exact ⟨z, t, r⟩
   rw[inter_comm u]
   exact claim y x (union_comm .. ▸ c) d e i
 exact claim x y c e d h

lemma preconnected_unitCircle : IsPreconnected unitCircleSet := by
 change IsPreconnected (sphere (0 : ℂ) 1)
 rw [isPreconnected_iff_preconnectedSpace]
 exact inferInstanceAs (PreconnectedSpace unitCircle)

lemma ScaledDisk.preconnected_remove_disk {A : Set ℂ} (p : ScaledDisk)
    (m : IsPreconnected A) (u : p.parametrize '' unitCircleSet ⊆ A) :
    IsPreconnected (A \ p.openDisk) := by
 have o : IsOpen p.openDisk := (p.diffeoOn _).image isOpen_ball
 refine preconnected_inter_of_union (A := p.openDiskᶜ) m o.isClosed_compl (isCompact_closedUnitDisk.image p.continuous_parametrize).isClosed
    (fun x _ => Classical.byCases (p := x ∈ p.openDisk)
       (fun h =>.inr (p.openDisk_subset_closedDisk h)) Or.inl) ?_
 change IsPreconnected (_ ∩ p.closedDisk)
 rw [p.closedDisk_shell]
 suffices h : p.openDiskᶜ ∩ (p.openDisk ∪ p.parametrize '' unitCircleSet) = p.parametrize '' unitCircleSet by
   rw [inter_assoc, h, inter_eq_self_of_subset_right u]
   exact preconnected_unitCircle.image p.parametrize p.continuous_parametrize.continuousOn
 ext x
 exact ⟨fun j => j.2.resolve_left j.1, fun r => ⟨by
   rintro ⟨y, k, rfl⟩
   rw[mem_ball_zero_iff, mem_unitCircleSet.mp (p.injective_parametrize.mem_set_image.mp r)] at k
   linarith, Or.inr r⟩⟩

lemma HandleSites.preconnected_inter_puncturedPlane (C : HandleSites) {A : Set ℂ}
     (m : IsPreconnected A)
     (w :∀ p ∈ C.sites, p.parametrize '' unitCircleSet ⊆ A) : IsPreconnected (A ∩ C.puncturedPlane) := by
 let E (p : ScaledDisk) : Set ℂ := p.openDisk
 have r :∀ p ∈ C.sites, p.parametrize '' unitCircleSet ⊆ C.puncturedPlane := fun _ j =>
     image_subset_iff.mpr fun _ i => (C.circle_mem_puncturedDisk j i).2
 suffices h :∀ F : Set ScaledDisk, F.Finite → F ⊆ C.sites →
           IsPreconnected (A \ (⋃p ∈ F, E p)) from h C.sites C.finite (Subset.refl _)
 intro F f
 induction F, f using Set.Finite.induction_on with
 | empty => intro; simp; exact m
 | @insert p F _ _ n =>
    intro k
    obtain ⟨i, j⟩ := insert_subset_iff.mp k
    rw[biUnion_insert, union_comm]
    have d : C.puncturedPlane ⊆ (⋃b ∈ F, E b)ᶜ := compl_subset_compl.mpr <|
      biUnion_mono j (fun _ _ => Subset.refl _)
    rw [←sdiff_sdiff]
    exact p.preconnected_remove_disk (n j) (subset_inter (w _ i) ((r _ i).trans d))

lemma convex_square : Convex ℝ square := by
   change Convex ℝ (Complex.equivRealProdCLM ⁻¹' (timeInterval ×ˢ timeInterval))
   exact Convex.linear_preimage ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)) Complex.equivRealProdCLM.toLinearEquiv.toLinearMap

lemma openUnitSquare_convex : Convex ℝ openUnitSquare := by
   change Convex ℝ (Complex.equivRealProdCLM ⁻¹' (Ioo 0 1 ×ˢ Ioo 0 1))
   exact Convex.linear_preimage ((convex_Ioo (0 : ℝ) 1).prod (convex_Ioo (0 : ℝ) 1))
      Complex.equivRealProdCLM.toLinearEquiv.toLinearMap
lemma isCompact_square : IsCompact square := by
  change IsCompact (Complex.equivRealProdCLM ⁻¹' (timeInterval ×ˢ timeInterval))
  exact Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr
    (isCompact_Icc.prod isCompact_Icc)

lemma exists_square_coordinates (t : twoTorus) :∃ x ∈ square, torusParam x = t ∧
    (t ∉ axes → x ∈ openUnitSquare) := by
 let z := Complex.equivRealProd.symm (argumentLift 0 t.1, argumentLift 0 t.2)
 have a := argumentLift_mem 0 t.1; have b := argumentLift_mem 0 t.2
 rw [zero_add] at a b
 refine ⟨z, ⟨⟨a.1, a.2.le⟩, ⟨b.1, b.2.le⟩⟩, Prod.ext (circleParam_argumentLift ..) (circleParam_argumentLift ..), fun h =>?_⟩
 have m := argumentLift_gt (show t.1 ≠ circleParam 0 by rw [circleParam_zero]; exact fun e => h (.inl e))
 have n := argumentLift_gt (show t.2 ≠ circleParam 0 by rw [circleParam_zero]; exact fun e => h (.inr e))
 rw [zero_add] at m n
 exact ⟨m, n⟩

lemma puncturedTorus_torusParam {x} (m : x ∈ square) :
    torusParam x ∈ puncturedTorus ↔ x ∉ punctureDisk.openDisk := by
 refine not_congr ⟨?_,?_⟩
 · rintro ⟨z, n, e⟩
   exact ⟨_, n, torusParam_eq_of_interior m (punctureDisk_mem_openUnitSquare ((mem_ball_zero_iff.mp n).le.trans one_le_two))
       e.symm |>.symm⟩
 rintro ⟨z, n, rfl⟩
 exact ⟨_, n, rfl⟩

lemma puncturedTorus_square : torusParam '' (square \ punctureDisk.openDisk) = puncturedTorus := by
 ext t
 refine ⟨by rintro ⟨z, w, rfl⟩; exact (puncturedTorus_torusParam w.1).mpr w.2,
    fun n =>?_⟩
 obtain ⟨_, m, rfl, _⟩ := exists_square_coordinates t
 exact ⟨_, ⟨m, (puncturedTorus_torusParam m).mp n⟩, rfl⟩
lemma puncturedTorus_openUnitSquare : torusParam ''
    (openUnitSquare \ punctureDisk.openDisk) = puncturedTorus\axes := by
 ext t
 refine ⟨?_,?_⟩
 · rintro ⟨z, w, rfl⟩
   exact ⟨(puncturedTorus_torusParam (openUnitSquare_subset w.1)).mpr w.2, not_or.mpr (torusParam_avoids_axes w.1)⟩
 intro n
 obtain ⟨_, m, rfl, i⟩ := exists_square_coordinates t
 exact ⟨_, ⟨i n.2, (puncturedTorus_torusParam m).mp n.1⟩, rfl⟩

lemma seam_subset_openSquare : punctureDisk.parametrize '' unitCircleSet ⊆ openUnitSquare :=
    image_subset_iff.mpr
   fun _ i => punctureDisk_mem_openUnitSquare ((mem_unitCircleSet.mp i).le.trans one_le_two)

lemma preconnected_puncturedTorus : IsPreconnected puncturedTorus := by
 rw [←puncturedTorus_square]
 exact (punctureDisk.preconnected_remove_disk convex_square.isPreconnected (seam_subset_openSquare.trans openUnitSquare_subset)).image _
            continuous_torusParam.continuousOn
lemma preconnected_puncturedTorus_compl_axes : IsPreconnected (puncturedTorus\axes) := by
 rw [←puncturedTorus_openUnitSquare]
 exact (punctureDisk.preconnected_remove_disk openUnitSquare_convex.isPreconnected seam_subset_openSquare).image _
            continuous_torusParam.continuousOn

namespace HandleSites
variable (C : HandleSites)

lemma site_circle_subset_ball {p} (m : p ∈ C.sites) :
   p.parametrize '' unitCircleSet ⊆ ball 0 1 := image_subset_iff.mpr
    fun _ i => mem_ball_zero_iff.mpr (C.norm_lt_one_on_doubleDisk m (p.parametrize_mem_doubleDisk ((mem_unitCircleSet.mp i).le.trans one_le_two)))

lemma preconnected_puncturedDisk : IsPreconnected C.puncturedDisk :=
    C.preconnected_inter_puncturedPlane
    (convex_closedBall ..).isPreconnected
    (fun _ m => (C.site_circle_subset_ball m).trans ball_subset_closedBall)

lemma preconnected_glued_union {A : Set ℂ} {K : Set twoTorus}
    (r : IsPreconnected (A ∩ C.puncturedPlane)) (t : IsPreconnected K)
    (b : K ⊆ torusChartSource)
    (o :∀ p ∈ C.sites, p.parametrize 1 ∈ A)
    (n : diskInTorus 1 ∈ K) :
    IsPreconnected (C.planeInclusion '' (A ∩ C.puncturedPlane) ∪ ⋃p ∈ C.sites, C.torusInclusion p '' K) := by
 let J := C.planeInclusion '' (A ∩ C.puncturedPlane)
 have m : IsPreconnected J := r.image C.planeInclusion (C.diffeoOn_planeInclusion.cont.mono (fun _ h => C.puncturedPlane_subset_chart h.2))
 suffices h :∀ S : Set ScaledDisk, S.Finite → S ⊆ C.sites → IsPreconnected
       (J ∪ ⋃p ∈ S, C.torusInclusion p '' K) from h _ C.finite Subset.rfl
 intro S g
 induction S, g using Set.Finite.induction_on with
 | empty => intro; simpa using m
 | @insert p S _ _ f =>
    intro k; obtain ⟨i, j⟩ := insert_subset_iff.mp k

    rw [biUnion_insert, union_comm (C.torusInclusion p '' _),←union_assoc]
    exact (f j).union (C.torusInclusion p (diskInTorus 1)) (Or.inl <| ⟨_, ⟨o p i,
          (C.circle_mem_puncturedDisk i (by simp : 1 ∈ unitCircleSet)).2⟩, C.circle_identification i (by simp)⟩)
       (mem_image_of_mem _ n) (t.image _ ((C.diffeoOn_torusInclusion i).cont.mono b))

lemma isPreconnected_surface : IsPreconnected C.surface :=
    C.preconnected_glued_union C.preconnected_puncturedDisk preconnected_puncturedTorus puncturedTorus_subset_chart
    (fun _ i => (C.circle_mem_puncturedDisk i (by simp)).1) (diskInTorus_mem_of_circle (by simp))

lemma preconnected_regularInterior : IsPreconnected C.regularInterior := by
 convert C.preconnected_glued_union (C.preconnected_inter_puncturedPlane (convex_ball ..).isPreconnected (fun _ i => C.site_circle_subset_ball i))
   preconnected_puncturedTorus_compl_axes (sdiff_subset.trans puncturedTorus_subset_chart)
   (fun _ i => C.site_circle_subset_ball i ⟨_, by simp, rfl⟩)
   ⟨diskInTorus_mem_of_circle (by simp), diskInTorus_not_mem_axes (by rw[norm_one]; norm_num)⟩ using 1
 ext x; constructor
 · intro h
   rcases C.mem_surface_iff.mp h.1.1 with ⟨z, w, rfl⟩|⟨p, i, t, k, rfl⟩
   · exact Or.inl ⟨_, ⟨mem_ball_zero_iff.mpr ((C.planeInclusion_regularInterior (C.puncturedDisk_subset_chart w)).mp h), w.2⟩, rfl⟩
   exact Or.inr (mem_iUnion₂.mpr ⟨_, i, _, ⟨k, (C.torusInclusion_regularInterior i (puncturedTorus_subset_chart k)).mp h⟩, rfl⟩)

 rintro (⟨_, w, rfl⟩|m)
 · exact (C.planeInclusion_regularInterior (C.puncturedPlane_subset_chart w.2)).mpr (mem_ball_zero_iff.mp w.1)
 obtain ⟨p, i, t, k, rfl⟩ := mem_iUnion₂.mp m
 exact (C.torusInclusion_regularInterior i (puncturedTorus_subset_chart k.1)).mpr k.2

lemma regularInterior_ne : C.regularInterior.Nonempty := by
 have h : 1 ∈ unitCircleSet := by simp
 have w : (1 : ℂ) ∈ closure (ball 0 1) := by rw[closure_ball _ (by norm_num : (1 : ℝ) ≠ 0)]; simp
 have r : C.planeChartSource ∈ 𝓝 (1 : ℂ) := C.open_planeChartSource.mem_nhds (C.puncturedDisk_subset_chart (C.unitCircle_subset_puncturedDisk h))
 obtain ⟨x, i, j⟩ := mem_closure_iff_nhds.mp w _ r
 exact ⟨_, (C.planeInclusion_regularInterior i).mpr (mem_ball_zero_iff.mp j)⟩

lemma regularInterior_path : IsPathConnected C.regularInterior :=
    C.regularInterior_open.isConnected_iff_isPathConnected.mp ⟨C.regularInterior_ne, C.preconnected_regularInterior⟩

end HandleSites

end DifferentialTopology.Handles

end

end

end OAI
