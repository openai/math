module

public import OAI.DifferentialTopology.Handles.RegularEndpoints

/-! The punctured torus retracts onto the union of its two coordinate circles. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

/-- Radial deformation toward the edges of the square. -/
def retractRadially (t : ℝ) (z : coordinatePlane) : coordinatePlane := ((1-t)+t*(1/2/‖z‖)) • z

def retractSquare (t : ℝ) (x : ℂ) : ℂ :=
    retractToPuncturedSquare (retractRadially t (centeredCoords x))
variable {x y : ℂ} {w : twoTorus} {s : coordinatePlane} {t : ℝ}

lemma retractRadially_ne_zero (h : s ≠ 0) (j : t ∈ timeInterval) : retractRadially t s ≠ 0 := by
 rw[retractRadially, ne_eq, smul_eq_zero, not_or]; refine ⟨?_, h⟩
 have := norm_pos_iff.mpr h
 rcases j.1.eq_or_lt with g|g
 · simp [←g]
 exact ne_of_gt <| add_pos_of_nonneg_of_pos (sub_nonneg.mpr j.2) (by positivity)

lemma norm_retractRadially_one (h : s ≠ 0) :‖retractRadially 1 s‖= 1/2 := by
 rw[retractRadially, sub_self, zero_add, one_mul, norm_smul, Real.norm_of_nonneg (by positivity),
   div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h)]
lemma retractRadially_on_boundary (h :‖s‖= 1/2) (t : ℝ) :
    retractRadially t s = s := by simp [retractRadially, h]
lemma retractSquare_mem_puncturedSquare (h : x ∈ puncturedSquare) (j : t ∈ timeInterval) :
    retractSquare t x ∈ puncturedSquare :=
 retractToPuncturedSquare_mem (retractRadially_ne_zero (mt centeredCoords_zero.mp (puncturedSquare_center h)) j)

lemma retractSquare_criticalPoint (h : x ∈ puncturedSquare) (j : x ∉ openUnitSquare) (t : ℝ) :
    retractSquare t x = x := by

 unfold retractSquare
 rw [←fromCenteredCoords_centeredCoords x, centeredCoords_fromCenteredCoords, retractRadially_on_boundary ((mem_square_iff_norm_le.mp ((fromCenteredCoords_centeredCoords x).symm ▸ h.1)).antisymm
     (not_lt.mp (mt mem_openSquare_iff_norm_lt.mpr ((fromCenteredCoords_centeredCoords x).symm ▸ j)))), retractToPuncturedSquare_eq_of_mem ((fromCenteredCoords_centeredCoords x).symm ▸ h)]

lemma retractSquare_one_not_mem_interior (h : x ∈ puncturedSquare) :
    retractSquare 1 x ∉ openUnitSquare := by
 have n := norm_retractRadially_one (mt centeredCoords_zero.mp (puncturedSquare_center h))
 rw [retractSquare, retractToPuncturedSquare_eq_of_mem (boundary_mem_puncturedSquare (mem_square_iff_norm_le.mpr n.le)
      (mt mem_openSquare_iff_norm_lt.mp (not_lt.mpr n.ge)))]
 exact mt mem_openSquare_iff_norm_lt.mp (not_lt.mpr n.ge)
lemma continuousOn_punctured_retraction : ContinuousOn
    (fun p => retractRadially p.1 (centeredCoords p.2)) (timeInterval ×ˢ puncturedSquare) := by
  intro p i
  have a :‖centeredCoords p.2‖ ≠ 0 := norm_ne_zero_iff.mpr (mt centeredCoords_zero.mp (puncturedSquare_center i.2))
  unfold retractRadially
  exact ((continuousAt_const.sub continuousAt_fst).add
      (continuousAt_fst.mul (continuousAt_const.div
         ((continuous_centeredCoords.comp continuous_snd).norm.continuousAt) a))
         |>.smul ((continuous_centeredCoords.comp continuous_snd).continuousAt)).continuousWithinAt

lemma retractSquare_cont : ContinuousOn (uncurry retractSquare)
    (timeInterval ×ˢ puncturedSquare) := by
 have w := ContinuousOn.comp retractToPuncturedSquare_cont
    (s := timeInterval ×ˢ puncturedSquare) (f := fun p : ℝ× ℂ => retractRadially p.1 (centeredCoords p.2))
    continuousOn_punctured_retraction
    (fun _ i => ⟨trivial, retractRadially_ne_zero (mt centeredCoords_zero.mp (puncturedSquare_center i.2)) i.1⟩)
 exact w

def retractTorus (t : ℝ) (u : twoTorus) : twoTorus :=
    torusParam (retractSquare t (invFunOn torusParam puncturedSquare u))
lemma retractTorus_eq (h : x ∈ puncturedSquare) (t) : retractTorus t (torusParam x) = torusParam
    (retractSquare t x) := by
 unfold retractTorus
 let y := invFunOn torusParam puncturedSquare (torusParam x)
 have e : torusParam y = torusParam x := (show SurjOn torusParam puncturedSquare (torusParam '' puncturedSquare) from .rfl).rightInvOn_invFunOn
   (mem_image_of_mem _ h)
 have r : y ∈ puncturedSquare := invFunOn_mem ⟨x, h, rfl⟩
 change torusParam (retractSquare t y) = _
 by_cases q : y = x
 · rw[q]
 rw [retractSquare_criticalPoint h (fun j => q (torusParam_eq_of_interior r.1 j e)), retractSquare_criticalPoint r
     (fun j => q (torusParam_eq_of_interior h.1 j e.symm).symm), e]

lemma retractTorus_pack :
  HomotopicOn id (retractTorus 1) puncturedTorus puncturedTorus ∧ MapsTo (retractTorus 1) puncturedTorus axes := by
 have e : puncturedTorus = torusParam '' puncturedSquare := puncturedTorus_square.symm
 rw[e]
 refine ⟨HomotopicOn.intro (uncurry retractTorus) ?_ ?_ ?_ (fun _ _ => rfl),?_⟩
 · let m := fun z : ℝ× ℂ => (z.1, torusParam z.2)
   have w : timeInterval ×ˢ (torusParam '' puncturedSquare) = m '' (timeInterval ×ˢ puncturedSquare) := by
    ext p; cases p
    constructor
    · rintro ⟨t, x, a, rfl⟩; exact ⟨(_, x), ⟨t, a⟩, rfl⟩
    rintro ⟨⟨t, x⟩, h, b⟩
    injection b with p q
    exact ⟨p ▸ h.1, _, h.2, q⟩
   rw[w]
   exact continuousOn_image_of_comp (isCompact_Icc.prod (isCompact_square.diff punctureDisk.openDisk_open)) (by unfold m; fun_prop)
     ((continuous_torusParam.comp_continuousOn retractSquare_cont).congr (fun _ h => retractTorus_eq h.2 _))

 · rintro ⟨_, _⟩ ⟨t, x, h, rfl⟩
   rw [uncurry_apply_pair, retractTorus_eq h]
   exact mem_image_of_mem _ (retractSquare_mem_puncturedSquare h t)
 · rintro _ ⟨_, h, rfl⟩
   dsimp only
   rw [uncurry_apply_pair, retractTorus_eq h, retractSquare, retractRadially]
   simp only [zero_mul, add_zero, sub_zero, one_smul, retractToPuncturedSquare_eq h, id_eq]

 rintro _ ⟨x, h, rfl⟩
 rw[retractTorus_eq h]
 by_contra a
 obtain ⟨z, _, w, r⟩ := exists_square_coordinates (torusParam (retractSquare 1 x))
 have y := r a
 rw [←torusParam_eq_of_interior (retractSquare_mem_puncturedSquare h one_mem_timeInterval).1 y w.symm] at y
 exact retractSquare_one_not_mem_interior h y

variable {X : Type} [TopologicalSpace X][SmoothRetract X] {V : Set X}

lemma puncturedTorus_inessentialNeighborhood {f : twoTorus → X}
    (o : IsOpen V) (c : ContinuousOn f puncturedTorus) (m : MapsTo f puncturedTorus V)
    (i : InjOn f puncturedTorus)
    (t :∀ r : TorusFactor, TrivialBoundaryTransport V (f ∘ r.coordinateCircle)) : HasInessentialNeighborhood V (f '' puncturedTorus) := by
  refine HasInessentialNeighborhood.of_homotopic_image isCompact_puncturedTorus o i (retractTorus_pack.1.join c m)
     (HasInessentialNeighborhood.mono (L := f '' axes) ?_ (by rw[image_comp]; exact image_mono (image_subset_iff.mpr retractTorus_pack.2))
        Subset.rfl)
  rw [show axes = range TorusFactor.first.coordinateCircle ∪ range TorusFactor.second.coordinateCircle by
        ext; rw[mem_axes_iff, mem_union]; constructor
        · rintro ⟨_|_, k⟩; exact .inl k; exact .inr k
        rintro (k|k); exact ⟨.first, k⟩; exact ⟨.second, k⟩, image_union]
  rw [←range_comp,←range_comp]
  apply HasInessentialNeighborhood.union (isCompact_range (t _).continuous) (isCompact_range (t _).continuous)
  · have :
       range (f ∘ TorusFactor.first.coordinateCircle) ∩ range (f ∘ TorusFactor.second.coordinateCircle) ⊆ {f (1, 1)} := by
      rintro _ ⟨⟨x, rfl⟩, y, h⟩
      rw[comp_apply, (TorusFactor.coordinateCircle_intersection (by decide : TorusFactor.second ≠ TorusFactor.first)
        (i (axes_subset_puncturedTorus (coordinateCircle_axes ..)) (axes_subset_puncturedTorus (coordinateCircle_axes ..)) h)).2]
      rfl
    exact Set.Subsingleton.isPreconnected (fun _ u _ v => subsingleton_singleton (this u) (this v))
  all_goals exact (t _).inessentialNeighborhood o (fun _ _ d => TorusFactor.coordinateCircle_injective _
      (i (axes_subset_puncturedTorus (coordinateCircle_axes ..)) (axes_subset_puncturedTorus (coordinateCircle_axes ..)) d))

namespace HandleSites
variable (C : HandleSites) {f : C.ambientSurface → X}

/-- An inessential neighborhood criterion for a compact surface. -/
lemma inessentialNeighborhood
    (c : ContinuousOn f C.surface) (i : InjOn f C.surface)
    (m : MapsTo f C.surface V) (o : IsOpen V)
    (a :∀ p ∈ C.sites,∀ r, TrivialBoundaryTransport V (f ∘ C.generatingCircle p r)) : HasInessentialNeighborhood V (f '' C.surface) := by
 suffices ∀ S : Set ScaledDisk, S.Finite → S ⊆ C.sites →
    HasInessentialNeighborhood V (f '' (C.planeInclusion '' C.puncturedDisk ∪ ⋃p ∈ S, C.torusInclusion p '' puncturedTorus)) from this _ C.finite Subset.rfl
 intro S g
 induction S, g using Set.Finite.induction_on with
 | empty => simp; exact C.inessentialNeighborhood_baseImage c m o i a
 | @insert p S e g y =>
    intro h
    obtain ⟨j, k⟩ := insert_subset_iff.mp h
    rw [biUnion_insert, union_comm (C.torusInclusion p '' _),←union_assoc, image_union]
    let K := C.planeInclusion '' C.puncturedDisk ∪ ⋃p ∈ S, C.torusInclusion p '' puncturedTorus
    have v : K ⊆ C.surface := union_subset_union Subset.rfl
      (biUnion_mono k (fun _ _ => Subset.rfl))
    let h : MapsTo (C.torusInclusion p) puncturedTorus C.surface := C.torus_mem_surface j
    let w := (C.diffeoOn_torusInclusion j).cont.mono puncturedTorus_subset_chart

    have z : IsCompact K := (C.isCompact_puncturedDisk.image_of_continuousOn C.puncturedDisk_cont).union
      (g.isCompact_biUnion (fun q t => isCompact_puncturedTorus.image_of_continuousOn ((C.diffeoOn_torusInclusion (k t)).cont.mono puncturedTorus_subset_chart)))
    apply HasInessentialNeighborhood.union (z.image_of_continuousOn (c.mono v))
        ((isCompact_puncturedTorus.image_of_continuousOn w).image_of_continuousOn (c.mono (image_subset_iff.mpr h)))
       _ (y k)
    · rw [←image_comp]
      exact puncturedTorus_inessentialNeighborhood o (c.comp w h) (m.comp h) (i.comp ((C.diffeoOn_torusInclusion j).injOn.mono puncturedTorus_subset_chart) h) (a p j)
    rw [←i.image_inter v (image_subset_iff.mpr h)]
    apply IsPreconnected.image _ _ (c.mono (inter_subset_left.trans v))
    have r : K ∩ C.torusInclusion p '' puncturedTorus = C.torusInclusion p '' (diskInTorus '' unitCircleSet) := by
      ext x; constructor
      · rintro ⟨l, t, b, rfl⟩
        rcases l with ⟨x, r, d⟩|s
        · obtain ⟨_, u,-, rfl⟩ := C.exists_circle_coordinates j r.2 b d
          exact ⟨_, mem_image_of_mem _ u, rfl⟩
        obtain ⟨q, t', n, m, z⟩ := mem_iUnion₂.mp s
        exact (e ((C.torusInclusion_eq (k t') j (puncturedTorus_subset_chart m) (puncturedTorus_subset_chart b) z).1 ▸ t')).elim
      rintro ⟨_, ⟨x, u, rfl⟩, rfl⟩
      exact ⟨Or.inl ⟨_, C.circle_mem_puncturedDisk j u, C.circle_identification j u⟩, _, diskInTorus_mem_of_circle u, rfl⟩

    rw [r]
    exact (preconnected_unitCircle.image diskInTorus continuous_diskInTorus.continuousOn).image _ (w.mono <|
       image_subset_iff.mpr fun _ d => diskInTorus_mem_of_circle d)

end HandleSites

end DifferentialTopology.Handles

end

end

end OAI
