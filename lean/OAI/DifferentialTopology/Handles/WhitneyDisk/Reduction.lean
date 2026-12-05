module

public import OAI.DifferentialTopology.Handles.WhitneyDisk.Existence
public import OAI.DifferentialTopology.Handles.WhitneyDisk.DiskExtension
public import OAI.DifferentialTopology.Handles.WhitneyDisk.InteriorChart
public import OAI.DifferentialTopology.Handles.MiddleReduction
public import OAI.DifferentialTopology.Handles.DualSheets

/-! Use framed Whitney neighborhoods and tower disk fillings to cancel paired intersections. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles.WhitneyDisk

variable {M : Type}
 [TopologicalSpace M] [SmoothRetract M]

variable [CompactSpace M][Nonempty M]
variable {I N : Type} [Finite I] [DecidableEq I] [Finite N]
  {l p : FramedTwoSpheres I M}
  {D : I → M → twoSphere}
  {x y : intersectionIndex I N → twoSphere} {f g : N → I}

omit [CompactSpace M] [Finite N] in
lemma exists_sheetPair (a : AlgebraicallyDual l p D)
    (w :∃ f : M → euclidean 4, DiffeoOn f (openExterior l))
    (v : FillsExteriorLoops l p) :∃ q, SheetPair (coreImages l) (coreImages p) (distinguishedPoints l x) q := by

 obtain ⟨h, t⟩ := w
 let r: euclidean 4≃L[ℝ] complexTwoSpace:=(LinearEquiv.ofFinrankEq _ _
      (by simp[complexTwoSpace, finrank_prod, Complex.finrank_real_complex])).toContinuousLinearEquiv
 let q := r ∘ h
 have d : DiffeoOn q (openExterior l) :=
     t.join
       (⟨fun z _ => LocalDiffeoAt.of_iso (by fun_prop) (by rw[differential_iso]; exact iso_iso _), r.injective.injOn⟩ :
        DiffeoOn ⇑r univ) (mapsTo_univ ..)
 refine ⟨_, a.leftAdmissible.isCompact_coreImages.isClosed, a.rightAdmissible.isCompact_coreImages.isClosed, distinguishedIntersections_subset, d, inessential_iff_fill.mpr ?_⟩
 obtain ⟨e, l', m⟩ := (d.mono (show CommonExterior l p ⊆ _ from inter_subset_left)).homeoOn.exists_partialHomeomorph
    (a.leftAdmissible.isOpen_openExterior.inter a.rightAdmissible.isOpen_openExterior)
 have n : e.target = exteriorImage (coreImages l) (coreImages p) q := by rw [←e.image_source_eq_target, l', m]; rfl
 exact SphereExtensionProperty.of_homeomorph v (((Homeomorph.setCongr l'.symm).trans e.toHomeomorphSourceTarget).trans
     (Homeomorph.setCongr n))

omit [Nonempty M] [Finite N] [CompactSpace M] [Finite I] in
lemma cancelingPair (a : AlgebraicallyDual l p D) (k : IntersectionPairing l p D f g x y)
   {e:M≃ₜM}(c:SeparatesSheets (coreImages l) (coreImages p) (distinguishedPoints l x) e):
    GeometricCancellation (p := 2) (q := 2) l p e (x ∘ Sum.inl) (y ∘ Sum.inl) := by

 have j (i : I) : coreSphere l i (x (.inl i)) = coreSphere p i (y (.inl i)) := k.intersection_eq (.inl i)
 have h(i:I) : ⇑e=ᶠ[𝓝 (coreSphere l i (x (.inl i)))] id:= c.1.filter_mono (nhds_le_nhdsSet ⟨i,rfl⟩)
 refine ⟨fun i => a.transverse _ _ _ _ (j _), h,?_⟩
 intro i r u v m
 obtain ⟨n, q⟩ := c.2 (show coreSphere l i u ∈ _ from ⟨mem_coreImages .., ⟨_, mem_coreImages p r v, m.symm⟩⟩)
 change coreSphere l n (x (.inl n)) = _ at q
 obtain rfl := a.leftAdmissible.coreIndex_eq q
 have d : coreSphere p r v = coreSphere p n (y (.inl n)) := by
     apply e.injective
     rw [←m,←j,←q]
     exact (h n).eq_of_nhds.symm

 obtain rfl : r = n := a.rightAdmissible.coreIndex_eq d
 exact ⟨rfl, (a.leftAdmissible.core_embeddingOn r).injOn trivial trivial q.symm,
            (a.rightAdmissible.core_embeddingOn r).injOn trivial trivial d⟩

omit [CompactSpace M] in
theorem exists_whitney_neighborhoods (a : AlgebraicallyDual l p D)
    (w :∃ f : M → euclidean 4, DiffeoOn f (openExterior l))
    (v : FillsExteriorLoops l p) (b : Orientation M planePair) :
    ∃ (N : Type) (_ : Finite N) (f g : N → I) (x y : intersectionIndex I N → twoSphere),
      IntersectionPairing l p D f g x y ∧
      ∃ (q : M → complexTwoSpace) (H : N → complexTwoSpace → M) (r : ℝ) (U : Set complexTwoSpace)
       (h : FramedNeighborhood (coreImages l) (coreImages p) (distinguishedPoints l x) q H r U), AmbientTowerDomain h.boundaryCollar := by
 obtain ⟨N, _, f, g, x, y, k⟩ := a.exists_intersectionPairing
 obtain ⟨_, j⟩ := exists_whitneyNeighborhood a k b
 obtain ⟨_, t⟩ := exists_sheetPair (x := x) a w v
 obtain ⟨_, _, _, d⟩ := j.exists_framed_neighborhood t
 exact ⟨N, inferInstance, _, _, _, _, k, _, _, _, _, d, d.ambientTowerDomain⟩

theorem whitney_move_of_tower_filling (p : TowerDiskFilling) : WhitneyMovePrinciple := by
 rintro _ _ _ _ _ _ _ _ _ _ _ _ a _ v ⟨b⟩ w
 obtain ⟨_, _, _, _, _, _, k, _, _, _, _, h, _⟩ := exists_whitney_neighborhoods a w v b
 obtain ⟨_, m⟩ := h.separatesSheets_of_filling p
 exact ⟨_, _, _, cancelingPair a k m⟩

end DifferentialTopology.Handles.WhitneyDisk

end

end

end OAI
