module

public import OAI.DifferentialTopology.Handles.Resizing

/-! Changing the attaching frames of a surgery. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {n m : ℕ}

variable [Nonempty (unitEuclideanSphere m)] {u : attachingChartDomain n m}

abbrev swapRadialCoordinates (u : attachingChartDomain n m) : attachingChartDomain m n :=
    radialCoordinates (radialDirection u.2) u.1 ‖u.2‖

lemma pivot_radialCoordinates (x : unitEuclideanSphere n) (y : unitEuclideanSphere m) {r}
    (p : 0 < r) :
    swapRadialCoordinates (radialCoordinates x y r) = radialCoordinates y x r :=
  Prod.ext (radialDirection_fromPolar (q := (y, r)) p) (by
    change ‖(radialCoordinates x y r).2‖ • _ = _
    rw [norm_snd_radialCoordinates x y p.le])

@[simp] lemma norm_swapRadialCoordinates (u : attachingChartDomain n m) : ‖(swapRadialCoordinates u).2‖ = ‖u.2‖ :=
  norm_snd_radialCoordinates _ _ (norm_nonneg _)

lemma swapRadialCoordinates_ne_zero (p : u.2 ≠ 0) : (swapRadialCoordinates u).2 ≠ 0 :=
  norm_pos_iff.mp ((norm_swapRadialCoordinates u).symm ▸ norm_pos_iff.mpr p)

@[fun_prop] lemma pivot_smoothAt (p : u.2 ≠ 0) : SmoothAt swapRadialCoordinates u :=
  ((SmoothAt.snd _).thenComp (SmoothAt.radialDirection_smoothAt p)).mk
    (((SmoothAt.snd _).thenComp (SmoothAt.norm' p)).smul ((SmoothAt.fst _).thenComp (SmoothAt.sphere_inclusion _)))

lemma swapRadialCoordinates_involutive [Nonempty (unitEuclideanSphere n)] (p : u.2 ≠ 0) :
    swapRadialCoordinates (swapRadialCoordinates u) = u := by
  obtain ⟨y, r⟩ := FramedSurgery.exists_radialCoordinates p
  have w := norm_pos_iff.mpr p
  rw [r, pivot_radialCoordinates _ _ w, pivot_radialCoordinates _ _ w]

lemma pivot_inverseGerms [Nonempty (unitEuclideanSphere n)] (p : u.2 ≠ 0) :
    InverseGerms swapRadialCoordinates swapRadialCoordinates u :=
  ⟨⟨pivot_smoothAt p, pivot_smoothAt (swapRadialCoordinates_ne_zero p), (ContinuousAt.eventually_ne
    continuousAt_snd p).mono fun _ h => swapRadialCoordinates_involutive h⟩, (ContinuousAt.eventually_ne
    continuousAt_snd (swapRadialCoordinates_ne_zero p)).mono fun _ h => swapRadialCoordinates_involutive h⟩

lemma pivot_localDiffeoAt (p : u.2 ≠ 0) : LocalDiffeoAt swapRadialCoordinates u := by
  have : Nonempty (unitEuclideanSphere n) := ⟨u.1⟩
  exact (pivot_inverseGerms p).localDiffeoAt

lemma turn_radialDirection {x : euclidean m} (p : x ≠ 0) :
    normalize p = radialDirection x := by simp [normalize, radialDirection, p]

omit [Nonempty (unitEuclideanSphere m)] in
lemma unitEuclideanSphere_ne (q : 0 < n) : Nonempty (unitEuclideanSphere n) := by
  have : Nontrivial (euclidean n) := finrank_pos_iff.mp (show 0 < finrank ℝ (euclidean n) by simpa using q)
  exact ⟨normalize (Classical.choose_spec (exists_ne (0 : euclidean n)))⟩

omit [Nonempty (unitEuclideanSphere m)] in
lemma size_attachingChartDomain (u : attachingChartDomain n m) : localDim u + 1 = n + m := by
  have w := size_unitSphere u.1
  simp [localDim_split, localDim_eq_finrank] at *
  omega

variable {I X : Type} [TopologicalSpace X] [SmoothRetract X] {k h : I → ℕ} {f : AttachingMaps k h X}

lemma AdmissibleAttachingMaps.inhabited [Nonempty X] (p : AdmissibleAttachingMaps f)
    (n : ∀ i, 0 < h i) : (openExterior f).Nonempty := by
  obtain ⟨x⟩ := ‹Nonempty X›
  by_cases d : x ∈ coreImages f
  · obtain ⟨i, y, rfl⟩ := mem_iUnion.mp d
    obtain ⟨u⟩ := unitEuclideanSphere_ne (n i)
    exact ⟨_, p.mem_openExterior_of_radius_pos i y u (right_mem_Ioc.mpr zero_lt_one)⟩
  exact ⟨x, d⟩

lemma ExtendedAttachingMaps.mem_openExterior {R : ℝ} (p : ExtendedAttachingMaps f R) (s : 0 ≤ R)
    (i : I) {w : attachingChartDomain (k i) (h i)} (r : ‖w.2‖ ≤ R) (d : w.2 ≠ 0) :
    f i w ∈ Handles.openExterior f := by
  intro h'
  obtain ⟨j, y, e⟩ := mem_iUnion.mp h'
  have n : ‖(y, (0 : euclidean (h j))).2‖ ≤ R := by simpa using s
  obtain rfl := p.disjointImages n r e
  exact d (congr_arg Prod.snd ((p.diffeoOn j).injOn n r e).symm)

end DifferentialTopology.Handles

end

end

end OAI
