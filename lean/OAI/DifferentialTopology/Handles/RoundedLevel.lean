module

public import OAI.DifferentialTopology.Handles.AscendingHandles

/-! Rounding the lower level set in a Morse chart. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]

open scoped Levels

lemma immersionAt_edge {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
     [FiniteDimensional ℝ E] (x : unitSphere E) :
   ImmersionAt Subtype.val x := by
 let : Nonempty (unitSphere E) := ⟨x⟩
 apply LeftInverseGerm.immersionAt (g := radialDirection)
 exact ⟨SmoothAt.sphere_inclusion _, SmoothAt.radialDirection_smoothAt x.ne,.of_eq (funext fun y => Subtype.ext (by
   simp))⟩

lemma levelSet_diffeo {f : X → ℝ} {a : ℝ}
   [MorseData f] [RegularLevel f a] {g : euclidean 5 → X} (s : DiffeoOn g (sphere 0 1))
   (e : levelSet f a = g '' sphere 0 1) :
   ∃ k : unitEuclideanSphere 5 → levelSet f a, IsDiffeomorphism k := by
 let k (x : unitEuclideanSphere 5) : levelSet f a := ⟨_, e.symm ▸ mem_image_of_mem g x.prop⟩
 have B : Bijective k :=
    ⟨fun x y d => Subtype.ext (s.injOn x.prop y.prop (congr_arg Subtype.val d)),
     fun y => by obtain ⟨x, q, w⟩ := (Set.ext_iff.mp e y.val).mp y.prop; exact ⟨⟨x, q⟩, Subtype.ext w⟩⟩
 refine ⟨k, fun x => ?_, B⟩
 apply ImmersionAt.localDiffeoAt_of_dim_eq _ (by rw [levelSet_height _, height_euclideanSphere _ _])
 apply immersion_of_subtype_val (levelSet_immersionAt _)
 change ImmersionAt (g ∘ Subtype.val) x
 exact (immersionAt_edge x).join (s.localDiffeoAt x.val x.prop).toImmersionAt

structure SphericalLevel (f : X → ℝ) (a : ℝ) : Prop where
 existsSphereChart : ∃ g : euclidean 5 → X, DiffeoOn g (sphere 0 1) ∧ levelSet f a = g '' sphere 0 1

lemma PuncturedSublevel.exists_spherical_lower_level [CompactSpace X] {f : X → ℝ} {a b : ℝ} {c}
    (h : PuncturedSublevel f a b c) : ∃ a', PuncturedSublevel f a' b c ∧ SphericalLevel (quadraticLift f) a' := by
 have : Nonempty X := ⟨c 0⟩
 obtain ⟨y,-, m⟩ := isCompact_univ.exists_isMinOn univ_nonempty h.morsePresentation.cont.continuousOn
 have dv (x : X × ℝ) : quadraticLift f (y, 0) ≤ quadraticLift f x := by
    have i : f y ≤ f x.1 := m (mem_univ _)
    change f y + (0 : ℝ)^2 ≤ f _ + _
    linarith [sq_nonneg x.2]
 obtain ⟨x⟩ := h.levels_nonempty a ⟨le_rfl, h.lt.le⟩
 obtain ⟨s, l, p, o, g, r,-,-, u, d, e⟩ := extend_across_level (h.regular_lifted_levels.1.dimension _) h.morsePresentation.quadraticLift
    h.regular_lifted_levels.1.sublevelChart dv (lt_of_le_of_lt (dv x.val) (x.prop.symm ▸ h.lt)) univ_mem
 exact ⟨s, {h with lt := p, lowerRegular := o, lowerChart := ⟨g, r⟩}, ⟨u, d, r.levelImage.trans (EqOn.image_eq e.symm)⟩⟩

end DifferentialTopology.Handles

end

end

end OAI
