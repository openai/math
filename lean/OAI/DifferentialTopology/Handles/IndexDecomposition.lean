module

public import OAI.DifferentialTopology.Handles.MiddleHandles
public import OAI.DifferentialTopology.Handles.RoundedLevel
public import OAI.DifferentialTopology.Handles.RegularSheets

/-! Lift a Morse function by adding the square of a real coordinate. The regular levels of the lift admit a decomposition by handle index. -/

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
variable [CompactSpace X] {a b : ℝ} {f : X → ℝ} {g : euclidean 4 → X}

section
variable [MorseData (quadraticLift f)] [RegularLevel (quadraticLift f) b]

lemma PuncturedSublevel.upperLevel_extends_disks (h : PuncturedSublevel f a b g)
    (d : SphereExtensionProperty X 2) : SphereExtensionProperty (levelSet (quadraticLift f) b) 2 := by
 let T := Handles.sublevelSet f b
 let Z := levelSet (quadraticLift f) b
 have v := level_is_double h.morsePresentation.cont b
 have : CompactSpace ↥T := isCompact_iff_compactSpace.mp (exists_sublevel_chart h.morsePresentation.cont b)
 let i (z : Z) : T := ⟨z.val.1, show f z.val.1 ≤ b from
    le_trans (le_add_of_nonneg_right (sq_nonneg z.val.2)) z.prop.le⟩
 have j : Continuous i := by unfold i; fun_prop

 have e : HasInessentialNeighborhood univ (range (upperGraph f b)) := HasInessentialNeighborhood.range_hasInessentialNeighborhood v.leftInjection.continuous j (fun _ => rfl)
    (h.extend_in_sublevel (by decide) d)
 have u := HasInessentialNeighborhood.range_hasInessentialNeighborhood v.rightInjection.continuous j (fun _ => rfl) (h.extend_in_sublevel (by decide) d)

 have w : range (upperGraph f b) ∩ range (Handles.lowerGraph f b) =
      range (upperGraph f b ∘ boundaryInclusion f b) := by
   ext z
   constructor
   · rintro ⟨⟨p, rfl⟩, ⟨q, t⟩⟩
     obtain ⟨_, rfl,-⟩ := (v.intersection _ _).mp t.symm
     exact mem_range_self (f := upperGraph f b ∘ boundaryInclusion f b) _
   rintro ⟨x, rfl⟩
   exact ⟨mem_range_self _, ⟨_, ((v.intersection _ (boundaryInclusion f b x)).mpr ⟨x, rfl, rfl⟩).symm⟩⟩

 obtain ⟨k⟩ := h.boundaryModel
 have : Nonempty (levelSet f b) := (unitEuclideanSphere_ne (by decide)).map k.symm
 have : PreconnectedSpace ↥(levelSet f b) := preconnectedSpace_iff_univ.mpr (((fill_euclideanSphere (by decide)).of_homeomorph k.symm).isPathConnected.isConnected.2)
 have p := e.union (isCompact_range v.leftInjection.continuous) (isCompact_range v.rightInjection.continuous)
    (by rw [w]; exact isPreconnected_range (v.leftInjection.continuous.comp v.leftInterface.continuous)) u
 have e' : range (upperGraph f b) ∪ range (Handles.lowerGraph f b) = univ := eq_univ_of_forall v.cover
 rw [e'] at p
 exact p.sphereExtensionProperty
end

structure SphereTrace {Y Z : Type} [TopologicalSpace Y] [SmoothRetract Y] [CompactSpace Y]
   [TopologicalSpace Z] [SmoothRetract Z] [CompactSpace Z] (p : Trace Y Z) : Prop where
 parametrizesSource : ∃ h : unitEuclideanSphere 5 → Y, IsDiffeomorphism h
 sourceDim : HasDimension Y 4
 targetDim : HasDimension Z 4
 targetPaths : SphereExtensionProperty Z 1
 targetDisks : SphereExtensionProperty Z 2
 traceExtendsSpheres : TraceExtensionProperty 3 p
 handlePresentation :
  ∃ (M : CompactLevel), HasDimension M 4 ∧ SphereExtensionProperty M 1 ∧ SphereExtensionProperty M 2 ∧
      ∃ (I J : Type) (_ : Finite I) (_ : Finite J)
      (l : UniformAttachingMaps I 3 2 M) (r : UniformAttachingMaps J 3 2 M),
      ∃ f g, ∃ t : M → Y, ∃ u : M → Z,
      ∃ c : FramedSurgery l f t, ∃ d : FramedSurgery r g u, p = c.trace.withCylinder.reverse •• d.trace.withCylinder

/-- The middle reduction. -/
def SphereRecognition :=
 ∀ {Y Z : Type} [TopologicalSpace Y] [SmoothRetract Y] [CompactSpace Y]
         [TopologicalSpace Z] [SmoothRetract Z] [CompactSpace Z] [Nonempty Z]
         {p : Trace Y Z}, SphereTrace p → Nonempty (Z ≃ₜ unitEuclideanSphere 5)

theorem PuncturedSublevel.sphereTrace
   [MorseData (quadraticLift f)] [RegularLevel (quadraticLift f) a] [RegularLevel (quadraticLift f) b]
   (s : SphericalLevel (quadraticLift f) a)
   (w : TwoConnected X) (h : PuncturedSublevel f a b g) :
    SphereTrace (levelTrace (quadraticLift f) h.lt.le) := by
 obtain ⟨d, m, n⟩ := s.existsSphereChart
 obtain ⟨u, t⟩ := levelSet_diffeo m n
 let : Nonempty (levelSet (quadraticLift f) b) := h.upperLevel_nonempty
 let : Nonempty (levelSet (quadraticLift f) a) := (unitEuclideanSphere_ne (by decide)).map u
 have j {n} (m : n < 4) (k : SphereExtensionProperty X n) : TraceExtensionProperty n (levelTrace (quadraticLift f) h.lt.le) :=
     TraceExtensionProperty.mk _ _ (h.extend_in_band m k)
 have p : LowDegreeExtension (levelTrace (quadraticLift f) h.lt.le) := fun n i => by
   obtain rfl|rfl : n = 1 ∨ n = 2 := by have i' : 1 ≤ n ∧ n ≤ 2 := i; omega
   · exact j (by decide) w.1
   · exact j (by decide) w.2.1
 exact ⟨⟨u, t⟩, levelSet_height, levelSet_height, h.upperLevel_extends_paths w.1, h.upperLevel_extends_disks w.2.1,
    j (by decide) w.2.2,
    (h.sorted.middle_handle_decomposition levelSet_height ((fill_euclideanSphere (by decide)).of_homeomorph t.toHomeomorph)
       (h.upperLevel_extends_paths w.1) p).exists_middle_pair levelSet_height p⟩

def LiftedSphereTrace (f : X → ℝ) (a b : ℝ) (g : euclidean 4 → X) :=
 ∃ (_ : MorseData (quadraticLift f)) (_ : RegularLevel (quadraticLift f) a) (_ : RegularLevel (quadraticLift f) b)
     (h : PuncturedSublevel f a b g), SphereTrace (levelTrace (quadraticLift f) h.lt.le)

theorem PuncturedSublevel.liftedTrace (h : PuncturedSublevel f a b g) (w : TwoConnected X) :
    ∃ a, LiftedSphereTrace f a b g :=
   let ⟨a', i, e⟩ := h.exists_spherical_lower_level
   let ⟨u, v, z⟩ := i.regular_lifted_levels
   ⟨a', u, v, z, i, i.sphereTrace e w⟩

end DifferentialTopology.Handles

end

end

end OAI
