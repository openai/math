module

public import OAI.DifferentialTopology.Handles.Connectivity

namespace OAI

@[expose] public section

/-! Negligible punctures. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X Y : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y]

variable {U : Set X} {n : ℕ}

omit [SmoothRetract X] in
/-- Homotopies staying in a region yield homotopies into the corresponding subtype. -/
lemma lift_homotopy_to_subtype {Z : Type} [TopologicalSpace Z] {f g : Z → U}
    (d : HomotopicOn (Subtype.val ∘ f) (Subtype.val ∘ g) univ U) :
    HomotopicOn f g univ univ := by
 obtain ⟨a, b⟩ := d
 let k (z : timeParameter × Z) := (z.1.val, z.2)
 apply homotopicOn_of_unitInterval (Continuous.subtype_mk
    (b.continuousOn.comp_continuous (show Continuous k from by unfold k; fun_prop)
       (fun z => ⟨z.1.prop, trivial⟩)) (fun z => b.mapsTo ⟨z.1.prop, trivial⟩))
 · intro x; exact Subtype.ext (b.initial trivial)
 exact fun x => Subtype.ext (b.final trivial)

lemma HasDiskExtension.extend_in_complement {r d : ℕ}
    (k : CountablyParametrized r U)
    (b : IsClosed U)
    (h : HasDimension X d) (t : n+r<d)
    {f : unitEuclideanSphere n → ↥Uᶜ}
    (w : HasDiskExtension (Subtype.val ∘ f)) :
    HasDiskExtension f := by
 obtain ⟨g, c, e⟩ := w
 let a := Function.extend Subtype.val g (fun _ => g 0)
 have i (x : unitEuclideanDisk n) : a x.val = g x := Subtype.val_injective.extend_apply ..
 let S : Set (euclidean n) := closedBall 0 1
 have v : ContinuousOn a S :=
     continuousOn_iff_continuous_domRestrict.mpr ((funext i : S.domRestrict a = g).symm ▸ c)
 have j : MapsTo (Subtype.val : unitEuclideanSphere n → _) univ S := fun x _ => (sphereToDisk x).prop
 have m := v.comp continuous_subtype_val.continuousOn j
 have y : a ∘ (Subtype.val : unitEuclideanSphere n → _) = Subtype.val ∘ f :=
    (funext fun x => i (sphereToDisk x)).trans e
 have rel := (compactOpenNhds_pull (f := a) _ continuous_subtype_val.continuousOn j).eventually
    (compactOpenNhds_rel isCompact_univ m b.isOpen_compl (by rw [y]; exact fun x _ => (f x).prop))
 obtain ⟨l, u, q⟩ := ((frequently_smooth_avoiding (isCompact_closedBall ..) v k
    (height_euclidean n) h t).and_eventually rel).exists

 have z : ContinuousOn l S := fun x i => (u.1 x i).continuousAt.continuousWithinAt
 have eq := q (z.comp continuous_subtype_val.continuousOn j) ∅ (fun _ x => x.2.elim)
 rw [y] at eq
 let l' (x : unitEuclideanDisk n) : ↥Uᶜ := ⟨l x.val, u.2 x.prop⟩
 exact (show HasDiskExtension (l' ∘ sphereToDisk) from
   ⟨_, (continuousOn_iff_continuous_domRestrict.mp z).subtype_mk _, rfl⟩).edges (lift_homotopy_to_subtype (g := l' ∘ sphereToDisk) eq)

lemma SphereExtensionProperty.extend_in_complement {r d : ℕ}
    (k : CountablyParametrized r U)
    (b : IsClosed U)
    (h : HasDimension X d) (t : n+r<d)
    (q : SphereExtensionProperty X n) :
    SphereExtensionProperty ↥Uᶜ n := fun _ u => (q _ (continuous_subtype_val.comp u)).extend_in_complement k b h t

lemma FramedSurgery.sphereExtension_exterior [CompactSpace Y] [Nonempty X]
    {I : Type} [Finite I] {p : UniformAttachingMaps I 3 2 X} {f : UniformAttachingMaps I 2 3 Y} {u : X → Y}
    (a : FramedSurgery p f u) (h : HasDimension Y 4)
    (d : SphereExtensionProperty Y 2) :
    SphereExtensionProperty ↥(openExterior p) 2 := by
 obtain ⟨_, b, r, _⟩ := a.swap
 have z : SphereExtensionProperty ↥(openExterior f) 2 := d.extend_in_complement a.targetAdmissible.parametrizedDimension a.targetAdmissible.isCompact_coreImages.isClosed h (by decide)
 exact z.of_retraction
    ((continuousOn_iff_continuous_domRestrict.mp a.diffeoOn.cont).subtype_mk fun z => a.maps z.prop)
    ((continuousOn_iff_continuous_domRestrict.mp b.diffeoOn.cont).subtype_mk fun z => b.maps z.prop)
    (fun x => Subtype.ext (r x.prop))

end DifferentialTopology.Handles

end

end

end OAI
