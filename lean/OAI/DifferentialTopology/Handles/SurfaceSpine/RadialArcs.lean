module

public import OAI.DifferentialTopology.Handles.HandleSites.HandledDisk

/-! Parametrization of radial arcs in the surface. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles.SurfaceSpine
open GeometricTopology.EmbeddedArc GeometricTopology.SmoothEmbedding
open scoped ContDiff unitInterval

variable {X : Type}[TopologicalSpace X][SmoothRetract X]
  {f : ℝ → X} {T : Set ℝ} {A : Set X}

def LocallyImmersedInto (f : ℝ → X) (A : Set X) (x : ℝ) : Prop :=
   ∃g, ImmersionAt g x∧g x∈A ∧ f=ᶠ[𝓝[≠] x]g

lemma adjust_immersion_on (j : T.Finite) (p :∀ x, x ∉ T → ImmersionAt f x)
   (w :∀ x ∈ T, LocallyImmersedInto f A x) :
   ∃ g, (∀ x, ImmersionAt g x) ∧ MapsTo g T A ∧ EqOn g f Tᶜ := by
 classical
 let g (x) := if h : x ∈ T then (w x h).choose x else f x
 have a : EqOn g f Tᶜ := fun _ h => dite_eq_right h
 refine ⟨g,?_, fun x h => by rw[show g x = _ from dite_eq_left h]; exact (w x h).choose_spec.2.1, a⟩
 intro x
 by_cases k : x ∈ T
 · obtain ⟨q, v, b⟩ := (w x k).choose_spec
   refine q.congrNear ?_
   rw[eventuallyEq_nhdsWithin_iff] at b
   filter_upwards[b, (j.sdiff (t := {x})).isClosed.isOpen_compl.eventually_mem
        (show x ∈ (T\{x})ᶜ by simp)] with y h u
   by_cases n : y = x
   · subst y; exact dite_eq_left k
   exact (a (fun t => u ⟨t, n⟩)).trans (h n)
 exact (p x k).congrNear ((j.isClosed.isOpen_compl.eventually_mem k).mono (fun _ h => a h))

/-- Parametrize a radius. -/
def ray (x : unitCircle) (t : ℝ) := t • x.val

@[simp] lemma norm_ray (x) (t) :‖ray x t‖= |t| := by simp[ray]

lemma ray_embeddingOn (x) (A) : EmbeddingOn (ray x) A := by
   let g := fun y => (y*x.val⁻¹).re
   have h (t) : g (ray x t) = t := by simp only[g, ray, smul_mul_assoc, mul_inv_cancel₀ (unitSphere.ne x), Complex.smul_re, Complex.one_re, smul_eq_mul, mul_one]
   exact ⟨fun _ _ => LeftInverseGerm.immersionAt (g := g)
      ⟨by unfold ray; fun_prop, by unfold g; fun_prop,
        Eventually.of_forall h⟩, (LeftInverse.injective h).injOn⟩

@[fun_prop] lemma continuous_ray (x) : Continuous (ray x) := by unfold ray; fun_prop

variable (C : HandleSites) {x : unitCircle} {t : ℝ} {p : ScaledDisk}

lemma approaches_axes_at_center (d : p ∈ C.sites) (h : p.center = ray x t) :
 LocallyImmersedInto (C.extendedPlaneChart ∘ ray x) C.axisCircles t := by

 let y := p.radius⁻¹ • x.val
 have n : y ≠ 0 := smul_ne_zero (inv_ne_zero p.radius_pos.ne') (unitSphere.ne x)
 have e (u) : ray x u = p.parametrize ((u-t) • y) := by
    rw[ScaledDisk.parametrize, h, ray, smul_comm p.radius, smul_inv_smul₀ p.radius_pos.ne']
    rw[sub_smul, ray]; abel

 obtain ⟨g, q, r, m⟩ := extends_torusParam_radially (inversion_ne_zero n)
 have a := q.join
    ((C.diffeoOn_torusInclusion d).embeddingOn.immersionAt _ (puncturedTorus_subset_chart (axes_subset_puncturedTorus r)))

 let f (w : ℝ) := w-t
 have v : f t = 0 := sub_self _
 have u : ImmersionAt f t :=
    LeftInverseGerm.immersionAt (g := fun r => r+t)
      ⟨by unfold f; fun_prop, by fun_prop, Eventually.of_forall fun z => sub_add_cancel ..⟩
 refine ⟨_, u.join (v ▸ a :
    ImmersionAt (C.torusInclusion p ∘ g) (f t)), ?_,?_⟩

 · simp only[comp_apply, v]
   exact mem_iUnion₂.mpr ⟨_, d, _, r, rfl⟩
 rw [eventuallyEq_nhdsWithin_iff]
 have g': ContinuousAt f t := by unfold f; fun_prop

 have h': ContinuousAt (fun r =>‖f r • y‖) t := by fun_prop
 filter_upwards[g'.eventually (v.symm ▸ m), h'.eventually (gt_mem_nhds (a := _) (show ‖_‖<2 from by rw[v]; simp))]
 rintro w q a l
 change C.extendedPlaneChart (ray x w) = C.torusInclusion p (g (f w))
 rw[v] at q
 rw [← q (sub_ne_zero.mpr l), e, C.extendedPlaneChart_on_handle d a, inversion_smul]

lemma finite_center_preimage (x) :
   (ray x ⁻¹' C.siteCenters).Finite := Set.Finite.preimage (ray_embeddingOn .. |>.injOn) C.finite_siteCenters

def radialPath (x) :=
 Classical.choose <|
   adjust_immersion_on (A := C.axisCircles) (f := C.extendedPlaneChart ∘ ray x) (finite_center_preimage C x)
    (fun t k => ((ray_embeddingOn x univ).immersionAt t trivial).join (C.diffeoOn_compl_centers.embeddingOn.immersionAt _ k))
    (fun _ ⟨_, p, e⟩ => approaches_axes_at_center C p e)

lemma radialPath_eq_off_centers (x) : (∀ t, ImmersionAt (radialPath C x) t) ∧
    MapsTo (radialPath C x) (ray x ⁻¹' C.siteCenters) C.axisCircles ∧
    EqOn (radialPath C x) (C.extendedPlaneChart ∘ ray x) (ray x ⁻¹' C.siteCenters)ᶜ :=
 Classical.choose_spec <|
   adjust_immersion_on (A := C.axisCircles) (f := C.extendedPlaneChart ∘ ray x) (finite_center_preimage C x)
    (fun t k => ((ray_embeddingOn x univ).immersionAt t trivial).join (C.diffeoOn_compl_centers.embeddingOn.immersionAt _ k))
    (fun _ ⟨_, p, e⟩ => approaches_axes_at_center C p e)

lemma continuous_radialPath (x) : Continuous (radialPath C x) :=
 continuous_iff_continuousAt.mpr fun _ => ((radialPath_eq_off_centers C x).1 _).smoothAt.continuousAt

lemma mapsTo_radialPath (x) : MapsTo (radialPath C x) timeInterval C.surface := by
 intro r j
 by_cases u : r ∈ ray x ⁻¹' C.siteCenters
 · exact (C.axisCircles_subset_interior ((radialPath_eq_off_centers C x).2.1 u)).1
 rw[(radialPath_eq_off_centers C x).2.2 u, comp_apply]; exact (C.mem_filling_iff_norm_le_one u).2.1.mpr
   (by rw[norm_ray, abs_of_nonneg j.1]; exact j.2)

def radialImage (x) := radialPath C x '' timeInterval
lemma isCompact_radialImage (x) : IsCompact (radialImage C x) :=
   isCompact_Icc.image (continuous_radialPath C x)

lemma radialImage_subset_surface (x) : radialImage C x ⊆ C.surface :=
    image_subset_iff.mpr (mapsTo_radialPath C x)

lemma extendedPlaneChart_mem_radialImage (w : t ∈ timeInterval) (u : ray x t ∉ C.siteCenters) :
   C.extendedPlaneChart (ray x t) ∈ radialImage C x :=
 ⟨t, w, (radialPath_eq_off_centers C x).2.2 u⟩

lemma not_mem_radialImage_of_direction_ne {z : ℂ} (u : z ∉ C.siteCenters) (n : z ≠ 0)
    (v : radialDirection z ≠ x) :
   C.extendedPlaneChart z ∉ radialImage C x := by
 rintro ⟨t, w, e⟩
 have p : ray x t ∉ C.siteCenters := fun g =>
   (C.mem_filling_iff_norm_le_one u).2.2 (e ▸ (radialPath_eq_off_centers C x).2.1 g)
 have k : (C.extendedPlaneChart ∘ ray x) t = C.extendedPlaneChart z := ((radialPath_eq_off_centers C x).2.2 p).symm.trans e
 cases C.diffeoOn_compl_centers.injOn p u k
 exact v (radialDirection_fromPolar (q := (x, t)) (lt_of_le_of_ne w.1 (by
    intro e; change 0 = t at e; subst t; simp[ray] at n)))

lemma finite_radialImage_inter_axes (x) : (radialImage C x ∩ C.axisCircles).Finite := by
  refine ((finite_center_preimage C x).image (radialPath C x)).subset ?_
  rintro _ ⟨⟨r, _, rfl⟩, g⟩
  refine ⟨_,?_, rfl⟩
  by_contra k
  rw [(radialPath_eq_off_centers C x).2.2 k] at g
  exact (C.mem_filling_iff_norm_le_one k).2.2 g

def radialImages (P : Set unitCircle) :=⋃i ∈ P, radialImage C i

lemma isCompact_radialImages {P} (f : P.Finite) : IsCompact (radialImages C P) :=
 f.isCompact_biUnion fun _ _ => isCompact_radialImage C _

lemma radialImages_subset_surface (P) : radialImages C P ⊆ C.surface :=
    iUnion₂_subset fun _ _ => radialImage_subset_surface C _

lemma finite_radialImages_inter_axes {P} (f : P.Finite) :
    (radialImages C P ∩ C.axisCircles).Finite := by
 simp only[radialImages, iUnion_inter]
 exact f.biUnion fun _ _ => finite_radialImage_inter_axes C _

variable {P : Set unitCircle}

lemma graphNeighborhood_of_radialImage {t : FramedSurface} : HasGraphNeighborhood
    (t.parametrization '' radialImage t.sites x) := by
 rw [radialImage,←image_comp]
 refine graphNeighborhood_of_immersed isCompact_Icc (fun _ u => ⟨_, ?_, .rfl⟩)
 exact ((radialPath_eq_off_centers t.sites x).1 _).join (t.embeddingOn_parametrization.immersionAt _ (mapsTo_radialPath t.sites x u))

lemma radialImages_hasGraphNeighborhood {t : FramedSurface} (f : P.Finite) :
    HasGraphNeighborhood (t.parametrization '' radialImages t.sites P) := by
 simp only [radialImages, image_iUnion]
 intro U N q h
 exact ExtendsArcs.biUnion f (fun i w => graphNeighborhood_of_radialImage q ((subset_biUnion_of_mem w).trans h))

end DifferentialTopology.Handles.SurfaceSpine

end

end

end OAI
