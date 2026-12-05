module

public import OAI.DifferentialTopology.Handles.MayerVietoris
public import OAI.DifferentialTopology.OrientedSphereCharts

namespace OAI

@[expose] public section

/-! Remove, or retain, a compact part of the preimage of the pole. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X : Type}
 [TopologicalSpace X]

abbrev north : twoSphere := (splitLastAxis 2).pole
abbrev south : twoSphere := (splitLastAxis 2).reflect.pole

lemma north_ne_south : north ≠ south := by simpa [north, south] using (splitLastAxis 2).stereographic_ne 0

lemma degree_eq_zero_of_omitted_point {f : twoSphere → twoSphere} (c : Continuous f)
    {y : twoSphere} (a : ∀ x, f x ≠ y) :
    degree f = 0 := by
 obtain ⟨q, rfl⟩ := (splitLastAxis 2).exists_pole y
 have m : Continuous (q.reflect.projection ∘ f) :=
   continuous_iff_continuousAt.mpr fun x =>
     (q.reflect.smoothAt_projection (by simpa using a x)).continuousAt.comp c.continuousAt
 have v : HomotopicOn f (fun _ : twoSphere => q.reflect.stereographic 0) univ univ := by
   apply homotopicOn_of_unitInterval ((continuous_iff_continuousAt.mpr fun u => (q.reflect.smoothAt_stereographic u).continuousAt).comp
       (((continuous_const (y := (1 : ℝ))).sub (continuous_subtype_val.comp continuous_fst)).smul
          (m.comp continuous_snd)))
   · intro x
     change q.reflect.stereographic (((1 : ℝ) - 0) • (q.reflect.projection (f x))) = _
     rw [sub_zero, one_smul]
     exact q.reflect.stereographic_projection (by simpa using a x)
   simp
 rw [degree, sphereClass, inducedMapH₂_homotopicOn v, inducedMapH₂_const, LinearMap.zero_apply, map_zero]

open Classical in
def collapseTowardPole (b : ℝ) (x : twoSphere) : twoSphere :=
   if b = 1 then x else (splitLastAxis 2).reflect.stereographic (b • (splitLastAxis 2).reflect.projection x)

@[simp] lemma collapseTowardPole_one (x : twoSphere) : collapseTowardPole 1 x = x := ite_eq_left rfl
@[simp] lemma collapseTowardPole_zero (x : twoSphere) : collapseTowardPole 0 x = south := by simp [collapseTowardPole, south]

lemma collapseTowardPole_north (b : ℝ) (x : twoSphere) :
    collapseTowardPole b x = north ↔ b = 1 ∧ x = north := by
 unfold collapseTowardPole; split
 next h => simp [h]
 next h =>
   simp only [h, false_and, iff_false]
   simpa using (splitLastAxis 2).reflect.stereographic_ne (b • (splitLastAxis 2).reflect.projection x)

lemma collapseTowardPole_eq {x : twoSphere} (a : x ≠ north) (b : ℝ) :
    collapseTowardPole b x = (splitLastAxis 2).reflect.stereographic (b • (splitLastAxis 2).reflect.projection x) := by
 unfold collapseTowardPole; split
 next h => simp only [h, one_smul]; exact ((splitLastAxis 2).reflect.stereographic_projection (by simpa using a)).symm
 exact rfl

lemma continuousAt_collapseTowardPole {b : X → ℝ} {f : X → twoSphere} {x : X}
    (q : Continuous b) (m : ContinuousAt f x) (n : f x ≠ north) :
    ContinuousAt (fun z => collapseTowardPole (b z) (f z)) x := by
 apply ((((splitLastAxis 2).reflect.smoothAt_stereographic _).continuousAt.comp (q.continuousAt.smul
          (((splitLastAxis 2).reflect.smoothAt_projection (by simpa using n)).continuousAt.comp m))).congr_of_eventuallyEq)
 exact (m.eventually (eventually_ne_nhds n)).mono fun _ h => collapseTowardPole_eq h _

variable {b : X → ℝ} {f : X → twoSphere} {K : Set X}

lemma isolate_preimages [SmoothRetract X]
    (k : IsCompact K)
    (m : ∀ᶠ z in 𝓝ˢ K, ContinuousAt f z ∧ (f z=north ↔ z∈K)) :
    ∃ g, Continuous g ∧ g=ᶠ[𝓝ˢ K] f ∧ ∀z,g z=north ↔ z∈K := by
 obtain ⟨b, v, u, e⟩ := exists_smooth_cutoff k (eventually_nhdsSet_iff_forall.mp m)
 let g z := collapseTowardPole (b z) (f z)
 have a : g =ᶠ[𝓝ˢ K] f := u.mono fun z t => by simp [g,t]
 have t x (w : x ∈ K) := (m.filter_mono (nhds_le_nhdsSet w)).self_of_nhds
 refine ⟨g, continuous_iff_continuousAt.mpr (fun x => ?_), a, fun x => ?_⟩
 · by_cases w : x ∈ K
   · exact (t x w).1.congr_of_eventuallyEq (nhds_le_nhdsSet w a)
   by_cases h : x ∈ tsupport b
   · exact continuousAt_collapseTowardPole (continuous_iff_continuousAt.mpr fun y => (v.smoothAt y).continuousAt)
       (e _ h).1 ((e _ h).2.not.mpr w)
   apply (continuousAt_const (y := south)).congr_of_eventuallyEq
   exact (notMem_tsupport_iff_eventuallyEq.mp h).mono fun z v => by simp [g, v]
 · constructor
   · simp only [g, collapseTowardPole_north]
     rintro ⟨p, q⟩
     exact (e x (subset_tsupport b (by simp [p]))).2.mp q
   intro w
   exact (a.filter_mono (nhds_le_nhdsSet w)).eq_of_nhds.trans ((t x w).2.mpr w)

def collapsePatch (b : X → ℝ) (f : X → twoSphere) (x : X) := collapseTowardPole (1-b x) (f x)

variable {x z : X}

lemma unchanged_off_support (e : z∉tsupport b) : collapsePatch b f=ᶠ[𝓝 z] f :=
 (notMem_tsupport_iff_eventuallyEq.mp e).mono fun t h => by simp [collapsePatch, h]

omit [TopologicalSpace X] in
lemma collapse_ne_north (m : f z ≠ north) : collapsePatch b f z ≠ north :=
  fun h => m ((collapseTowardPole_north _ _).mp h).2

omit [TopologicalSpace X] in
lemma collapse_ne_north_of_one (u : b x = 1) : collapsePatch b f x ≠ north := by
 simpa [collapsePatch, u] using north_ne_south.symm

lemma continuous_collapsePatch
    (m : Continuous f) (u : ∀ᶠ z in 𝓝 x,b z=1)
    (v : Continuous b)
    (w : ∀ z ∈ tsupport b, f z = north → z = x) :
    Continuous (collapsePatch b f) := by
 refine continuous_iff_continuousAt.mpr (fun z => ?_)
 by_cases t : z ∈ tsupport b
 · by_cases l : f z = north
   · obtain rfl := w z t l
     exact (continuousAt_const (y := south)).congr_of_eventuallyEq
       (u.mono fun _ h => by simp [collapsePatch, h])
   exact continuousAt_collapseTowardPole (continuous_const.sub v) m.continuousAt l
 exact m.continuousAt.congr_of_eventuallyEq (unchanged_off_support t)

lemma remove_regular_preimage {f h : twoSphere → twoSphere} {x : twoSphere} {U : Set twoSphere}
   (cf : Continuous f) (ch : Continuous h)
   (e : f=ᶠ[𝓝 x] h)
   (n : ∀ z, h z = north → z = x)
   (m : U ∈ 𝓝 x) :
  ∃ g, Continuous g ∧
    (∀z,z∉U → g=ᶠ[𝓝 z] f) ∧
    (∀ z, g z = north → f z = north ∧ z ≠ x) ∧
    degree f = degree g + degree h := by
 obtain ⟨W, q, o, t⟩ := _root_.mem_nhds_iff.mp (e.and m)
 obtain ⟨b, d, v, i⟩ := exists_smooth_cutoff (isCompact_singleton (x := x))
   (p := fun z => z ∈ W) (by rintro _ (rfl : _ = x); exact o.mem_nhds t)
 rw [nhdsSet_singleton] at v
 have k : Continuous b := continuous_iff_continuousAt.mpr fun z => (d.smoothAt z).continuousAt
 have g := continuous_collapsePatch cf v k (fun z p h => n z ((q (i z p)).1.symm.trans h))
 have j := continuous_collapsePatch ch v k (fun z _ => n z)
 have u {r z} (h : collapsePatch b r z = north) : r z = north ∧ z ≠ x := by
    refine ⟨((collapseTowardPole_north _ _).mp h).2,?_⟩
    rintro rfl; exact collapse_ne_north_of_one v.self_of_nhds h

 refine ⟨_, g, fun z p => unchanged_off_support (fun h => p (q (i z h)).2),
    fun _ h => u h,?_⟩
 rw [←sub_eq_iff_eq_add']
 have y : univ ⊆ interior ((tsupport b)ᶜ) ∪ interior W := by
    rw [(isClosed_tsupport b).isOpen_compl.interior_eq, o.interior_eq]
    intro z _
    by_cases p : z ∈ tsupport b
    · exact Or.inr (i _ p)
    exact Or.inl p
 have z (r : twoSphere → twoSphere) : EqOn r (collapsePatch b r) (tsupport b)ᶜ :=
    fun _ p => EventuallyEq.eq_of_nhds (unchanged_off_support p) |>.symm
 have e := congr_arg sphereHomologyEquiv (inducedMap_sub_eq_on_cover y cf g ch j (z _) (z _) (fun _ h => (q h).1)
    (by intro z h; unfold collapsePatch; rw [(q h).1]) sphereGenerator)
 rw [map_sub, map_sub,←sphereClass,←sphereClass,←sphereClass,←sphereClass,←degree,←degree,←degree,←degree] at e
 rw [degree_eq_zero_of_omitted_point j (y := north) (by intro z a; exact (u a).2 (n z (u a).1)), sub_zero] at e
 exact e

end DifferentialTopology.Handles

end

end

end OAI
