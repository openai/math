module

public import OAI.DifferentialTopology.Handles.DualSheets

namespace OAI

@[expose] public section

/-! Testing each algebraic intersection with a pushed parallel blue sphere. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {M : Type}
 [TopologicalSpace M] [SmoothRetract M] [CompactSpace M]

variable {I : Type}[Finite I] {l p : FramedTwoSpheres I M} {i j : I} {d : M → twoSphere}

omit [CompactSpace M] in
lemma DualExteriors.exists_parallel_map (w : DualExteriors l p) (j : I) :
 ∃ g : twoSphere → M, HomotopicOn (coreSphere p j) g univ univ ∧
           MapsTo g univ (openExterior p) ∧ g south ∈ openExterior l := by
 have : Nonempty twoSphere := ⟨south⟩
 obtain ⟨_, ⟨y, rfl⟩, h⟩ := (w.swap.isConnected_puncturedCore j).nonempty
 obtain ⟨e, r, a⟩ := isAmbientIsotopyEnd_point (fill_euclideanSphere (m := 3) (n := 1)
   (by decide)).isPathConnected.isConnected.isPreconnected (U := univ)
    univ_mem (mem_univ south) (mem_univ y)
 have t : HomotopicOn (coreSphere p j) (coreSphere p j ∘ e) univ univ :=
    r.homotopicOn.forget.join (w.rightAdmissible.core_embeddingOn j).cont (mapsTo_univ _ _)
 have c : ContinuousAt (fun z => p j (y, z)) 0 :=
   (w.rightAdmissible.localDiffeoAt j (y, 0) (by simp)).smoothAt.continuousAt.comp
     (continuousAt_const.prodMk continuousAt_id)
 obtain ⟨b, ⟨h₁, h₂⟩, u⟩ := (((c.eventually
    (w.leftAdmissible.isOpen_openExterior.mem_nhds h)).and
    (eventually_mem_set.mpr (closedBall_mem_nhds _ zero_lt_one))).filter_mono
       (show (𝓝[≠] (0 : euclidean 2)) ≤ 𝓝 _ from nhdsWithin_le_nhds)|>.and
       self_mem_nhdsWithin).exists
 have u : b ≠ 0 := u
 refine ⟨fun x => p j (e x, b), t.trans ?_,
   fun _ _ => (w.rightAdmissible.mem_openExterior_iff (z := (_, b)) (mem_closedBall_zero_iff.mp h₂)).mpr u,
   by beta_reduce; rw[a]; exact h₁⟩

 let f : ℝ×twoSphere → attachingChartDomain 3 2 := fun z => (e z.2, z.1 • b)
 refine ⟨p j ∘ f, (w.rightAdmissible.closedAttachingDomain_diffeoOn j).cont.comp ?_ ?_,
   mapsTo_univ _ _, by intro; simp [f, coreSphere], by intro; simp [f], by simp⟩
 · unfold f; fun_prop
 exact fun z h => by
   change ‖z.1 • b‖ ≤ 1
   rw[norm_smul, Real.norm_eq_abs, abs_of_nonneg h.1.1]
   exact (mul_le_of_le_one_left (norm_nonneg _) h.1.2).trans (mem_closedBall_zero_iff.mp h₂)

structure ParallelSphere (l p : FramedTwoSpheres I M) (j : I) (q : twoSphere → M) : Prop where
   homotopic : HomotopicOn (coreSphere p j) q univ univ
   smoothAt :∀ x, SmoothAt q x
   poleOutside : q south ∈ openExterior l
   inExterior :∀ x, q x ∈ openExterior p
   transverse :∀ x i y, q x = coreSphere l i y → TransverseAt q (coreSphere l i) x y

omit [CompactSpace M] in
lemma DualExteriors.exists_parallelSphere (w : DualExteriors l p)
    (j : I) :∃ q, ParallelSphere l p j q := by
 obtain ⟨g, a, b, r⟩ := w.exists_parallel_map j
 let f (i : I) : twoSphere → M := coreSphere l i
 let s := parametrizeMap ∘ f
 obtain ⟨q, m, n, t⟩ := ((frequently_in_generalPosition isCompact_univ (countable_range s)
    a.swap.cont).and_eventually
    ((compactOpenNhds_rel isCompact_univ a.swap.cont w.rightAdmissible.isOpen_openExterior b).and
    (compactOpenNhds_open isCompact_singleton (subset_univ _) w.leftAdmissible.isOpen_openExterior
      (mapsTo_singleton.mpr r)))).exists
 have h : Continuous q := continuous_iff_continuousAt.mpr fun x => (m.smoothAt x trivial).continuousAt
 have v := n h.continuousOn ∅ (by simp)
 refine ⟨q, a.trans (v.weaken Subset.rfl (subset_univ _) Subset.rfl),
      fun x => m.smoothAt x trivial, t (mem_singleton _), fun _ => v.swap.maps trivial,
      fun x i y => m.transverseFamily x trivial nofun _ (mem_range_self i) y
        (w.leftAdmissible.core_smoothAt i y) ?_⟩
 change DifferentialTopology.localDim x+DifferentialTopology.localDim y ≤ _
 rw[height_euclideanSphere 3 x, w.dimension, height_euclideanSphere 3 y]

structure ExteriorMeridianTest (l p : FramedTwoSpheres I M) (i : I) (q : twoSphere → M)
    (d : M → twoSphere) (Z : Finset coordinatePlane) : Prop where
 mapsToExterior :∀ x, (q ∘ sphereParam) x ∈ puncturedCore l p i ↔ x ∈ Z
 regularAtPreimages :∀ x ∈ Z, LocalDiffeoAt ((stereographicCoords ∘ d) ∘ q ∘ sphereParam) x
 degree_eq : degree (d ∘ q) =
    ∑ x ∈ Z, (detSign (differential ((stereographicCoords ∘ d) ∘ q ∘ sphereParam) x) : ℤ)

omit [CompactSpace M] [Finite I] in
lemma ParallelSphere.exists_meridian_test {q : twoSphere → M} (s : ParallelSphere l p j q)
    (w : DualExteriors l p) (m : NormalCollapse l i d) :∃ Z, ExteriorMeridianTest l p i q d Z := by
 classical
 have e : RegularAtNorth (d ∘ q) :=
  ⟨m.continuous.comp (continuousOn_univ.mp s.homotopic.swap.cont),
   fun x v => let ⟨y, t⟩ := (m.polePreimage _).mp v
            m.localDiffeoAt w.leftAdmissible (s.transverse _ _ _ t.symm)⟩
 obtain ⟨K, h⟩ := e.exists_localDiffeo_preimages
 have r {x} (a : x ∈ K) : x ≠ south := fun v => s.poleOutside (mem_iUnion.mpr
   ⟨i, (m.polePreimage _).mp ((h.northPreimage _).mpr (v ▸ a))⟩)
 have n (z) : z ∈ K.image stereographicCoords ↔ sphereParam z ∈ K := by
   rw[Finset.mem_image]
   refine ⟨?_, fun u => ⟨_, u, stereographicCoords_leftInverse z⟩⟩
   rintro ⟨x, u, rfl⟩; rwa[sphereParam_stereographicCoords (r u)]
 refine ⟨K.image stereographicCoords, fun z =>?_, fun z t =>?_,?_⟩
 · exact ((and_iff_left (s.inExterior _)).trans
      (((m.polePreimage _).symm.trans (h.northPreimage _)))).trans (n _).symm

 · have u : sphereParam z ∈ K := (n _).mp t
   exact ((inverseGerms_sphereParam z).localDiffeoAt.join (h.localDiffeoAt _ u)).join
      (localDiffeoAt_stereographicCoords (ne_of_eq_of_ne ((h.northPreimage _).mpr u) north_ne_south))
 rw[Finset.sum_image (show InjOn stereographicCoords ↑K from
     (show LeftInvOn sphereParam stereographicCoords ↑K from fun _ t => sphereParam_stereographicCoords (r t)).injOn),
      h.degree_eq_sum_localSigns]
 refine Finset.sum_congr rfl fun x a =>?_
 have b : sphereParam (stereographicCoords x) ∈ K := by rwa[sphereParam_stereographicCoords (r a)]
 rw [show (stereographicCoords ∘ d) ∘ q ∘ sphereParam = stereographicCoords ∘ (d ∘ q) ∘ sphereParam from rfl,
     localSign_stereographicCoordinates (h.localDiffeoAt _ b) ((h.northPreimage _).mpr b),
     sphereParam_stereographicCoords (r a)]

end DifferentialTopology.Handles

end

end

end OAI
