module

public import OAI.DifferentialTopology.Handles.LocalDegree
public import OAI.DifferentialTopology.Handles.PuncturedDomain
public import OAI.DifferentialTopology.Handles.ExteriorDisks

/-! Collapsing the complement of a normal disk to measure an intersection class. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {M : Type}
 [TopologicalSpace M] [SmoothRetract M]

variable {I : Type}
abbrev FramedTwoSpheres (I M : Type) := UniformAttachingMaps I 3 2 M
variable {l : FramedTwoSpheres I M} {i j : I} {d : M → twoSphere}

structure NormalCollapse (l : FramedTwoSpheres I M) (i : I) (d : M → twoSphere) : Prop where
 continuous : Continuous d
 polePreimage : ∀ z, d z = north ↔ z ∈ range (coreSphere l i)
 normalForm : ∀ (x : twoSphere), d ∘ l i =ᶠ[𝓝 (x,0)] (splitLastAxis 2).stereographic ∘ Prod.snd

variable [CompactSpace M] [Finite I]

omit [CompactSpace M] [Finite I] in
lemma AdmissibleAttachingMaps.coreIndex_eq
    (a : AdmissibleAttachingMaps l) {x y : twoSphere} (e : coreSphere l i x = coreSphere l j y) :
    i = j :=
  a.index_eq (z := (x, 0)) (w := (y, 0)) (by simp) (by simp) e

omit [CompactSpace M] [Finite I] in
lemma AdmissibleAttachingMaps.exists_normalCollapse
    (a : AdmissibleAttachingMaps l) (i : I) :
    ∃ d, NormalCollapse l i d := by
 have : Nonempty twoSphere := ⟨north⟩
 let p := splitLastAxis 2
 obtain ⟨(g : M → twoSphere×euclidean 2), v⟩ := (a.closedAttachingDomain_diffeoOn i).embeddingOn.exists_leftInverseGerms (compact_closedAttachingDomain 3 2)
 let t : M → twoSphere := p.stereographic ∘ Prod.snd ∘ g
 have b (x : twoSphere) : InverseGerms (l i) g (x, 0) :=
   (v _ (by simp [closedAttachingDomain])).inverseGerms_of_dim_eq (a.localDiffeoAt i _ (by simp)).same
 obtain ⟨d, c, m, h⟩ := isolate_preimages (isCompact_range (a.core_embeddingOn i|>.cont|>continuousOn_univ.mp))
    (f := t) <| eventually_nhdsSet_iff_forall.mpr (by
       rintro _ ⟨x, rfl⟩
       filter_upwards [(b x).inverseSmoothAt.eventually, (b x).rightInverseNear] with z u w
       have I : SmoothAt t z := by unfold t; fun_prop
       refine ⟨I.continuousAt,?_,?_⟩

       · change p.stereographic (g z).2 = p.pole → _
         rw [←p.zero_stereographic, p.stereographic_inj.eq_iff]
         intro h
         refine ⟨(g z).1, Eq.trans ?_ w⟩
         exact congr_arg (l i) (Prod.ext rfl h.symm)
       · rintro ⟨y, rfl⟩
         change p.stereographic (g (l i (y, 0))).2 = _
         rw [(b y).leftInverse_apply, p.zero_stereographic])
 refine ⟨_, c, h, fun x => ?_⟩
 exact ((m.filter_mono (nhds_le_nhdsSet ⟨x, rfl⟩)).comp_tendsto (b x).smoothAt.continuousAt).trans
    ((b x).leftInverseNear.fun_comp (p.stereographic ∘ Prod.snd))

def degreeHom (d : M → twoSphere) : reducedH₂ M →ₗ[ℤ] ℤ :=
    sphereHomologyEquiv.toLinearMap.comp (inducedMapH₂ d)

omit [SmoothRetract M] [CompactSpace M] in
lemma degreeHom_sphereClass {p : twoSphere → M} {d : M → twoSphere}
    (u : Continuous d) (c : Continuous p) :
    degreeHom d (sphereClass p) = degree (d ∘ p) :=
  congr_arg sphereHomologyEquiv (sphereClass_join c u)

omit [CompactSpace M] [Finite I] in
lemma NormalCollapse.degreeHom_coreClass (t : NormalCollapse l i d)
    (a : AdmissibleAttachingMaps l) (j : I) :
    degreeHom d (sphereClass (coreSphere l j)) = 0 := by
 have y : Continuous (coreSphere l j) := continuousOn_univ.mp (a.core_embeddingOn j).cont
 rw [degreeHom_sphereClass t.continuous y]
 by_cases v : i = j
 · obtain rfl := v
   exact degree_eq_zero_of_omitted_point (t.continuous.comp y) fun x w =>
       north_ne_south (((t.polePreimage _).mpr (mem_range_self x)).symm.trans w)
 exact degree_eq_zero_of_omitted_point (t.continuous.comp y) fun x w =>
   let ⟨_, u⟩ := (t.polePreimage _).mp w
   v (a.coreIndex_eq u)

omit [CompactSpace M] [Finite I] in
lemma AdmissibleAttachingMaps.dual_sphere_degree
    [DecidableEq I]
    (a : AdmissibleAttachingMaps l) (w : SphereExtensionProperty ↥(openExterior l) 2) (i : I) :
    ∃ p : twoSphere → M, Continuous p ∧
      ∀ j d, NormalCollapse l j d → degreeHom d (sphereClass p) = if j = i then 1 else 0 := by
 let r (v : euclidean 2) := l i (north, v)
 have c : ContinuousOn r (closedBall 0 1) :=
    (a.closedAttachingDomain_diffeoOn i).cont.comp (continuous_const.prodMk continuous_id).continuousOn
     (fun _ h => mem_closedBall_zero_iff.mp h)
 obtain ⟨p, t, z, m⟩ := close_disk_in_exterior w c (fun x =>
    (a.mem_openExterior_iff (z := (north, x.val)) x.unit.le).mpr (unitSphere.ne x))
 refine ⟨p, t, fun j d b => ?_⟩
 have k (u : euclidean 2) (h : ‖u‖ ≤ 1) : p ((splitLastAxis 2).stereographic u) = r u := by
    let v : unitEuclideanDisk 2 := ⟨u, mem_closedBall_zero_iff.mpr h⟩
    have := z v; simpa [stereographicCap] using this
 have n (x : twoSphere) (h : (d ∘ p) x = north) : j = i ∧ x = north := by
    have y := (b.polePreimage _).mp h
    have v : x ∈ openCap (splitLastAxis 2) 1 := by
      by_contra s
      exact m s (mem_iUnion.mpr ⟨j, y⟩)
    obtain ⟨u, d, rfl⟩ := v
    have s := (mem_ball_zero_iff.mp d).le

    rw [k u s] at y
    have h := (a.mem_coreImages_iff (i := i) (z := (north, u)) s).mp (mem_iUnion.mpr ⟨j, y⟩)
    obtain rfl : u = 0 := h
    exact ⟨a.coreIndex_eq y.choose_spec, OrthogonalSplit.zero_stereographic _⟩
 rw [degreeHom_sphereClass b.continuous t]
 split
 next v =>
   obtain rfl := v
   have u := ((continuousAt_const (y := north)).prodMk (@continuousAt_id (euclidean 2) _ 0)).eventually
        (b.normalForm north)
   have e : d ∘ p =ᶠ[𝓝 north] id := by
     have r := ((splitLastAxis 2).inverseGerms_stereographic 0).localDiffeoAt.image_mem_nhds
       ((u.and (closedBall_mem_nhds (0 : euclidean 2) zero_lt_one)))
     rw [OrthogonalSplit.zero_stereographic] at r
     filter_upwards [r]
     rintro _ ⟨x, t, rfl⟩
     rw [comp_apply, k _ (mem_closedBall_zero_iff.mp t.2)]
     exact t.1
   rw [degree_of_unique_preimage (x := north) (b.continuous.comp t)
     (fun z => ⟨fun h => (n z h).2, fun h => h.symm ▸ e.eq_of_nhds⟩)
     ((LocalDiffeoAt.id _).congrNear e), localSign, orientationSign_congrNear _ _ e, orientationSign_id]
   rfl
 next v => exact degree_eq_zero_of_omitted_point (b.continuous.comp t) (fun x h => v (n x h).1)

omit [SmoothRetract M] [CompactSpace M] [Finite I] in
lemma NormalCollapse.core_maps_to_north (b : NormalCollapse l i d) (x : twoSphere) : d
    (l i (x, 0)) = north :=
    (b.polePreimage _).mpr (mem_range_self x)

omit [CompactSpace M] [Finite I] in
lemma NormalCollapse.submersion_at_core (b : NormalCollapse l i d)
    (a : AdmissibleAttachingMaps l) (x : twoSphere) :
    SmoothAt d (l i (x, 0)) ∧ SurjectiveDifferential d (l i (x, 0)) := by
 have v := (((SmoothAt.snd (x, (0 : euclidean 2))).thenComp ((splitLastAxis 2).smoothAt_stereographic _)).congrOfEqOnNhd
   (b.normalForm x)).descend_localDiffeoAt (a.localDiffeoAt i _ (by simp))
 let f (z : euclidean 2) := l i (x, z)
 have e := (b.normalForm x).comp_tendsto (g := fun v => (x, v))
     (continuousAt_const.prodMk (continuousAt_id (x := (0 : euclidean 2))))
 have k : SmoothAt f 0 := (a.localDiffeoAt i (x, 0) (by simp)).smoothAt.comp (by fun_prop)
 have p : LocalDiffeoAt (d ∘ f) 0 := ((splitLastAxis 2).inverseGerms_stereographic 0).localDiffeoAt.congrNear e
 exact ⟨v, p.surjectiveDifferential.rev k v⟩

omit [CompactSpace M] [Finite I] in
lemma NormalCollapse.localDiffeoAt (b : NormalCollapse l i d) (a : AdmissibleAttachingMaps l)
  {p : twoSphere → M} {x y : twoSphere} (e : TransverseAt p (DifferentialTopology.Handles.coreSphere l i) x y) :
    LocalDiffeoAt (d ∘ p) x := by
 obtain ⟨v, u⟩ : SmoothAt d (p x) ∧ SurjectiveDifferential d (p x) := by rw [e.sameImage]; exact b.submersion_at_core a y
 have h := e.surjective_normal_projection v u (Eventually.of_forall fun z => (b.core_maps_to_north _).trans (b.core_maps_to_north _).symm)
 have j := e.smoothLeft.thenComp v
 have t : localDim x = localDim ((d ∘ p) x) := by rw [height_euclideanSphere 3 x, height_euclideanSphere 3 _]
 exact ⟨⟨j, (injective_iff_surjective_of_dim_eq j t).mpr h⟩, h⟩

end DifferentialTopology.Handles

end

end

end OAI
