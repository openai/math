module

public import OAI.DifferentialTopology.Handles.SlideArcs
public import OAI.DifferentialTopology.Handles.PuncturedShell

/-! Sliding one attaching sphere over another. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {Y : Type}
 [TopologicalSpace Y] [SmoothRetract Y]

variable {I J : Type} [Finite I] [Finite J]
  {l : UniformAttachingMaps I 2 3 Y} {p : FramedTwoSpheres J Y}
  {i : I} {j : J}

variable {A : Set ℝ} {W : Set normalSlideSpace} {g : slideSpace → Y}

variable {T:ℝ}{b:normalSlideSpace→ℝ}{u:ℝ×Y→Y}{e:Y≃ₜ Y}
abbrev slideCenter (s : ℝ) (c : normalSlideSpace) : slideSpace := (s, c)

section
omit [Finite I] [Finite J]
structure SlideProfile (A : Set ℝ) (W : Set normalSlideSpace) (g : slideSpace → Y) (T : ℝ)
    (b : normalSlideSpace → ℝ)
   (u:ℝ×Y→Y)(e:Y≃ₜY) : Prop where
 timeBound : 1<T
 initialProfile : b=ᶠ[𝓝 0] fun _=>1
 continuousOn : ContinuousOn u (Icc 0 T ×ˢ univ)
 ambientIsotopy : IsAmbientIsotopyEnd e (g '' (A ×ˢ W))
 initial :∀ y, u (0, y) = y
 final :∀ y, u (T, y) = e y
 fixedOutside :∀ s ∈ Icc 0 T,∀ y, y ∉ g '' (A ×ˢ W) → u (s, y) = y
 transported :∀ s ∈ Icc 0 T,∀ c ∈ W,
       s*b c ∈ A ∧ u (s, g (0, c)) = g (s*b c, c)

lemma SlidePath.exists_slideProfile (a : SlidePath p l j i g A W) :
    ∃ T b u e, SlideProfile A W g T b u e := by
 obtain ⟨_, T, _, w, d⟩ := interval_nhds (a.openTimes.eventually_mem (a.containsUnitInterval one_mem_timeInterval))
 have X : T ∈ A := d _ ⟨by linarith, le_rfl⟩
 have t : 0<T := by linarith
 obtain ⟨b, m, r, h⟩ := exists_smooth_cutoff (p := fun x => x ∈ W) isCompact_singleton
      (by rintro _ (rfl : _ = (0 : normalSlideSpace)); exact a.openDomain.eventually_mem a.containsZero)
 obtain ⟨v, K, k, o, q, V, _⟩ := exists_supported_vertical_isotopy a.openTimes a.connectedTimes (a.containsUnitInterval zero_mem_timeInterval) X m h
 obtain ⟨f, f1, f2, f3, f4⟩ := q.transfer a.diffeoOn (a.openTimes.prod a.openDomain) k o
 obtain ⟨e, d, z⟩ := f2 1 one_mem_timeInterval

 let F : ℝ×Y → ℝ×Y := fun p => (p.1/T, p.2)
 have c : Continuous F := by fun_prop
 have r'(s : ℝ) (n : s ∈ Icc 0 T) : s/T ∈ timeInterval := ⟨by have := n.1; positivity, (div_le_one t).mpr n.2⟩
 rw [nhdsSet_singleton] at r
 refine ⟨T, b, f ∘ F, e, w, r, f1.comp c.continuousOn (fun _ j => ⟨r' _ j.1, trivial⟩), d,?_,
      by simp [F, z, div_self t.ne'], fun _ n => f4 _ (r' _ n),?_⟩
 · intro y
   simp only [comp_apply, F, zero_div]
   by_cases i : y ∈ g '' (A ×ˢ W)
   · obtain ⟨x, j, rfl⟩ := i
     rw [f3 _ zero_mem_timeInterval _ j, q.initial]
   exact f4 _ zero_mem_timeInterval _ i
 intro s n c j
 have g' := m.values c
 exact ⟨a.connectedTimes.ordConnected.out (a.containsUnitInterval zero_mem_timeInterval) X ⟨mul_nonneg n.1 g'.1,
      (mul_le_of_le_one_right n.1 g'.2).trans n.2⟩,
    by
      simp only [comp_apply, F]
      rw [f3 _ (r' _ n) _ ⟨a.containsUnitInterval zero_mem_timeInterval, j⟩, V]
      congr 2
      field_simp
      ring⟩

lemma SlideProfile.fixes_other_cores
 (q : SlidePath p l j i g A W)
 (m : SlideProfile A W g T b u e)
 {j': J} (ne : j' ≠ j) :
 ⇑e ∘ coreSphere p j'= coreSphere p j' := by
 ext x
 show e _ = _
 rw [←m.final]
 exact m.fixedOutside _ ⟨by linarith [m.timeBound], le_rfl⟩ _
   (by rintro ⟨y, v, w⟩
       exact ne ((q.endpointConditions _ v).initialIncidence _ _ w).1)

lemma SlideProfile.meets_core_only_at_endpoint
 (q : SlidePath p l j i g A W)
 (m : SlideProfile A W g T b u e)
 (d : Disjoint (coreImages p) (coreImages l))
 (s : ℝ) (h : s ∈ Icc 0 T)
 (x : twoSphere)
 (k : u (s, coreSphere p j x) ∈ coreImages l) :
 s = 1 ∧ x = north := by
 by_cases y : coreSphere p j x ∈ g '' (A ×ˢ W)
 swap
 · rw[m.fixedOutside _ h _ y] at k
   exact (disjoint_left.1 d (mem_coreImages p j x) k).elim
 obtain ⟨⟨t, c, v⟩, w, p'⟩ := y
 obtain ⟨-, (rfl : t = 0), (rfl : v = 0), r⟩ := (q.endpointConditions _ w).initialIncidence _ _ p'
 have l1 := m.transported _ h _ w.2
 rw [←p', l1.2] at k
 obtain ⟨l2, l3⟩ := (q.endpointConditions (s*b (c, 0), c, 0) ⟨l1.1, w.2⟩).terminalIncidence k
 obtain rfl : c = 0 := l3
 rw [show b (0, 0) = 1 from m.initialProfile.eq_of_nhds, mul_one] at l2
 exact ⟨l2, r.trans (splitLastAxis 2).zero_stereographic⟩

lemma SlideProfile.disjoint_after_slide (q : SlidePath p l j i g A W) (m : SlideProfile A W g T b u e)
 (d : Disjoint (coreImages p) (coreImages l)) :
 Disjoint (⇑e '' coreImages p) (coreImages l) := by
  rw[disjoint_left]
  rintro _ ⟨x, v, rfl⟩ y
  obtain ⟨j', a, rfl⟩ := mem_iUnion.1 v
  by_cases z : j'= j
  · subst j'
    rw[←m.final] at y
    linarith [(m.meets_core_only_at_endpoint q d T ⟨by linarith [m.timeBound], le_rfl⟩ _ y).1, m.timeBound]
  rw[show e (coreSphere p j' a) = coreSphere p j' a from congrFun (m.fixes_other_cores q z) a] at y
  exact disjoint_left.1 d v y

def polarChart (z : euclidean 2 × ℝ) := fromPolar ((splitLastAxis 2).stereographic z.1, z.2)

lemma SlideProfile.agrees_near_outerPole (q : SlidePath p l j i g A W)
    (m : SlideProfile A W g T b u e) :
    ∀ᶠz in 𝓝 outerPole, u (‖z‖-1,coreSphere p j (radialDirection z))=l i (circlePole,z-outerPole):=by
 have v := m.timeBound
 change ∀ᶠz in 𝓝 outerPole, _
 have h : LocalDiffeoAt polarChart (0, 2) :=
    ((OrthogonalSplit.inverseGerms_stereographic (splitLastAxis 2) _).localDiffeoAt.prodMap (InverseGerms.identity _).localDiffeoAt).join (localDiffeoAt_fromPolar (by norm_num))
 have r:∀ᶠ z in 𝓝 ((0,2):euclidean 2 × ℝ),
   u (‖polarChart z‖-1, coreSphere p j (radialDirection (polarChart z))) = l i (circlePole, polarChart z-outerPole) := by
   let F : euclidean 2 × ℝ → normalSlideSpace := fun z => (z.1, 0)
   let G : euclidean 2 × ℝ → ℝ := fun z => z.2-1
   have x1 : Tendsto F (𝓝 (0, 2)) (𝓝 0) := (show Continuous F by fun_prop).tendsto _
   have x2 : Tendsto G (𝓝 (0, 2)) (𝓝 1) := by
     rw [←show G (0, 2) = 1 by simp[G]; norm_num]
     exact (show Continuous G by fun_prop).tendsto _
   filter_upwards [x1 (q.openDomain.mem_nhds q.containsZero), x2 (Icc_mem_nhds zero_lt_one v),
     x1.eventually m.initialProfile, (tendsto_const_nhds.prodMk_nhds x1).eventually q.sourceChart,
      (x2.prodMk_nhds x1).eventually q.targetChart] with z xw xr y w o
   have vz : 0<z.2 := by linarith [show 0 ≤ z.2-1 from xr.1]
   have l1 := w
   simp only[F, sourceSlide, comp_apply, initialSlideChart_axis] at l1
   rw [polarChart, norm_fromPolar vz.le, radialDirection_fromPolar vz, coreSphere,←l1, (m.transported _ xr _ xw).2,
      y, mul_one, o rfl, targetSlide, comp_apply, terminalSlideChart]
   simp only[F, G, circlePole, OrthogonalSplit.zero_stereographic, sub_add_cancel]
 have O : outerPole = polarChart (0, 2) := by rw[polarChart, (splitLastAxis 2).zero_stereographic]; rfl
 exact mem_of_superset (O.symm ▸ h.image_mem_nhds r) (by rintro _ ⟨z, i, rfl⟩; exact i)

structure AmbientSlide (l : UniformAttachingMaps I 2 3 Y) (i : I) (p : FramedTwoSpheres J Y) (j : J)
     (e:Y≃ₜY)(R:ℝ)(H:euclideanThree→Y):Prop where
 radiusBound : 2<R
 ambientIsotopy : IsAmbientIsotopyEnd e univ
 disjointIntersection : Disjoint (e '' coreImages p) (coreImages l)
 fixesOthers :∀ k, k ≠ j →⇑e ∘ coreSphere p k = coreSphere p k
 continuousOn : ContinuousOn H (sphericalShell 1 R)
 avoids : MapsTo H (puncturedSet (sphericalShell 1 R) outerPole) (openExterior l)
 initial : H ∘ sphereOfRadius 1 = coreSphere p j
 final : H ∘ sphereOfRadius R = ⇑e ∘ coreSphere p j
 motionRule:∀ᶠz in 𝓝 outerPole, H z=l i (circlePole,z-outerPole)

end
lemma exists_ambientSlide [CompactSpace Y]
 (a : AdmissibleAttachingMaps p) (h : AdmissibleAttachingMaps l) (i : I) (j : J)
 (d : Disjoint (coreImages p) (coreImages l)) (w : SphereExtensionProperty Y 1) (s : HasDimension Y 4) :
    ∃ e R H, AmbientSlide l i p j e R H := by
 obtain ⟨g, A, W, q⟩ := exists_slidePath_with_charts a h i j d w s
 obtain ⟨T, b, u, e, m⟩ := q.exists_slideProfile
 let Z := sphericalShell 1 (T+1)

 let H : euclideanThree → Y := fun z => u (‖z‖-1, coreSphere p j (radialDirection z))
 have t : 2<T+1 := by linarith [m.timeBound]
 have D {x : euclideanThree} (c : x ∈ Z) :‖x‖-1 ∈ Icc 0 T :=
    ⟨sub_nonneg.mpr c.1, (sub_le_iff_le_add.2 c.2)⟩
 refine ⟨e, T+1, H, t, m.ambientIsotopy.weaken (subset_univ _),
   m.disjoint_after_slide q d, fun _ k => m.fixes_other_cores q k,?_,?_,?_,?_, m.agrees_near_outerPole q⟩
 · have v : ContinuousOn radialDirection Z := fun x i =>
       (SmoothAt.radialDirection_smoothAt (z := x)
         (norm_pos_iff.1 (lt_of_lt_of_le zero_lt_one i.1))).continuousAt.continuousWithinAt
   exact m.continuousOn.comp
      (continuousOn_id.norm.sub continuousOn_const |>.prodMk
          ((a.core_embeddingOn j).cont.comp v (mapsTo_univ ..))) (fun _ j => ⟨D j, trivial⟩)
 · intro z hz m'
   obtain ⟨c, r⟩ := m.meets_core_only_at_endpoint q d _ (D hz.1) _ m'
   exact hz.2 (show z = outerPole by
     have l :‖z‖= 2 := by linarith
     rw[←scale_radialDirection z, r, l, outerPole])
 · have l : 0< (1 : ℝ) := by norm_num
   ext x
   simp only [comp_apply, H]
   erw[norm_twoSphere _ l, radialDirection_fromPolar (q := (x, 1)) l, sub_self, m.initial]
 · have l : 0<T+1 := by linarith
   ext x
   simp only [comp_apply, H]
   erw[norm_twoSphere _ l, radialDirection_fromPolar (q := (x, T+1)) l, add_sub_cancel_right, m.final]

end DifferentialTopology.Handles

end

end

end OAI
