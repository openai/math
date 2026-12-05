module

public import OAI.DifferentialTopology.Handles.RealizeSlides
public import OAI.DifferentialTopology.FramedArcs
public import OAI.DifferentialTopology.IsotopyConjugation

/-! Construction of a handle slide along an arc with prescribed endpoints. -/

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

abbrev normalSlideSpace := euclidean 2 × euclidean 1
abbrev slideSpace := ℝ × normalSlideSpace

def transverseEquiv : (ℝ × euclidean 1) ≃L[ℝ] euclidean 2 :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)

def initialSlideChart (z : slideSpace) : attachingChartDomain 3 2 :=
    ((splitLastAxis 2).stereographic z.2.1, transverseEquiv (z.1, z.2.2))

lemma localDiffeoAt_initialSlideChart : LocalDiffeoAt initialSlideChart (0, 0) := by
 have d : InverseGerms (fun z : slideSpace => (z.2.1, z.1, z.2.2))
    (fun z => (z.2.1, z.1, z.2.2)) (0, 0) :=
  ⟨⟨by fun_prop, by fun_prop, EventuallyEq.rfl⟩, EventuallyEq.rfl⟩
 exact d.localDiffeoAt.join ((OrthogonalSplit.inverseGerms_stereographic (splitLastAxis 2) _).localDiffeoAt.prodMap (LocalDiffeoAt.lin transverseEquiv _))

def outerPole : euclidean 3 := (2 : ℝ) • north.val
@[simp] lemma framedDisk_norm : ‖outerPole‖= 2 := by rw [outerPole, norm_smul, unitSphere.unit]; norm_num

def terminalSlideChart (z : slideSpace) : attachingChartDomain 2 3 :=
    ((splitLastAxis 1).stereographic z.2.2, fromPolar ((splitLastAxis 2).stereographic z.2.1, z.1+1) - outerPole)

lemma localDiffeoAt_terminalSlideChart : LocalDiffeoAt terminalSlideChart (1, 0) := by
 have u : InverseGerms (fun z : slideSpace => (z.2.2, z.2.1, z.1+1))
    (fun z => (z.2.2-1, z.2.1, z.1)) (1, 0) := by
   refine ⟨⟨by fun_prop, by fun_prop, Eventually.of_forall ?_⟩, Eventually.of_forall ?_⟩ <;>
     simp
 have v : LocalDiffeoAt (fun z : euclidean 3 => z - outerPole) (fromPolar ((splitLastAxis 2).stereographic 0, 1+1)) := by
   have d : InverseGerms (fun z => z-outerPole) (fun z => z+outerPole) (fromPolar ((splitLastAxis 2).stereographic 0, 1+1)) :=
      ⟨⟨by fun_prop, by fun_prop, Eventually.of_forall (by simp)⟩, Eventually.of_forall (by simp)⟩
   exact d.localDiffeoAt
 exact u.localDiffeoAt.join (((splitLastAxis 1).inverseGerms_stereographic _).localDiffeoAt.prodMap (((((splitLastAxis 2).inverseGerms_stereographic _).localDiffeoAt.prodMap
            (InverseGerms.identity _).localDiffeoAt).join (localDiffeoAt_fromPolar (q := ((splitLastAxis 2).stereographic 0, 1+1)) (by norm_num))).join v))

lemma initialSlideChart_axis (u : euclidean 2) :
   initialSlideChart (0, u, 0) = ((splitLastAxis 2).stereographic u, 0) := by simp [initialSlideChart,←Prod.mk_zero_zero]
@[simp] lemma initialSlideChart_zero : initialSlideChart (0, 0) = (north, 0) := by
 show initialSlideChart (0, 0, 0) = _; rw [initialSlideChart_axis, (splitLastAxis 2).zero_stereographic]

lemma initialSlideChart_mem_core (z : slideSpace) (e : (initialSlideChart z).2 = 0) :
    z.1 = 0 ∧ z.2.2 = 0 :=
 Prod.mk.inj (show (z.1, z.2.2) = 0 from transverseEquiv.injective (e.trans (map_zero transverseEquiv).symm))

def circlePole := (splitLastAxis 1).pole

@[simp] lemma terminalSlideChart_endpoint : terminalSlideChart (1, 0) = (circlePole, 0) := by
 simp [terminalSlideChart, fromPolar, outerPole, circlePole, north]; norm_num

lemma terminalSlideChart_mem_core : ∀ᶠz in 𝓝 ((1,0) : slideSpace),
   (terminalSlideChart z).2 = 0 → z.1 = 1 ∧ z.2.1 = 0 := by
 filter_upwards [(continuous_fst).tendsto ((1, 0) : slideSpace)
                  (Ioi_mem_nhds (show 0<(1 : ℝ) by norm_num))] with z (w : 0<z.1) e
 have p := sub_eq_zero.mp e
 have l := Prod.mk.inj ((diffeoOn_fromPolar (euclidean 3)).injOn
     (by show 0<z.1+1; positivity)
     (show (north, (2 : ℝ)) ∈ _ from by show 0<(2 : ℝ); positivity)
     p)
 exact ⟨by linarith [l.2],
   ((splitLastAxis 2).diffeoOn_stereographic.injOn trivial trivial (l.1.trans (splitLastAxis 2).zero_stereographic.symm))⟩

lemma exists_orientation_reversing_fiberMap
 {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [Nontrivial F] :
 ∃ M : E×F →L[ℝ] E×F, M.det<0 ∧
   ∀ N ∈ ({1, M} : Set _), (∀ z : E×F, (N z).1 = z.1) ∧ ∀ x : E, N (x, 0) = (x, 0) := by
 obtain ⟨p, h⟩ := flip_det (E := F)
 let P:F→L[ℝ] F:=p.toContinuousLinearEquiv
 have b : P.det<0 := by exact_mod_cast h
 let i:E→L[ℝ] E:=1
 refine ⟨i.prodMap P, ?_, ?_⟩
 · have w := detSign_prod (iso_one E) (iso_det.2 b.ne)
   rw[detSign_one, detSign_minus b, one_mul] at w
   by_contra! y
   rw[detSign_pos y] at w
   norm_num at w
 · rintro _ (rfl|rfl)
   · exact ⟨fun _ => rfl, fun _ => rfl⟩
   exact ⟨fun _ => rfl, fun _ => Prod.ext rfl (map_zero P)⟩

variable {I J : Type} [Finite I] [Finite J]
  {l : UniformAttachingMaps I 2 3 Y} {p : FramedTwoSpheres J Y}
  {i : I} {j : J}

variable {g : slideSpace → Y} {z : slideSpace}
structure SlideEndpointConditions (p : FramedTwoSpheres J Y) (l : UniformAttachingMaps I 2 3 Y)
    (j : J) (g : slideSpace → Y) (z : slideSpace) : Prop where
   initialIncidence : ∀ k x, g z = coreSphere p k x → k = j ∧ z.1 = 0 ∧ z.2.2 = 0 ∧ x = (splitLastAxis 2).stereographic z.2.1
   terminalIncidence : g z ∈ coreImages l → z.1 = 1 ∧ z.2.1 = 0
omit [TopologicalSpace Y][SmoothRetract Y][Finite I][Finite J] in
lemma SlideEndpointConditions.initial_time_of_mem_core (v : SlideEndpointConditions p l j g z)
    (e : g z ∈ coreImages p) : z.1 = 0 := by
 obtain ⟨k, x, w⟩ := mem_iUnion.1 e
 exact (v.initialIncidence _ _ w.symm).2.1

def sourceSlide (p : FramedTwoSpheres J Y) (j : J) := p j ∘ initialSlideChart
def targetSlide (l : UniformAttachingMaps I 2 3 Y) (i : I) := l i ∘ terminalSlideChart

omit [Finite J] in lemma AdmissibleAttachingMaps.sourceSlide_localDiffeoAt (a : AdmissibleAttachingMaps p) (j : J) :
    LocalDiffeoAt (sourceSlide p j) (0, 0) := localDiffeoAt_initialSlideChart.join (a.localDiffeoAt _ _ (by simp))
omit [Finite I] in lemma AdmissibleAttachingMaps.targetSlide_localDiffeoAt (b : AdmissibleAttachingMaps l) (i : I) :
    LocalDiffeoAt (targetSlide l i) (1, 0) := localDiffeoAt_terminalSlideChart.join (b.localDiffeoAt _ _ (by simp))

omit [Finite J] in
lemma initial_slideEndpointConditions (a : AdmissibleAttachingMaps p)
    (b : AdmissibleAttachingMaps l) (d : Disjoint (coreImages p) (coreImages l)) (j : J) :
    ∀ᶠz in 𝓝 (0,0), SlideEndpointConditions p l j (sourceSlide p j) z:=by
 have r : sourceSlide p j (0, 0) ∈ openExterior l :=
   (disjoint_left.1 d) (by rw[sourceSlide, comp_apply, initialSlideChart_zero]; exact mem_coreImages ..)
 filter_upwards [(a.sourceSlide_localDiffeoAt j).smoothAt.continuousAt.eventually (b.isOpen_openExterior.eventually_mem r),
    ((localDiffeoAt_initialSlideChart.smoothAt.continuousAt |>.snd).norm).eventually
    (eventually_le_nhds (show ‖(initialSlideChart (0, 0)).2‖ < 1 by simp))]
   with z hz w
 refine ⟨?_, fun i => (hz i).elim⟩
 intro k x e
 have e' : p j (initialSlideChart z) = p k (x, 0) := e
 have i := a.index_eq (z := initialSlideChart z) (w := (x, 0)) w (by simp) e'
 subst k
 have m := Prod.mk.inj (a.parameters_eq (z := initialSlideChart z) (w := (x, 0)) w (by simp) e')
 exact ⟨rfl, (initialSlideChart_mem_core _ m.2).1, (initialSlideChart_mem_core _ m.2).2, m.1.symm⟩

omit [Finite I] in
lemma terminal_slideEndpointConditions (a : AdmissibleAttachingMaps p)
    (b : AdmissibleAttachingMaps l) (d : Disjoint (coreImages p) (coreImages l)) (j : J) (i : I) :
   ∀ᶠz in 𝓝 (1,0), SlideEndpointConditions p l j (targetSlide l i) z:=by
 have r : targetSlide l i (1, 0) ∈ openExterior p :=
    (disjoint_right.1 d) (by rw[targetSlide, comp_apply, terminalSlideChart_endpoint]; exact mem_coreImages ..)
 filter_upwards [(b.targetSlide_localDiffeoAt i).smoothAt.continuousAt.eventually (a.isOpen_openExterior.eventually_mem r),
     localDiffeoAt_terminalSlideChart.smoothAt.continuousAt.snd.norm.eventually
       (eventually_le_nhds (show ‖(terminalSlideChart (1, 0)).2‖ < 1 by simp)), terminalSlideChart_mem_core]
   with z hz w m
 exact ⟨fun k x e => (hz (e.symm ▸ mem_coreImages p k x)).elim, fun u => m ((b.mem_coreImages_iff w).1 u)⟩

end DifferentialTopology.Handles

end
end
end OAI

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

abbrev centralArc (g : slideSpace → Y) := fun t : ℝ => g (t, 0)
variable [CompactSpace Y]
omit [CompactSpace Y] in
lemma exists_slide_path (a : AdmissibleAttachingMaps p) (b : AdmissibleAttachingMaps l) (i : I)
    (j : J)
    (d : Disjoint (coreImages p) (coreImages l)) (w : SphereExtensionProperty Y 1) (s : HasDimension Y 4) :
    ∃ f, EmbeddingOn f timeInterval ∧ ThickeningAt (sourceSlide p j) f 0 ∧ ThickeningAt (targetSlide l i) f 1 ∧
         ∀ t ∈ timeInterval, MeetsOnlyAtEnds f (coreImages p ∪ coreImages l) t := by
 let r : ThickeningAt (sourceSlide p j) (centralArc (sourceSlide p j)) 0 := ⟨a.sourceSlide_localDiffeoAt j, EventuallyEq.rfl⟩
 let t : ThickeningAt (targetSlide l i) (centralArc (targetSlide l i)) 1 := ⟨b.targetSlide_localDiffeoAt i, EventuallyEq.rfl⟩
 obtain ⟨g, m, hp, hl⟩ := smoothAt_bridge r.immersionAt.smoothAt t.immersionAt.smoothAt w.joined
 have z := r.first hp.symm
 have u := t.first hl.symm
 have e : g 0 ≠ g 1 := by
   rw[←z.apply_zero,←u.apply_zero, sourceSlide, targetSlide, comp_apply, comp_apply, initialSlideChart_zero, terminalSlideChart_endpoint]
   exact fun v => disjoint_left.1 d (mem_coreImages p j north) (v.symm ▸ mem_coreImages l i circlePole)
 let F : ℝ → slideSpace := fun t => (t, 0)
 have cf : Continuous F := by fun_prop
 let R := coreImages p ∪ coreImages l
 have l1:∀ᶠx in 𝓝 0,MeetsOnlyAtEnds g R x:=by
   filter_upwards [cf.continuousAt.eventually (initial_slideEndpointConditions a b d j), hp] with x y hx q
   rw[hx] at q
   exact q.elim (fun m =>.inl (y.initial_time_of_mem_core m)) (fun m =>.inr (y.terminalIncidence m).1)
 have l2:∀ᶠx in 𝓝 1,MeetsOnlyAtEnds g R x:=by
   filter_upwards [(cf.continuousAt (x := 1)).eventually (terminal_slideEndpointConditions a b d j i), hl] with x y hx q
   rw[hx] at q
   exact q.elim (fun m =>.inl (y.initial_time_of_mem_core m)) (fun m =>.inr (y.terminalIncidence m).1)
 obtain ⟨f, t, h, k, r⟩ := (arc_position m z.immersionAt u.immersionAt e s (by decide)
     (a.parametrizedDimension.union (b.parametrizedDimension.mono (by decide))) (by decide) l1 l2).exists
 exact ⟨_, t, z.first h.symm, u.first k.symm, r⟩

variable {A : Set ℝ} {W : Set normalSlideSpace} {g : slideSpace → Y}

structure SlidePath (p : FramedTwoSpheres J Y) (l : UniformAttachingMaps I 2 3 Y) (j : J)
    (i : I) (g : slideSpace → Y)
     (A : Set ℝ) (W : Set normalSlideSpace) : Prop where
   openTimes : IsOpen A
   connectedTimes : IsPreconnected A
   openDomain : IsOpen W
   containsUnitInterval : timeInterval ⊆ A
   containsZero : 0 ∈ W
   diffeoOn : DiffeoOn g (A ×ˢ W)
   endpointConditions : ∀ z ∈ A ×ˢ W, SlideEndpointConditions p l j g z
   sourceChart : g=ᶠ[𝓝 (0,0)] sourceSlide p j
   targetChart : ∀ᶠz in 𝓝 (1,0), z.2.2=0 → g z=targetSlide l i z

omit [CompactSpace Y] in
lemma exists_slidePath_with_charts (a : AdmissibleAttachingMaps p)
    (b : AdmissibleAttachingMaps l) (i : I) (j : J)
    (d : Disjoint (coreImages p) (coreImages l)) (w : SphereExtensionProperty Y 1) (s : HasDimension Y 4) :
    ∃ g A W, SlidePath p l j i g A W := by
 obtain ⟨f, t, r, h, v⟩ := exists_slide_path a b i j d w s
 obtain ⟨M, m, u⟩ := exists_orientation_reversing_fiberMap (E := euclidean 2) (F := euclidean 1)
 obtain ⟨N, y, g, k, e1, e2⟩ := t.exists_framed_arc (by convert s; simp) r h m
 have q : {z | SlideEndpointConditions p l j g z} ∈ 𝓝ˢ (timeInterval ×ˢ {0}) := by
    rw[mem_nhdsSet_iff_forall]
    rintro ⟨x, _⟩ ⟨n, rfl⟩
    by_cases O : x = 0
    · subst x
      filter_upwards [initial_slideEndpointConditions a b d j, e1] with z o e
      exact ⟨fun r t w => o.initialIncidence r t (e.symm.trans w), fun w => o.terminalIncidence (e ▸ w)⟩
    have l1 : g (x, 0) ∈ openExterior p := by
      rw[(k _ n).apply_zero]
      intro t
      have v': x = 1 := (v x n (.inl t)).resolve_left O
      subst x
      rw[←h.apply_zero, targetSlide, comp_apply, terminalSlideChart_endpoint] at t
      exact disjoint_left.1 d t (mem_coreImages l i _)
    by_cases P : x = 1
    · subst x
      let H : slideSpace → slideSpace := fun z => (z.1, N z.2)
      let y1 : Continuous H := by fun_prop
      let y2 : H (1, 0) = (1, 0) := Prod.ext rfl (map_zero N)
      have y3 := y1.tendsto (1, 0)
      rw[y2] at y3
      filter_upwards [(k _ n).localDiffeoAt.smoothAt.continuousAt (a.isOpen_openExterior.mem_nhds l1),
         y3 (terminal_slideEndpointConditions a b d j i), e2]
        with z hp hg he
      refine ⟨fun r t w => (hp (w.symm ▸ mem_coreImages p r t)).elim,?_⟩
      intro V
      have y4 := hg.terminalIncidence (by rw[he] at V; exact V)
      exact ⟨y4.1, ((u N y).1 z.2).symm.trans y4.2⟩
    · have l2 : g (x, 0) ∈ openExterior l := by
        rw[(k _ n).apply_zero]; exact fun t => (v _ n (.inr t)).elim O P
      filter_upwards [(k _ n).localDiffeoAt.smoothAt.continuousAt (a.isOpen_openExterior.mem_nhds l1),
         (k _ n).localDiffeoAt.smoothAt.continuousAt (b.isOpen_openExterior.mem_nhds l2)]
         with z hp hl
      exact ⟨fun r t w => (hp (w.symm ▸ mem_coreImages p r t)).elim, fun m => (hl m).elim⟩
 obtain ⟨A, W, t, u', v, c, o, l', r⟩ := exists_arc_neighborhood (thickeningAt_diffeoOn k t.injOn) q
 refine ⟨g, A, W, t, u', v, c, o, l', fun _ j => r j, e1,?_⟩
 filter_upwards [e2] with z e h
 rw[e, changeNormalFrame]
 exact congrArg _ (Prod.ext rfl (show N z.2 = z.2 by rw[←Prod.mk.eta (p := z.2), h]; apply (u _ y).2))

end DifferentialTopology.Handles

end

end

end OAI
