import OAI.Geometry.Skein.Projection.ClosedMovieMap

/-!
Simple folds and transverse double points vary locally as graphs. Genericity persists for nearby
curves.
-/

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]

namespace FramedCurve

structure ProjectionSingularity (L : FramedCurve) (x y : Space) : Prop where
  left : x ∈ L.support
  right : y ∈ L.support
  eq_x : x.1 = y.1
  eq_y : x.2.1 = y.2.1
  le_z : x.2.2 ≤ y.2.2
  tangent_of_eq : x = y→vx (L.conormal x) = 0

variable {σ : J→FramedCurve} {p : J}
variable {a : ℝ} {x y : TransversePlane}

structure LocalSingularityGraph (σ : J→FramedCurve) (p : J) (x y : Space) where
 roots : J×ℝ→Space×Space
 unique : ∀ᶠ z in 𝓝 (p, x, y), (σ z.1).ProjectionSingularity z.2.1 z.2.2→
          z.2 = roots (z.1, z.2.1.1)
 valid : ∀ᶠ z in 𝓝 (p, x, y), (σ z.1).ProjectionSingularity z.2.1 z.2.2→
    (z.2.1 = z.2.2→vy ((σ z.1).conormal z.2.1) ≠ 0 ∧ (σ z.1).simpleFold z.2.1) ∧
    (z.2.1 ≠ z.2.2→(σ z.1).slope z.2.1 ≠ (σ z.1).slope z.2.2)

def HasLocalGraph (x y : Space) := Nonempty (LocalSingularityGraph σ p x y)

def LocallyAbsent (σ : J→FramedCurve) (p : J) (x y : Space) :=
  ¬(σ p).ProjectionSingularity x y→ ∀ᶠ z in 𝓝 (p, x, y), ¬ (σ z.1).ProjectionSingularity z.2.1 z.2.2

lemma localGraph_fold (h : Projection.GenericFiberAt σ p a) (X : x ∈ (σ p).fiber a)
    (t : vx ((σ p).conormal (a, x)) = 0) :
 HasLocalGraph (p := p) (σ := σ) (a, x) (a, x) := by

 obtain ⟨f, F, s, d⟩ := h.locallyImplicit _ X
 obtain ⟨u, r, k⟩ := h.generic.fold _ X t
 let m := fun z => vx (fiberDeriv f z)
 have C : SmoothNear m (p, a, x) := F.mono fun _ i => vx_contDiff (continuous_fiberDeriv (n:=∞) i)
 have b : LocalCoordinate σ p (a, x) cy f :=
   ⟨X, F.self_of_nhds.of_le (by simp), contDiffAt_snd.snd.fst, s, d, (fiberDeriv_y ..).trans_ne u⟩
 have w : ∀ᶠ z in 𝓝 (p, a, x), z.2 ∈ (σ z.1).support→m z = vx ((σ z.1).conormal z.2) :=
     d.mono fun _ i k => congrArg vx (i k)
 have g : LocalCoordinate σ p (a, x) m f :=
   ⟨X, b.equations_cOne, C.self_of_nhds.of_le (by simp), s, d,
    chart_of_vy_ne_zero (m := fun x => m (p, x)) r
     (((continuousAt_const (y := p)).prodMk continuousAt_id).tendsto.eventually w)
     ((hasFiberDeriv (C.self_of_nhds.differentiableAt (by simp))).differentiableAt) b⟩
 have Q : ∀ᶠ z in 𝓝 (p, a, x), z.2 ∈ (σ z.1).support→
       vy ((σ z.1).conormal z.2) ≠ 0 ∧ (σ z.1).simpleFold z.2 := by
   have c := (continuous_fiberDeriv (n:=∞) F.self_of_nhds).continuousAt
   have L: ContinuousAt (fun z=>vy (fiberDeriv f z)) (p,a,x):=by unfold vy det; fun_prop

   have l : ContinuousAt (fun z => fiberDeriv m z (tangent (fiberDeriv f z))) (p, a, x) :=
     (continuous_fiberDeriv (n:=∞) C.self_of_nhds).continuousAt.clm_apply
       (by unfold tangent vx vy vz det; fun_prop)
   filter_upwards [d, w.eventually_nhds, C, L.eventually
     (isOpen_ne.mem_nhds (show vy (fiberDeriv f (p, a, x)) ≠ 0 from by rw [d.self_of_nhds X];exact u)),
      l.eventually (isOpen_ne.mem_nhds
       (show fiberDeriv m _ (tangent (fiberDeriv f (p,a,x)))≠0 from by rw [d.self_of_nhds X];exact g.transverse))]
      with z dh wh F L l X
   rw [dh X] at L l
   exact ⟨L, _, (hasFiberDeriv (F.differentiableAt (by simp))).differentiableAt,
      ((continuousAt_const (y := z.1)).prodMk continuousAt_id).tendsto.eventually wh, l⟩
 obtain ⟨g1, h1⟩ := g.exists_chart ((w.self_of_nhds X).trans t)
 obtain ⟨_, h2⟩ := b.exists_chart rfl
 have e :
     ∀ᶠ z in 𝓝 (p, (a, x), (a, x)), (σ z.1).ProjectionSingularity z.2.1 z.2.2→z.2.1 = z.2.2 := by
    filter_upwards [(continuousAt_fst.prodMk continuousAt_snd.fst).eventually h2.left_inv,
      (continuousAt_fst.prodMk continuousAt_snd.snd).eventually h2.left_inv] with z i j q
    rw [←show cy (z.1, z.2.1) = cy (z.1, z.2.2) from q.eq_y] at j
    exact (i q.left).symm.trans (j q.right)

 refine ⟨fun z => (g1 (z.1, 0), g1 (z.1, 0)), ?_, ?_⟩
 · filter_upwards [e, (continuousAt_fst.prodMk continuousAt_snd.fst).eventually w,
       (continuousAt_fst.prodMk continuousAt_snd.fst).eventually h1.left_inv] with z p i j q
   rw [(i q.left).trans (q.tangent_of_eq (p q))] at j
   exact Prod.ext (j q.left).symm ((p q).symm.trans (j q.left).symm)
 filter_upwards [e, (continuousAt_fst.prodMk continuousAt_snd.fst).eventually Q] with z p i q
 exact ⟨fun _ => i q.left, fun n => (n (p q)).elim⟩

lemma localGraph_crossing (h : Projection.GenericFiberAt σ p a) (X : x ∈ (σ p).fiber a)
    (Y : y ∈ (σ p).fiber a)
     (n : x ≠ y) (t : x.1 = y.1) :
  LocallyAbsent σ p (a, x) (a, y) ∧ HasLocalGraph (p := p) (σ := σ) (a, x) (a, y) := by
 have j:¬(σ p).separated a := fun c => n (c X Y t)
 have c : ∀q ∈ (σ p).fiber a, vx ((σ p).conormal (a, q)) ≠ 0 :=
    fun _ u g => j (h.generic.fold _ u g).2.2.2
 obtain ⟨r, d⟩ := regular_chart (h.locallyImplicit x X) X (c x X)
 obtain ⟨s, e⟩ := regular_chart (h.locallyImplicit y Y) Y (c y Y)
 obtain ⟨f0, u, m, z⟩ := h.locallyImplicit _ X
 obtain ⟨f1, v, b, w⟩ := h.locallyImplicit _ Y
 let val := fun (g : J×Space→TransversePlane) z => vy (fiberDeriv g z)/vx (fiberDeriv g z)
 have slope (g : J×Space→TransversePlane) (i : Space) (a : SmoothNear g (p, i))
     (k : vx (fiberDeriv g (p, i)) ≠ 0) :
     ContinuousAt (val g) (p, i) := by
    have q : ContinuousAt (fiberDeriv g) (p, i) :=
      (continuous_fiberDeriv (n:=∞) a.self_of_nhds).continuousAt
    apply ContinuousAt.div <;> try assumption
    all_goals simp only [vy, vx, det]; fun_prop

 have E : ContinuousAt
    (fun z : J×Space×Space => (val f0 (z.1, z.2.1), val f1 (z.1, z.2.2))) (p, (a, x), (a, y)) :=
      ((slope _ _ u (by rw [z.self_of_nhds X];exact c x X)).comp (f := fun z : J×Space×Space => (z.1, z.2.1)) (x := (p, (a, x), (a, y)))
        (continuousAt_fst.prodMk continuousAt_snd.fst)).prodMk
       ((slope _ _ v (by rw [w.self_of_nhds Y];exact c y Y)).comp (f := fun z : J×Space×Space => (z.1, z.2.2)) (x := (p, (a, x), (a, y)))
        (continuousAt_fst.prodMk continuousAt_snd.snd))
 constructor
 · intro p'
   have e : y.2 < x.2 :=
     not_le.mp fun b => p' ⟨X, Y, rfl, t, b, fun s => (n (congrArg Prod.snd s)).elim⟩
   exact ((show ContinuousAt (fun z : J×Space×Space => z.2.2.2.2) (p, (a, x),
           (a, y)) from by fun_prop).eventually_lt
      (by fun_prop) (show (p,(a,x),(a,y)).2.2.2.2<(p,(a,x),(a,y)).2.1.2.2 from e)).mono
     fun _ e i => e.not_ge i.le_z
 refine ⟨fun z => ((z.2, r z), (z.2, s z)), ?_, ?_⟩
 · filter_upwards [(continuousAt_fst.prodMk continuousAt_snd.fst).eventually d.unique,
    (continuousAt_fst.prodMk continuousAt_snd.snd).eventually e.unique]
    with z d e i
   specialize e i.right
   rw [← i.eq_x] at e
   exact Prod.ext (Prod.ext rfl (d i.left).symm)
     (Prod.ext i.eq_x.symm e.symm)

 have W := E.eventually (isClosed_diagonal.isOpen_compl.eventually_mem (by
    change val f0 _ ≠ val f1 _
    unfold val;rw [z.self_of_nhds X, w.self_of_nhds Y]
    exact (h.generic.crossing _ _ X Y n t).1))
 filter_upwards [W, (continuousAt_fst.prodMk continuousAt_snd.fst).eventually z,
   (continuousAt_fst.prodMk continuousAt_snd.snd).eventually w] with q en hx hy i
 change val f0 _ ≠ val f1 _ at en
 unfold val at en
 rw [hx i.left, hy i.right] at en
 exact ⟨fun m => (en (m ▸ rfl)).elim, fun _ => en⟩

lemma GenericFiberAt.locallyAbsent_and_hasLocalGraph (h : Projection.GenericFiberAt σ p a) (X : x ∈ (σ p).fiber a)
    (Y : y ∈ (σ p).fiber a) :
   LocallyAbsent σ p (a, x) (a, y) ∧ HasLocalGraph (p := p) (σ := σ) (a, x) (a, y) := by
 by_cases n : x = y

 · subst y
   by_cases t : vx ((σ p).conormal (a, x)) = 0
   · exact ⟨fun m => (m ⟨X, X, rfl, rfl, le_rfl, fun _ => t⟩).elim, localGraph_fold h X t⟩
   obtain ⟨g, r⟩ := regular_chart (h.locallyImplicit x X) X t
   obtain ⟨f, F, d, s⟩ := h.locallyImplicit x X
   have c : ContinuousAt (fun z => vx (fiberDeriv f z)) (p, a, x) :=
    (vx_contDiff (continuous_fiberDeriv (n:=∞) F.self_of_nhds)).continuousAt
   have Q : ∀ᶠ z in 𝓝 (p, (a, x), (a, x)), ¬ (σ z.1).ProjectionSingularity z.2.1 z.2.2 := by
     filter_upwards [(continuousAt_fst.prodMk continuousAt_snd.fst).eventually s,
      (continuousAt_fst.prodMk continuousAt_snd.fst).eventually (c.eventually
       (isOpen_ne.mem_nhds (show vx (fiberDeriv f (p,a,x)) ≠ 0 by rw [s.self_of_nhds X];exact t))),
       (continuousAt_fst.prodMk continuousAt_snd.fst).eventually r.unique,
       (continuousAt_fst.prodMk continuousAt_snd.snd).eventually r.unique]
       with z i j k l u
     have w := k u.left;rw [u.eq_x] at w
     rw [i u.left] at j
     exact j (u.tangent_of_eq (Prod.ext u.eq_x (w.symm.trans (l u.right))))
   exact ⟨fun _ => Q, fun _ => 0, Q.mono (fun _ x y => (x y).elim),
       Q.mono (fun _ x y => (x y).elim)⟩
 by_cases t : x.1 = y.1
 · exact localGraph_crossing h X Y n t

 have Q : ∀ᶠ z in 𝓝 (p, (a, x), (a, y)), ¬ (σ z.1).ProjectionSingularity z.2.1 z.2.2 := by
   exact (((continuousAt_snd (p := (p, (a, x), (a, y)))).fst.snd.fst.prodMk
         continuousAt_snd.snd.snd.fst).eventually
      (isClosed_diagonal.isOpen_compl.eventually_mem t)).mono fun _ m f => m f.eq_y
 exact ⟨fun _ => Q, fun _ => 0, Q.mono (fun _ x y => (x y).elim), Q.mono (fun _ x y => (x y).elim)⟩

variable {L : FramedCurve} {b c d e : TransversePlane}

lemma GenericAt.uni (q : GenericAt L a)
    (v : ProjectionSingularity L (a, b) (a, c)) (w : ProjectionSingularity L (a, d) (a, e)) :
      (b, c) = (d, e) := by
 have t : b.1 = c.1 := v.eq_y
 have u : d.1 = e.1 := w.eq_y
 have r : b.2 ≤ c.2 := v.le_z
 have s : d.2 ≤ e.2 := w.le_z
 by_cases i : b = c
 · subst b
   obtain ⟨_, _, k, n⟩ := q.fold _ v.left (v.tangent_of_eq rfl)
   cases n w.left w.right u
   exact congrArg (fun z => (z, z)) (Classical.byContradiction fun h => k d w.left
       (Ne.symm h) (w.tangent_of_eq rfl))
 by_cases j : d = e
 · exact (i ((q.fold _ w.left (w.tangent_of_eq (congrArg _ j))).2.2.2 v.left v.right t)).elim
 have D := (q.crossing _ _ v.left v.right i t).2
 have f : d = b ∨ d = c := Classical.or_iff_not_imp_left.mpr fun k =>
   Classical.byContradiction fun m => D _ w.left k m _ w.right (Ne.symm j) u.symm
 have g : e = b ∨ e = c := Classical.or_iff_not_imp_left.mpr fun k =>
   Classical.byContradiction fun m => D _ w.right k m _ w.left j u
 rcases f with rfl|rfl <;> rcases g with l|l <;> cases l <;> (try rfl) <;> (try contradiction)
 exact (i (Prod.ext t (le_antisymm r s))).elim

lemma ProjectionSingularity.cross (v : b ∈ L.fiber a) (w : c ∈ L.fiber a)
   (n : b ≠ c) (h : b.1 = c.1) :
   ProjectionSingularity L (a, b) (a, c) ∨ ProjectionSingularity L (a, c) (a, b) :=
 (le_total b.2 c.2).imp (fun s => ⟨v, w, rfl, h, s, fun i => (n (congrArg Prod.snd i)).elim⟩)
   fun s => ⟨w, v, rfl, h.symm, s, fun i => (n (congrArg Prod.snd i.symm)).elim⟩

lemma ProjectionSingularity.criterion
  (U : ∀{b c d e}, ProjectionSingularity L (a, b) (a, c) → ProjectionSingularity L (a, d) (a, e) →
      (b, c) = (d, e))
  (V : ∀{b c}, ProjectionSingularity L (a, b) (a, c)→
    (b = c→vy (L.conormal (a, b)) ≠ 0 ∧ L.simpleFold (a, b)) ∧
    (b ≠ c→L.slope (a, b) ≠ L.slope (a, c))) :
   GenericAt L a := by
 constructor
 · intro b i z
   have x : ProjectionSingularity L (a, b) (a, b) := ⟨i, i, rfl, rfl, le_rfl, fun _ => z⟩
   refine ⟨((V x).1 rfl).1, ((V x).1 rfl).2, ?_, ?_⟩
   · exact fun w y e g => e (congrArg Prod.fst (U ⟨y, y, rfl, rfl, le_rfl, fun _ => g⟩ x))

   intro u g v j t;by_contra n
   rcases cross g j n t with y|y
   · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (U x y); contradiction
   obtain ⟨rfl, rfl⟩ := Prod.mk.inj (U x y); contradiction
 intro b c i j n t
 have x := cross i j n t
 refine ⟨x.elim (fun x => (V x).2 n) (fun x => ((V x).2 (Ne.symm n)).symm), ?_⟩
 intro u k g l v d e h
 rcases cross d k e h with f|f
 · exact x.elim (fun y => l (congrArg Prod.snd (U f y))) fun y => g (congrArg Prod.snd (U f y))
 exact x.elim (fun y => g (congrArg Prod.fst (U f y))) fun y => l (congrArg Prod.fst (U f y))

theorem eventually_generic (h : Projection.GenericFiberAt σ p a) :
    ∀ᶠ z in 𝓝 (p, a), (σ z.1).GenericAt z.2 := by
 let P :=
   fun (r : J×ℝ→Space×Space) (z : J×Space×Space) => (σ z.1).ProjectionSingularity z.2.1 z.2.2→
   z.2 = r (z.1, z.2.1.1) ∧ (z.2.1 = z.2.2→vy ((σ z.1).conormal z.2.1) ≠ 0 ∧
      (σ z.1).simpleFold z.2.1) ∧ (z.2.1 ≠ z.2.2→
          (σ z.1).slope z.2.1 ≠ (σ z.1).slope z.2.2)
 have S : ∃ r, ∀b ∈ (σ p).fiber a, ∀c ∈ (σ p).fiber a,
       ∀ᶠ z in 𝓝 (p, (a, b), (a, c)), P r z := by
   by_cases k : ∃b c, (σ p).ProjectionSingularity (a, b) (a, c)
   · obtain ⟨b, c, k⟩ := k
     obtain ⟨g⟩ := (GenericFiberAt.locallyAbsent_and_hasLocalGraph h k.left k.right).2
     refine ⟨g.roots, fun d i e j => ?_⟩
     by_cases u : (σ p).ProjectionSingularity (a, d) (a, e)
     · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h.generic.uni k u)
       exact (g.unique.and g.valid).mono fun y t v => ⟨t.1 v, t.2 v⟩
     exact ((GenericFiberAt.locallyAbsent_and_hasLocalGraph h i j).1 u).mono fun y t v => (t v).elim

   exact ⟨fun _ => 0, fun d i e j => ((GenericFiberAt.locallyAbsent_and_hasLocalGraph h i j).1 (fun u => k ⟨d, e, u⟩)).mono
          fun _ t v => (t v).elim⟩
 obtain ⟨r, k⟩ := S
 let R :=
   fun (w : J×ℝ) (y : TransversePlane) (u : J×ℝ) (z : TransversePlane) => P r (w.1, (w.2, y), u.2,
       z)
 have t :=
   UpperCompactAt.test_near h.upperCompact h.upperCompact (P := fun z w => R z.1 z.2 w.1 w.2)
    (fun z i w j => (((show ContinuousAt
      (fun y : ((J×ℝ)×TransversePlane)×(J×ℝ)×TransversePlane => (y.1.1.1, (y.1.1.2, y.1.2), y.2.1.2, y.2.2))
      (((p,a),z),(p,a),w) from by fun_prop)).eventually
        (k z i w j)).mono fun _ u _ _ => u)
 filter_upwards [(continuousAt_id.prodMk continuousAt_id).eventually t] with z e
 apply ProjectionSingularity.criterion
 · intro b c d u f g
   exact Prod.mk.inj ((e _ f.left _ f.right f).1.trans (e _ g.left _ g.right g).1.symm) |>.imp
      (congrArg Prod.snd) (congrArg Prod.snd) |>.rec (fun a b => Prod.ext a b)
 exact fun f => ⟨fun y => (e _ f.left _ f.right f).2.1 (Prod.ext rfl y),
   fun y => (e _ f.left _ f.right f).2.2 fun g => y (congrArg Prod.snd g)⟩

end FramedCurve

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

lemma RegularSlice.eventually_generic {p : J} {σ : J→FramedSurface} {t}
   (d : RegularSlice σ p t) (w : (σ p).genericSlice t) : ∀ᶠ z in 𝓝 (p, t),
     (σ z.1).genericSlice z.2 := by
 obtain ⟨K, s, q⟩ := d.upperCompact.locally_compact_bound
 filter_upwards [q, UpperCompactAt.near_uniform (s.image continuous_fst)
    (P := fun (y : J×ℝ) x => ((σ y.1).slice y.2).GenericAt x) fun x _ =>
      FramedCurve.eventually_generic (d.genericFiberAt x (w x))] with z h e
 intro x
 by_cases i : x ∈ Prod.fst '' K
 · exact e _ i
 have l(u) : (x, u) ∈ ((σ z.1).slice z.2).support→False :=
   fun k => i (mem_image_of_mem Prod.fst (h k))
 exact ⟨fun _ k => (l _ k).elim, fun _ _ k => (l _ k).elim⟩

namespace FramedCurve
/-- Canonical extension by zero. -/
def ZeroOffSupport (L : FramedCurve) := ∀v, v ∉ L.support→L.conormal v = 0

lemma ZeroOffSupport.etch {L : FramedCurve} (d : L.ZeroOffSupport) (f : Space→Space) :
    (L.pullback f).ZeroOffSupport :=
 fun v h=> by change _ ∘L _=0; rw [d _ h]; rfl

end FramedCurve

/-- Sweep out changing level sets of an essentially fixed `FramedCurve` L. -/
def pullbackMovie (L : FramedCurve) (g : SpaceTime→Space) : FramedSurface :=
 ⟨g ⁻¹' L.support, fun p => L.conormal (g p) ∘L fderiv ℝ g p⟩

lemma slice_pullbackMovie (L : FramedCurve) {g : SpaceTime→Space} (n : ContDiff ℝ ∞ g) (t) :
  (pullbackMovie L g).slice t = L.pullback (fun v => g (t, v)) := by
 refine congr (congrArg FramedCurve.mk rfl) (funext fun v => ?_)
 exact congrArg (ContinuousLinearMap.comp _) (fiberDeriv_eq (n.differentiable (by simp)
       (t, v))).symm

omit [FiniteDimensional ℝ J] in
theorem regularSlice_pullbackMovie {p : J} {L : J→FramedCurve}
    (d : ∀x, FramedLocus.RegularAt (framedSurface ∘ L) p x)
 (s : UpperCompactAt (fun z => (L z).support) p)
 {g : ℝ→Space→Space} (h : DiffeomorphismFamily g)(t) :
 RegularSlice (fun q => pullbackMovie (L q) (Function.uncurry g)) p t := by
 obtain ⟨K, l, e⟩ := s.locally_compact_bound

 let f := h.lift.homeomorph.symm
 let D := f '' (Icc (t-1) (t+1) ×ˢ K)
 apply RegularSlice.of_framedLocus
 · intro x
   exact
    (d (g t x)).pullback (r := id) (Eventually.of_forall fun _ => contDiffAt_id)
     (l := fun _ => Function.uncurry g)
     (Eventually.of_forall fun _ => h.smooth.contDiffAt.comp _ contDiffAt_snd)
     (by intro y; obtain ⟨u,i⟩:= (h.invertible t).surjective_fderiv x y
         exact ⟨(0,u),Eq.trans ((DFunLike.congr_fun (fiberDeriv_eq (h.smooth.differentiable (by simp) (t,x))) u).symm) i⟩)
 refine ⟨Prod.snd '' D, ((isCompact_Icc.prod l).image f.continuous).image continuous_snd, ?_⟩
 filter_upwards [continuousAt_fst.eventually e, continuousAt_snd.eventually
     (eventually_ge_nhds (sub_one_lt t) |>.and (eventually_le_nhds (lt_add_one t)))]
    with z v w
 exact fun y u => mem_image_of_mem Prod.snd
    (show (z.2, y) ∈ D from ⟨(z.2, g z.2 y), ⟨w, v u⟩, h.lift.homeomorph.symm_apply_apply (z.2, y)⟩)

omit [FiniteDimensional ℝ J] in
lemma regular_pullbackMovie {L : FramedCurve} (d : L.regular)
 {g : ℝ→Space→Space} (h : DiffeomorphismFamily g)(t) : RegularSlice (fun _ :
     J => pullbackMovie L (Function.uncurry g)) 0 t :=
 regularSlice_pullbackMovie (L := fun _ : J => L)
   (fun x => (d.2 x).pull (r := fun _ : J => 0) (Eventually.of_forall fun _ => contDiffAt_const))
   ⟨d.1, fun _ u => Eventually.of_forall fun _ => u⟩ h t

lemma FramedCurve.zeroOffSupport_id {L : FramedCurve} (b : L.ZeroOffSupport) {g : Space→Space}
    (d : Function.Injective g)
    (v : ∀y ∈ L.support, g =ᶠ[𝓝 y] id) : L.pullback g = L := by
 have u : (L.pullback g).support = L.support :=
   Set.ext fun x => show g x ∈ L.support ↔ x ∈ L.support from
    ⟨fun i => Eq.mp (congrArg (fun z => z ∈ L.support) (d (v (g x) i |>.eq_of_nhds))) i,
      fun i=> by rw [(v _ i).eq_of_nhds];exact i⟩

 have j : (L.pullback g).conormal = L.conormal := by
   funext x; by_cases i : x ∈ L.support
   · simp [pullback, (v _ i).eq_of_nhds, (v _ i).fderiv_eq]
   rw [(b.etch g) _ (u.symm ▸ i), b _ i]
 exact congr (congrArg mk u) j

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter

open Function GenericProjection GenericProjection.FiberFamily
  GenericProjection.FiberFamily.IncidenceBounds
namespace CurvePerturbation
variable {Θ : Type} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [FiniteDimensional ℝ Θ]

-- g pullback `DiffeomorphismFamily`.
def sliceEmbedding (L : FramedCurve) (g : ℝ→Space→Space) (k : Space→ℝ) :
    SliceEmbedding Space (ℝ×ℝ) where
 pos p := p.2
 loc p v := g p.1 v
 cutoff p v := k (g p.1 v)
 support _ := L.support
 conormal _ := L.conormal

variable {g : ℝ→Space→Space} {k : Space→ℝ} {q : PerturbationFamily Space Θ Space}

def perturb (q : PerturbationFamily Space Θ Space) (k : Space→ℝ) (t : Θ) : Space→Space :=
  fun v => v+k v • q v t

lemma smoothEmbedding {L} (u : DiffeomorphismFamily g) (i : ContDiff ℝ ∞ k) :
    (sliceEmbedding L g k).SmoothEmbedding := by
 have e := u.smooth.comp (f := fun z : (ℝ×ℝ)×Space => (z.1.1, z.2))
     (contDiff_fst.fst.prodMk contDiff_snd)
 exact ⟨contDiff_snd, e, i.comp e, fun j => (u.invertible _).bijective.1,
     fun j p => ((u.invertible _).derivEquiv p).injective⟩

lemma bad_times_small {J : Type} [NormedAddCommGroup J]
    [NormedSpace ℝ J] [FiniteDimensional ℝ J]
    {X : Type}{ν : X→Submodule ℝ Θ}{u : FiberFamily X (J×ℝ) Θ}
    (h:u.IncidenceBounds ν) (j:J) : LowerDimensional {θ|∃t,Nongeneric u (j,t) θ}:=by

 apply (LowerDimensional.mono ((h.nongeneric_bound.along (Prod.mk j)
         (contDiff_const.prodMk contDiff_id)).lowerDimensional (by simp)))
 rintro θ ⟨t, d, n⟩
 obtain ⟨x, l, _, w⟩ : Tagged u.nongeneric u (j, t) θ 4 :=
   by_contra fun v => n (h.generic_of_avoidance d v)
 exact ⟨t, x, w, l.trans (by decide)⟩

def genericParameter (u : FiberFamily Space (ℝ×ℝ) Θ) (θ : Θ) :=
    FrequentlyRegular u θ ∧ (¬HasDegeneracy u θ) ∧ ∀s : ℚ, ¬∃t, Nongeneric u (s, t) θ

lemma bad_parameters_small (L) (d : DiffeomorphismFamily g) (i : ContDiff ℝ ∞ k)
 (l : InterpolatesPolynomials q 23) :
 LowerDimensional {θ|¬ genericParameter ((sliceEmbedding L g k).fiberFamily q) θ}:=by
 have h := (smoothEmbedding (L := L) d i).incidenceBounds l
 apply ((((h.frequently_regular (by simp) ?_).union (h.degeneracy_small
         (by simp [Module.finrank_prod]))).union
    (LowerDimensional.all (fun j : ℚ => bad_times_small h (j : ℝ)))).mono)
 · intro θ e
   by_contra! a
   simp at a
   exact e ⟨a.1.1, a.1.2, fun r => not_exists.mpr (a.2 r)⟩
 intro j a b n
 apply Set.disjoint_left.mpr
 rintro _ ⟨x, rfl⟩ ⟨y, w⟩
 exact n.ne' (congrArg Prod.fst ((d.invertible _).bijective.1 w))

def perturbedMovie (q : PerturbationFamily Space Θ Space) (k : Space→ℝ) (g : ℝ→Space→Space)
    (L : FramedCurve) :
    Θ→FramedSurface :=
 fun θ => pullbackMovie (L.pullback (CurvePerturbation.perturb q k θ)) (uncurry g)

lemma projectableTime {L : FramedCurve}
  (d : DiffeomorphismFamily g) (l : L.regular)
  (a : L.support ⊆ support k)
  {θ : Θ} (w : SmoothInvertible (CurvePerturbation.perturb q k θ))
  {t : ℝ}
  (s : RegularSlice (perturbedMovie q k g L) θ t)
  (o : genericParameter ((sliceEmbedding L g k).fiberFamily q) θ) :
   GenericSlices.ProjectableTime (perturbedMovie q k g L θ) t := by
 let u := (sliceEmbedding L g k).fiberFamily q
 have lf(t x : ℝ) : u.link (t, x) θ = (perturbedMovie q k g L θ).slice t := by
    unfold perturbedMovie
    rw [slice_pullbackMovie _ d.smooth]
    refine congr (congrArg FramedCurve.mk rfl) (funext fun v => ?_)
    exact congrArg (ContinuousLinearMap.comp _)
        (fderiv_comp _ (w.smooth.differentiable (by simp) (g t v))
           ((d.invertible t).smooth.differentiable (by simp) _))
 have p(j) : u.valid j θ := by
    intro v m
    refine ⟨?_, FramedLocus.opens _ ((l.2 _).pull (r := fun _ : ℝ×ℝ => 0)
         (p := j) (Eventually.of_forall fun _ => contDiffAt_const)) m⟩
    let z := g j.1 (j.2, v)
    change z+k z • q z θ ∈ L.support at m
    change k z ≠ 0
    intro e; rw [e, zero_smul, add_zero] at m;exact a m e
 refine ⟨fun _ _ => ⟨fun x _ => (o.1 t x).mono ?_, fun x _ => s.countable_fiber ?_, fun x _ => ?_⟩,
     ?_⟩
 · intro v y
   have Q := (Classical.not_not.mp fun k => y ⟨p _, k⟩ :
       (u.link (t, v) θ).transverse v ∧ (u.link (t, v) θ).separated v)
   rw [lf] at Q
   obtain ⟨_, _, c⟩ :=
     (s.genericFiberAt v (FramedCurve.generic_of_regular _ _ Q.1 Q.2)).regular_branches Q.1 Q.2
   exact ⟨_, _, c.eventually_sorted.self_of_nhds.1⟩
 · have j:{z∈u.fiber (t,x) θ | vx (u.conormal (t,x) θ z)=0}.Countable:=
      by_contra fun k => o.2.1 ⟨(t, x), p _, .inr k⟩
   unfold FiberFamily.fiber FiberFamily.conormal at j
   rw [lf] at j
   exact j
 · intro y v
   refine visible _ fun ⟨j₂, j₁⟩ => o.2.1 ⟨(t, x), p _,
    .inl ⟨_, y, ⟨⟨p _, v, rfl⟩, ?_, ?_⟩⟩⟩
   · unfold FiberFamily.conormal;change (u.link _ _).conormal _ _ = 0;rw [lf];exact j₁
   unfold FiberFamily.conormal; change (u.link _ _).conormal _ _ = 0;rw [lf];exact j₂
 intro e
 obtain ⟨b, _, _, ⟨m, r⟩, _⟩ := exists_three_rationals t (eventually_nhdsWithin_iff.mp e)
 obtain ⟨x, f⟩ := not_forall.mp (r m)
 exact o.2.2 _ ⟨x, p _, by rw [show ((sliceEmbedding L g k).fiberFamily q) = u from rfl, lf]; exact f⟩

theorem exists_generic_pullback {L : FramedCurve}
  (l : L.regular) (U : Set Space) (u : IsOpen U) (m : L.support ⊆ U)
  (d : DiffeomorphismFamily g) {a b : ℝ}
  (v : AdmissibleMovie (pullbackMovie L (uncurry g)) a b) :
   ∃M, M.support ⊆ U ∧ (L.ZeroOffSupport→M.ZeroOffSupport) ∧
     (movieCondition a b).ConnectedBy (pullbackMovie L (uncurry g)) (pullbackMovie M (uncurry g)) ∧
      FramedSurface.GenericMovie (pullbackMovie M (uncurry g)) a b := by
 obtain ⟨k, i, p, r, e, h⟩ := cutoff l.1 u
 have a' : L.support ⊆ support k := (subset_inter (Subset.rfl) m).trans p
 obtain ⟨Θ, _, _, _, q, n⟩ := InterpolatesPolynomials.exists_polynomial_family Space Space 23
 let F : Θ×Space→Space := fun y => k y.2 • q y.2 y.1
 have c : ContDiff ℝ ∞ F := (i.comp contDiff_snd).smul
    (n.smooth.comp (f := fun z : Θ×Space => (z.2, z.1)) (contDiff_snd.prodMk contDiff_fst))
 have D : ∀ᶠ θ in 𝓝 (0 : Θ), SmoothInvertible (CurvePerturbation.perturb q k θ) :=
    SmoothInvertible.supported c (by simp [F]) e fun θ v d => by
       simp [F,show k v=0 from by_contra fun y=> d (subset_closure <| mem_support.mpr y)]
 let Z := perturbedMovie q k g L
 have reg (θ : Θ) (o : SmoothInvertible (CurvePerturbation.perturb q k θ)) :
     ∀t, RegularSlice Z θ t := by

   let s := fun t => L.pullback (CurvePerturbation.perturb q k t)
   have H : ∀x, FramedLocus.RegularAt (framedSurface ∘ s) θ x := fun _ =>
      (l.2 _).pullback (r := fun _ => 0) (Eventually.of_forall fun _ => contDiffAt_const)
       (l := CurvePerturbation.perturb q k) (Eventually.of_forall fun _ => (contDiff_snd.add c).contDiffAt)
       (o.surjective_fderiv _)
   refine regularSlice_pullbackMovie H (UpperCompactAt.of_local_bound ?_ fun x => (H x).away) d
   refine ⟨_, l.1.union e, Eventually.of_forall fun z x y => ?_⟩
   by_cases b : k x = 0
   · change x + k x • q x z ∈ L.support at y
     exact Or.inl (by simpa [b] using y)
   exact .inr (subset_closure (mem_support.mpr b))

 have eqr : L.pullback (CurvePerturbation.perturb q k 0) = L := by
   simp only [show CurvePerturbation.perturb q k 0 =
       id from funext fun x => by simp [CurvePerturbation.perturb]]
   refine congr (congrArg FramedCurve.mk rfl) (funext fun _ => ?_)
   simp
 have eq : Z 0 = pullbackMovie L (uncurry g) := congrArg (pullbackMovie · _) eqr
 have z : ∀ᶠ θ in 𝓝 (0 : Θ), RegularMovie Z θ a b := by
   have s : RegularMovie (fun _ : ℝ => Z 0) 0 a b := eq.symm ▸ v
   filter_upwards [D, (continuousAt_id.prodMk continuousAt_const).eventually
     ((reg _ D.self_of_nhds a).eventually_generic s.begin), (continuousAt_id.prodMk continuousAt_const).eventually
     ((reg _ D.self_of_nhds b).eventually_generic s.end_)] with θ p j k
   exact ⟨fun t _ => reg _ p t, s.span, j, k⟩

 have j :
     ∀ᶠ θ in 𝓝 (0 : Θ), (movieCondition a b).ConnectedBy (pullbackMovie L (uncurry g)) (Z θ) := by
   filter_upwards [UpperCompactAt.near_uniform (P := fun θ r => RegularMovie Z (r • θ) a b)
       isCompact_Icc fun r _ =>
    ((show ContinuousAt (fun y : Θ×ℝ => y.2 • y.1) (0, r) from by fun_prop)).eventually
       ((show r • (0 : Θ) = 0 from smul_zero _).symm ▸ z)] with θ h
   exact ⟨fun r => Z (r • θ), fun r i => RegularMovie.pull (r := fun r => r • θ) (h r i)
      (Eventually.of_forall fun _=>by fun_prop), by simpa,by simp⟩
 obtain ⟨θ, hot, o, pitch, via⟩ :=
   ((mem_closure_iff_frequently.mp ((bad_parameters_small L d i n).dense 0)).and_eventually
    (D.and (z.and j))).exists
 refine ⟨L.pullback (CurvePerturbation.perturb q k θ), ?_, fun x => x.etch _, via,
     FramedSurface.genericMovie pitch.span
     (fun t _ => projectableTime d l a' o (reg _ o t) (by_contra fun e => hot e)) pitch rfl⟩
 intro y h
 by_contra! e
 change y+k y • q y θ ∈ L.support at h
 have t : k y = 0 := by_contra fun i => e (r (mem_support.mpr i))
 rw [t, zero_smul, add_zero] at h
 exact e (m h)

end CurvePerturbation

end

end OAI.Geometry.Skein.Projection
