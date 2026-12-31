module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Scope.Dusk
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Scope

/-!
# The demodulated action

Apply the sweeping nonstationarity test to individual samples.
There are two key simplifications:

* For the arc kernel, by quietness the argument of the kernel
  (but **not** necessarily the kernel itself) can be frozen up to
  rapid error.
* By vertical testing at the sample itself we only need continuity
  and vertical bounds on the kernel, even across remote time.

After demodulation we can integrate in compactified time and still
have rapid decay.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

open Set Filter Topology SmoothBranching.Ultra Cal SmoothBranching.Geometry SmoothBranching.Bichar Branching.Frame SmoothBranching.Ultra.Frame SmoothBranching.Frame Branching.Stab.Port.Bell SmoothBranching.Stab.Port.Bell Branching.EAlg SmoothBranching.EAlg SmoothBranching.Stab.Port.Beat SmoothBranching.Generic SmoothBranching.Distr MeasureTheory
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open scoped ContDiff

variable {θ : Turf} {e : Env} {n : ℕ} {b : Scope e n}

attribute [local instance] sky_haar

structure Spots (z : Sky) (ψ : V 4 → ℝ) (a : Hy (Sky → ℂ)) : Prop where
  sm : Sm ψ z.1
  halo : HaloTest a z

namespace Spots

variable {z : Sky} {ψ : V 4 → ℝ} {a : Hy (Sky → ℂ)}
variable (t : Spots z ψ a)
include t

lemma spark : Spark (stipple ψ a) z := fun _ e =>
  t.halo.near_of_mem (e.mono fun m => subset_tsupport _ (left_ne_zero_of_mul m))

lemma continuous : Ev (Continuous (stipple ψ a)) := by
  have s := t.halo.ev_on (p := fun y => ContDiffAt ℝ ∞ ψ y.1)
    (fun _ n => n.fst.ev t.sm)
  filter_upwards [t.halo.ev_test,s] with _ m g
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ tsupport a
  · refine m.cd.continuous.continuousAt.mul ?_
    simp only [osc_wave]
    exact (wave_cd _ ((g x hx).comp x contDiffAt_fst).neg).continuousAt
  · exact (continuousAt_const (y := 0)).congr
      ((notMem_tsupport_iff_eventuallyEq.mp hx).mono fun y e => by rw [stipple,e]; simp)

lemma compact : Ev (HasCompactSupport (stipple ψ a)) :=
  t.halo.ev_test.mono fun m => m.compact.mul_right

lemma bound (y : Hy Sky) : ‖stipple ψ a y‖ ≲ 1 := by
  simp only [stipple,osc_wave,norm_mul,norm_wave,mul_one]
  simpa only [jnorm_zero] using t.halo.bound y 0

lemma evOn {p : Hy (Sky → Prop)} (h : ∀ y : Hy Sky, Near (𝓝 z) y → Ev (p y)) :
    Ev (∀ y ∈ tsupport (stipple ψ a), p y) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun m => h _ (t.spark.near m)

end Spots

abbrev haloCont (z : Sky) (A : Hy (Sky → ℝ)) :=
  ∀ y : Hy Sky, Near (𝓝 z) y → Ev (ContinuousAt A y)

lemma weight_int {q : Sky → ℂ} (c : Continuous q) (k : HasCompactSupport q)
    {A : Sky → ℝ} (h : ∀ y ∈ tsupport q, ContinuousAt A y) :
    Integrable (fun y => A y • q y) := by
  refine Continuous.integrable_of_hasCompactSupport ?_ (k.smul_left (f := A))
  rw [continuous_iff_continuousAt]
  intro x
  by_cases m : x ∈ tsupport q
  · exact (h _ m).smul c.continuousAt
  exact (continuousAt_const (y := 0)).congr
    ((notMem_tsupport_iff_eventuallyEq.mp m).mono fun y e => by simp [e])

namespace Spots

variable {z : Sky} {ψ : V 4 → ℝ} {a : Hy (Sky → ℂ)}
variable (t : Spots z ψ a)
include t
variable {A B : Hy (Sky → ℝ)}

lemma integrable (h : haloCont z A) :
    Ev (Integrable (fun y => A y • stipple ψ a y)) := by
  filter_upwards [t.continuous,t.compact,t.evOn h] with _ c b using weight_int c b

lemma replace (h : haloCont z A) (g : haloCont z B)
    (gap : ∀ y : Hy Sky, Near (𝓝 z) y → A y - B y ≺[poly] 1)
    (b : Rapid sunspot (tapout ψ a B)) :
    Rapid sunspot (tapout ψ a A) := by
  have d : Rapid sunspot (∫ y, (A y - B y) • stipple ψ a y) := by
    obtain ⟨s,c,n⟩ := exists_compact_mem_nhds z
    refine flash_int c.measure_lt_top ((t.spark.supp n).mono fun e y m =>
      e (show stipple ψ a y ≠ 0 from fun h => m (by simp [h]))) ?_
    intro y
    by_cases m : Ev (stipple ψ a y ≠ 0)
    · change ‖_‖ ≺[poly] 1
      simp only [norm_smul]
      ugrow [gap y (t.spark y m),t.bound y]
    · exact .of_eq ((ev_not.mpr m).mono fun e => by rw [not_ne_iff.mp e,smul_zero]) Rapid.zero
  refine Rapid.of_eq ?_ (d.add b)
  filter_upwards [t.integrable h,t.integrable g] with _ i j
  simp only [sub_smul,integral_sub i j,tapout,sub_add_cancel]

end Spots

lemma weight_cut (q : Sky → ℂ) (A : Sky → ℝ) :
    (∫ y, A y • q y) = ∫ y in tsupport q, A y • q y :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x m => by
    have : q x = 0 := by_contra fun e => m (subset_tsupport q e)
    rw [this,smul_zero])).symm

lemma weight_avg {q : Sky → ℂ} (c : Continuous q) (k : HasCompactSupport q)
    {A B : Sky → ℝ} {F : ℝ → Sky → ℝ}
    (ca : ∀ y ∈ tsupport q, ContinuousAt A y)
    (cb : ∀ y ∈ tsupport q, ContinuousAt B y)
    (cf : ∀ y ∈ tsupport q, ∀ d ∈ unitSeg, ContinuousAt (Function.uncurry F) (d,y))
    (eq : ∀ y ∈ tsupport q, A y = -B y - ∫ d in unitSeg, F d y) :
    (∫ y, A y • q y) = -(∫ y, B y • q y) - ∫ d in unitSeg, ∫ y, F d y • q y := by
  simp_rw [weight_cut]
  rw [sub_eq_add_neg,eq_neg_add_iff_add_eq,
    ← integral_add (weight_int c k cb).integrableOn (weight_int c k ca).integrableOn,
    integral_integral_swap, ← integral_neg]
  · refine setIntegral_congr_fun k.measurableSet fun y m => ?_
    rw [integral_smul_const,eq y m,sub_smul,neg_smul]
    abel
  · rw [Measure.prod_restrict]
    exact ContinuousOn.integrableOn_compact (isCompact_Icc.prod k) fun x m =>
      ((cf _ m.2 _ m.1).smul (c.comp continuous_snd).continuousAt).continuousWithinAt

lemma unit_flash {f : Hy (ℝ → ℂ)}
    (h : ∀ d : Hy ℝ, Ev (d ∈ unitSeg) → Rapid sunspot (f d)) :
    Rapid sunspot (∫ d in unitSeg, f d) := by
  simp only [← integral_indicator (show MeasurableSet unitSeg from measurableSet_Icc)]
  refine flash_int (s := unitSeg) isCompact_Icc.measure_lt_top
    (.of_forall (fun e => by_contra fun n => e (indicator_of_notMem n _))) fun d => ?_
  by_cases m : Ev (d ∈ unitSeg)
  · exact .of_eq (m.mono fun y => indicator_of_mem y _) (h d m)
  · exact .of_eq ((ev_not.mpr m).mono fun y => indicator_of_notMem y _) Rapid.zero

namespace Spots

variable {z : Sky} {ψ : V 4 → ℝ} {a : Hy (Sky → ℂ)}
variable (t : Spots z ψ a)
include t

lemma average {A B : Hy (Sky → ℝ)} {F : Hy (ℝ → Sky → ℝ)}
    (ca : haloCont z A) (cb : haloCont z B)
    (cf : ∀ (y : Hy Sky), Near (𝓝 z) y → ∀ d : Hy ℝ, Ev (d ∈ unitSeg) →
      Ev (ContinuousAt (Function.uncurry F) (d,y)))
    (eq : Ev (∀ y, A y = -B y - ∫ d in unitSeg, F d y))
    (mb : Rapid sunspot (tapout ψ a B))
    (mf : ∀ d : Hy ℝ, Ev (d ∈ unitSeg) → Rapid sunspot (tapout ψ a (F d))) :
    Rapid sunspot (tapout ψ a A) := by
  refine .of_eq ?_ (mb.neg.add (unit_flash (f := fun d => tapout ψ a (F d)) mf).neg)
  have c := t.evOn (p := fun y => ∀ d ∈ unitSeg, ContinuousAt (Function.uncurry F) (d,y))
    (fun y n => ev_forall.mpr (fun d => ev_imp.mpr (cf y n d)))
  filter_upwards [t.continuous,t.compact,t.evOn ca,t.evOn cb,c,eq]
    with _ t k a b c e
  rw [← sub_eq_add_neg]
  exact weight_avg t k a b c (fun y _ => e y)

end Spots

section
variable (b) (f : Film e.θ) (T r : ℝ)

def listen (w : Arg × Sky) := f.total b.dimRate T (w.1,flow b.g r w.2)

def edgeNote (q : Arg) (y : Sky) := f.noise (q,flow b.g r y)

def stride (T r : ℝ) (y : Sky) := tick T (y.t+r)

def arcNote (q : Arg) (d : ℝ) (y : Sky) :=
  stride T r y * f.sample b.dimRate T (q,flow b.g r y) (stride T r y * d)

def edgeLocal (q : Arg) (y : Sky) :=
  f.noise (q,b.endpoint (y.t+r,y.phase))

def arcLocal (q : Arg) (d : ℝ) (y : Sky) :=
  stride T r y * f.kernel b.dimRate T (stride T r y * d,q,y.phase)

lemma listen_eq (q y) :
    b.listen f T r (q,y) = -b.edgeNote f r q y - ∫ d in unitSeg, b.arcNote f T r q d y := by
  simp only [unitSeg,arcNote,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_const_mul]
  rw [← smul_eq_mul,intervalIntegral.smul_integral_comp_mul_left,mul_zero,mul_one]
  rfl
end

variable [SiteCore] [Tracks] [Cusp.Engine]

lemma Canvas.stride_cd {T r : ℝ} {z} (h : Canvas b T r z) :
    ContDiffAt ℝ ∞ (stride T r) z :=
  (via (cd_t.add contDiffAt_const) (cd_tick h.cut_lt) :)

lemma Ripe.tc_listen {T r z} {f : Hy (Film e.θ)} {v} (h : Ripe b v T f)
    (s : Canvas b T r z) :
    TC five (b.listen f T r) (b.listen (b.still v) T r) (0,z) :=
  ((tc (x := ((0:Arg),z)) (contDiffAt_fst.prodMk (via contDiffAt_snd s.cut_cd))).andThen
    (h.tc_total s.cut s.cut_lt) :)

namespace Evening
open SmoothBranching.Extensions SmoothBranching.Ultra.Extensions

variable {v : V n} {T r : ℝ} {z : Sky} {f : Hy (Film e.θ)} {q : Hy Arg}
    (h : Evening b v T r z f q.1) (nq : Near (𝓝 0) q)
include h nq

lemma listen_cont : haloCont z (fun y => b.listen f T r (q,y)) := by
  have i := ((tendsCAt_const nq.tendsto).prodMk contDiffAt_id.tendsCAt).andThen
    (h.tc_listen h.screen)
  exact fun _ n => (i.ev_contDiffAt n (by decide)).mono fun d => d.continuousAt

lemma edge_cont : haloCont z (b.edgeNote f r q) := by
  have i := ((tendsCAt_const nq.tendsto).prodMk (tc h.screen.cut_cd)).andThen
    (h.tc_noise h.screen.cut_lt)
  exact fun _ n => (i.ev_contDiffAt n (by decide)).mono fun d => d.continuousAt

lemma edge_vert :
    Vert (b.edgeLocal f r q) (b.slide T r 1 z) := by
  intro y n
  let x := b.slide T r 1 z
  have nt := (n.map cd_t.continuousAt).add (.const r)
  have i : TC ∞ (fun t => (y.1,t)) (fun t => (x.1,t)) x.2 :=
    (tendsCAt_const n.fst.tendsto).prodMk contDiffAt_id.tendsCAt
  have fin := ((tendsCAt_const nt.tendsto).prodMk
    (i.andThen Sky.cd_phase.contDiffAt.tendsCAt)).andThen (h.screen.end_cd _).tendsCAt
  have s := (h.s _).near (nq.fst.prodMk nt)
  have w := (h.w h.screen.cut_lt).near (nq.fst.prodMk nt)
  have k := (tendsCAt_const s.tendsto).prodMk ((tendsCAt_const w.tendsto).prodMk fin)
  exact tc_all ((tendsCAt_const nq.snd.tendsto).mul (k.andThen
    (knock_cd (h.pod.hut.slot_ok _)).tendsCAt)) n.snd

lemma arc_cont (y : Hy Sky) (ny : Near (𝓝 z) y) (d : Hy ℝ) (md : Ev (d ∈ unitSeg)) :
    Ev (ContinuousAt (Function.uncurry (b.arcNote f T r q)) (d,y)) := by
  obtain ⟨c,mc,nd⟩ := isCompact_Icc.exists_near md
  have i := tc (k := five) (x := (c,z)) contDiffAt_id
  have j := i.snd.andThen (tc h.screen.stride_cd)
  have a := ((tendsCAt_const nq.tendsto).prodMk (i.snd.andThen (tc h.screen.cut_cd))).prodMk
    (j.mul i.fst)
  have g := j.mul (a.andThen (h.tc_sample h.screen.cut h.screen.cut_lt
    (moment_mem h.screen.cut_lt mc)))
  exact (g.ev_contDiffAt (nd.prodMk ny) (by decide)).mono fun e => e.continuousAt

section
variable {c : ℝ} (mc : c ∈ unitSeg) {d : Hy ℝ} (nd : Near (𝓝 c) d)
include mc nd

lemma arc_vert : Vert (b.arcLocal f T r q d) (b.slide T r c z) := by
  intro y ny
  have ns : Near (𝓝 (stride T r z)) (stride T r y) :=
    (((ny.map cd_t.continuousAt).add (.const r)).map
      (cd_tick (k := ∞) h.screen.cut_lt).continuousAt :)
  have np := ny.map (Sky.cd_phase : ContDiff ℝ ∞ _).continuous.continuousAt
  rw [slide_phase] at np
  have v := h.vert h.screen.recv h.screen.lt (h.screen.mem mc)
    ((ns.mul nd).prodMk (nq.prodMk np))
  exact ((AllJetAt.const (Budget.bound_base.mpr (real_cost ns.norm))).mul v).mono (by ugrow [])

lemma local_cont : haloCont z (b.arcLocal f T r q d ∘ b.slide T r d) := by
  have sl := ((tendsCAt_const nd.tendsto).prodMk contDiffAt_id.tendsCAt).andThen
    (tc (k := order) (h.screen.slide_cd mc))
  have j := tc (k := order) h.screen.stride_cd
  have g := h.tcKernel h.screen.recv h.screen.lt (h.screen.mem mc)
  rw [← slide_phase] at g
  have m := ((j.mul (tendsCAt_const nd.tendsto)).prodMk ((tendsCAt_const nq.tendsto).prodMk
    (sl.andThen (tc Sky.cd_phase.contDiffAt)))).andThen g
  exact fun _ n => ((j.mul m).ev_contDiffAt n (by decide)).mono fun d => d.continuousAt

omit mc nd nq h [SiteCore] [Tracks] [Cusp.Engine] in
lemma rapid_amp {u w : Hy ℝ} (h : u ≲ 1) (g : ‖w‖ ≺[poly] 1) : u*w ≺[poly] 1 := by
  ugrow [h,g]

lemma arc_gap [InstantAPI] (md : Ev (d ∈ unitSeg)) (y : Hy Sky) (ny : Near (𝓝 z) y) :
    b.arcNote f T r q d y - b.arcLocal f T r q d (b.slide T r d y) ≺[poly] 1 := by
  have ns := ny.map h.screen.stride_cd.continuousAt
  have nu : Near (𝓝 (moment T r c z.t)) (moment T r d y.t) := ns.mul nd
  have nl := (ny.prodMk nu).map (h.screen.arc.path (h.screen.mem mc)).continuousAt
  have e := h.walk_err ny (((ny.ev h.screen.localize).and md).mono fun s =>
    moment_mem s.1.cut_lt s.2)
  have i := h.tcKernel h.screen.recv h.screen.lt (h.screen.mem mc)
  have g := tc_gap (i.of_le (by decide)) (nu.prodMk (nq.prodMk nl))
    (((Doublet.same nu).pair ((Doublet.same nq).pair ⟨nl,e⟩)).gap)
  simp only [arcNote,arcLocal,slide_phase,stride,slide_t, ← mul_sub]
  exact rapid_amp (real_cost ns) g

end

variable [ZoomAPI] {ψ : V 4 → ℝ} (sweep : b.Sweeps ψ z r)
    {a : Hy (Sky → ℂ)} (t : Spots z ψ a)
include sweep t

lemma edge_flash : Rapid sunspot (tapout ψ a (b.edgeNote f r q)) := by
  have m : 1 ∈ unitSeg := right_mem_Icc.mpr zero_le_one
  refine Rapid.of_eq ?_ (h.screen.vert_slide m (.const _) t.halo (.of_forall m)
    sweep (h.edge_vert nq))
  refine (t.evOn (fun _ n => n.ev h.screen.localize)).mono fun s =>
    integral_congr_ae (.of_forall (fun y => ?_))
  by_cases e : stipple ψ a y = 0
  · simp [e]
  simp only [Function.comp_apply,edgeLocal,edgeNote,slide_t,(s y (subset_tsupport _ e)).cut_recover]

variable [InstantAPI]

lemma arc_flash (d : Hy ℝ) (md : Ev (d ∈ unitSeg)) :
    Rapid sunspot (tapout ψ a (b.arcNote f T r q d)) := by
  obtain ⟨c,mc,nd⟩ := isCompact_Icc.exists_near md
  refine t.replace ?_ (h.local_cont nq mc nd) (h.arc_gap nq mc nd md)
    (h.screen.vert_slide mc nd t.halo md sweep (h.arc_vert nq mc nd))
  exact fun y n => (h.arc_cont nq y n d md).mono fun e =>
    e.comp (continuousAt_const.prodMk_nhds continuousAt_id)

theorem listen_flash :
    Rapid sunspot (tapout ψ a (fun y => b.listen f T r (q,y))) :=
  t.average (h.listen_cont nq) (h.edge_cont nq) (h.arc_cont nq)
    (.of_forall (b.listen_eq f T r q)) (h.edge_flash nq sweep t) (h.arc_flash nq sweep t)

end Evening

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Scope
