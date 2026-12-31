module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabAlmanacBenchLAS
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Wiring.WiringAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.ClipAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegNonlinear
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Micro.PhysicalAPI
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ultra.GBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSignatureTopology
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

open scoped Names

open_stabilization_methods

/-!
# Building the wave regularity conditions for machines

Proofs of `LabelAPI` and `BenchLAS`, and shared ingredients for other
regularity verifications. This supports the wave estimates used in the
stabilization argument of the calibration proof: checking the hypotheses
about the coefficients and their dependence on the field and settings.
See Ha, in particular for reduced operator conventions including the
feedback and clipping.

* `Matter`, `Bell`: verifying the conditions in the wave theory
  (including high joint regularity for renewal theory; in addition a
  possibly much higher spatial order; also delay channel regularity).
* `Crate`, `Goods`, `Stored`: coefficient estimates from settings and
  field hypotheses. Cube estimates, including for the large budgets
  needed in the presence of lasers.
* From these we also derive continuity (via a one-dimensional box),
  periodicity, etc., and verify all provisions of Label.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.FilterAll
open SmoothBranching

open Set Branching.Ha SmoothBranching.Ha Branching.EAlg SmoothBranching.EAlg Branching.WJ SmoothBranching.WJ Branching.Micro SmoothBranching.Micro Branching.Ground SmoothBranching.Ground Branching.Ultra SmoothBranching.Ultra
open scoped ENat ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

set_option synthInstance.maxSize 2048

open scoped FastGround

namespace Ha.Bench

/-! ## Verifying all estimates with one cost

We use unlimited constants (even relative to the budget in question),
so it's easy to verify all the requirements with a common cost. In the
end we can select a cost limited by the budget by underspill.
-/

structure Huge (b : Budget) (c : Hy ℝ) : Prop where
  pos : Ev (0 < c)
  big : 1 ≺[b] c

variable {b : Budget} {c : Hy ℝ}

theorem Huge.upper (hc : Huge b c) {s : Hy ℝ} (hs : s ≲[b] 1) : Ev (s ≤ c) := by
  have h : s ≺[b] c := fun g => hc.big (g.trans hs)
  exact filter_all _i => (le_abs_self _).trans
    ((¡(h.strict.lt)).le.trans_eq (abs_of_pos ¡(hc.pos)))

theorem Huge.gauge {E : Type} [AddCommGroup E] [Module ℝ E] {g : Hy (Gauge E)}
    {u : Hy E} (hc : Huge b c) (hv : EvValid g) (hu : u ≲g[b, g] 1) :
    Ev (g u c) :=
  let ⟨_, he, h⟩ := hu
  filter_all _i => (¡hv).mono ¡he ¡(hc.upper h)

/-! ## Coefficients -/

variable {I : Type} [Fintype I]

/-- Uniform coefficient bounds for a machine. -/
structure Matter (b : Budget) (l : Hy (Machine I)) : Prop where
  iso : l.lc ≲g[b, Iso 200010 univ] 1
  per : Ev (l.lc.Per univ)
  hyp : ∃ M : Hy ℝ, M ≲[b] 1 ∧ Ev (∀ t, (l.w t).Hyp M)

def includeComplex : LC I ℝ →L[ℝ] WCVal 3 I :=
  LinearMap.toContinuousLinearMap
    { toFun := LC.toComplex
      map_add' := fun _ _ =>
        Prod.ext rfl (Prod.ext (funext fun _ => Matrix.ext fun _ _ => Complex.ofReal_add ..)
          (Matrix.ext fun _ _ => Complex.ofReal_add ..))
      map_smul' := by
        intro a l
        refine Prod.ext rfl ?_
        apply Prod.ext
        · exact funext fun _ => Matrix.ext fun _ _ => Complex.ofReal_mul ..
        · exact Matrix.ext fun _ _ => Complex.ofReal_mul .. }

variable {l : Hy (Machine I)} {r : ℝ} {T : Hy (Set ℝ)}

theorem Matter.iso_w (h : Matter b l) : l.w ≲g[b, Iso 200010 univ] 1 :=
  h.iso.iso_clm includeComplex

theorem ws_w (h : l.lc ≲g[b, WS r 0 T] 1) : l.w ≲g[b, WS r 0 T] 1 :=
  h.ws_clm includeComplex

theorem Matter.per_w (h : Matter b l) : Ev (Per l.w univ) :=
  h.per.mono fun g t ht x n => congrArg LC.toComplex (g t ht x n)

private theorem joint {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u : Hy (Ground E)} (h : u ≲g[b, Iso 200010 univ] 1) {k : ℕ}
    (hk : k + 1 ≤ 200010) : Ev (u.Class k univ) :=
  let ⟨_, h, _⟩ := h
  h.mono fun g => Iso_class (Iso_of_le g hk) isOpen_univ

theorem Matter.region (h : Matter b l) : Ev (WC.Region univ 200000 l.w) :=
  let ⟨_, _, hh⟩ := h.hyp
  filter_all _i => ⟨isOpen_univ, isPreconnected_univ,
    fun {_} ht => (¡(joint h.iso_w (k := 200000) (by decide))) _ ht,
    fun {_} ht => (¡(h.per_w)) _ ht, fun {_} _ => ⟨_, (¡hh) _⟩⟩

theorem Matter.limited (h : Matter b l) : WC.Limited b T 200000 l.w where
  jet _ _ :=
    let ⟨_, hi, hs⟩ := h.iso_w
    JetAt.of_bound hs (hi.mono fun g =>
      let g' := Iso_of_le g (by decide : 200000 + 1 ≤ 200010)
      ⟨Iso_class g' isOpen_univ _ (mem_univ _) _, Iso_jnorm g' isOpen_univ (mem_univ _)⟩)
  hyp _ :=
    let ⟨_, hs, hh⟩ := h.hyp
    ⟨_, hs, hh.mono fun g => g _⟩

private theorem through {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Ground E} {k : ℕ} (h : u.Class k univ) (x) (T : Set ℝ) :
    ContinuousOn (fun t => u t x) T :=
  fun _ _ => (h.time (mem_univ _) x).continuousAt.continuousWithinAt

theorem Matter.path (h : Matter b l) (hc : Huge b c) (hw : l.lc ≲g[b, WS r 0 T] 1) :
    Ev (WC.PathReg T r c l.w) := by
  obtain ⟨_, hs, hh⟩ := h.hyp
  have hj := joint h.iso_w (k := 0) (by decide)

  have hu := hc.gauge (g := WS r 0 T) (.of_forall WS_valid) (ws_w hw)
  exact filter_all _i => ⟨fun t _ => ((¡hh) t).mono ¡(hc.upper hs),
    fun _ ht => WS_apply ¡hu ht, fun x => through ¡hj x _⟩

theorem Matter.cake [RegAPI] (h : Matter b l) (hr : r ≤ 200000) :
    l.lc ≲g[b, Cake r] 1 :=
  h.iso.iso_cake h.per le_rfl (by push_cast; linarith only [hr])

theorem Matter.principal [RegAPI] (h : Matter b l) (hc : Huge b c) :
    Ev (WC.PrincipalReg T Machine.threshold c l.w) := by
  have path := h.path hc (h.cake (by norm_num [Machine.threshold] :
    Machine.threshold ≤ 200000)).cake_ws
  have hj := joint h.iso_w (k := 2) (by decide)
  have hd : dt l.w ≲g[b, WS Machine.threshold 0 univ] 1 := by
    obtain ⟨_, hi, hs⟩ := h.iso_w
    obtain ⟨C, _, hC⟩ := Iso_tri (E := WCVal 3 I) 50001
    have hm := (b.of_bound (.const C)).mul hs
    simp only [one_mul] at hm
    exact ⟨_, filter_all _i => WS_dt (Tri_ws
      (hC (Iso_of_le ¡hi (by decide)) ¡(h.per_w))
      (by norm_num [Machine.threshold]) (by decide)) ((¡hj).of_le (by decide)) .univ, hm⟩
  filter_upwards [path, hj, hc.gauge WS_valid.evValid hd] with i path hj hd
  have hdt : Class (dt l.w) 1 univ := hj.dt

  refine WC.PathC1.principalReg (w' := dt l.w)
    ⟨path.restrict (subset_univ _), fun _ _ => WS_apply hd (mem_univ _),
      fun x => through hdt x _, fun x t _ => ?_⟩
  exact ((hj.time (mem_univ t) x).differentiableAt (by decide)).hasDerivAt.hasDerivWithinAt

/-! ## Regularity assembly -/

/-- Configuration and timing requirements, besides compatibility `Fit`. -/
structure Settings (l : Machine I) (s : Shop) : Prop where
  choice : l.choice.Good
  stencil : ∀ cfg p, l.choice = .para cfg p →
    s.Accepts cfg.stencil ∧ s.Accepts p.stencil
  damp : ∃ P > 0, l.damp.Good P
  k : 0 ≤ l.k
  pad : l.k ≠ 0 → tsupport l.damp.pad ⊆ s.out ∧
    ∀ t, Disjoint (tsupport l.damp.pad) (s.inner t)
  schedule : l.delay.count ≠ 0 → 0 < l.delay.span ∧ ∃ pad > 0, l.delay.Timed pad

/-- Regularity of the delay channels. -/
structure Bell (b : Budget) (n : ℕ) (d : Hy (Delay I)) : Prop where
  count : Ev (d.count = n)
  sensor (i : ℕ) : i < n → d.sensor i ≲g[b, Cake 0] 1
  sender (i : ℕ) : i < n → d.sender i ≲g[b, Cake 0] 1

omit [Fintype I] in
theorem settings_layout {l : Machine I} {s : Shop} (h : l.Layout) : Settings l s where
  choice := by rw [h.choice]; trivial
  stencil := by rw [h.choice]; exact fun _ _ e => by cases e
  damp := by rw [h.damp]; exact ⟨1, zero_lt_one, He.Damp.zero_good 1⟩
  k := h.k.ge
  pad hn := (hn h.k).elim
  schedule := h.schedule

variable {n : ℕ} {s : Hy Shop}

theorem Bell.regular_huge (h : Bell b n (I := I) l.delay) (hc : Huge b c)
    (hs : Ev (Settings l s)) (hf : Ev (l.Fit s))
    (hw : ∀ i : ℕ, i < n → l.delay.sender i ≲g[b, WS r 0 T] 1) :
    Ev (l.delay.Regular s r T c) := by
  have hr : Ev (∀ i ∈ Iio n, WS 0 0 T (l.delay.sensor i) c ∧
      ContinuousOn (l.delay.sensor i).uncurry {p | p 0 ∈ T} ∧
      s.force (r+1) T (l.delay.sender i) c) := by
    apply (finite_Iio _).eventually_all.mpr
    intro i hi
    have hu := h.sensor i hi
    have hv := h.sender i hi
    have hs0 := hc.gauge WS_valid.evValid hu.cake_ws
    have hs1 := joint hu.cake_iso (k := 0) (by decide)
    have hs2 := joint hv.cake_iso (k := 0) (by decide)
    have hs3 := hc.gauge (g := WS r 0 T) (.of_forall WS_valid) (hw i hi)
    filter_upwards [hf, h.count, hs0, hs1, hs2, hs3] with _idx hf hct hs0 hs1 hs2 hs3

    exact ⟨WS_mono hs0 (subset_univ _), (hs1.mono (subset_univ _)).contDiffOn.continuousOn,
      ⟨fun t _ => hf.sender i (by rw [hct]; exact hi) t,
        continuousOn_pi.mpr (fun x => through hs2 x _),
        by simpa only [add_sub_cancel_right] using hs3⟩⟩
  filter_upwards [hs, h.count, hr, hc.upper (b.of_bound (.const (n:ℝ)))] with idx hs hct hr hc
  rw [← hct] at hr hc
  exact ⟨hc, hs.schedule, fun i hi => (hr i hi).1, fun i hi => (hr i hi).2.1,
    fun i hi => (hr i hi).2.2⟩

theorem Matter.regular_huge [RegAPI] (h : Matter b l) (hd : Bell b n l.delay)
    (hs : Ev (Settings l s)) (hf : Ev (l.Fit s)) (hc : Huge b c)
    (hr : Machine.threshold ≤ r) (hw : l.lc ≲g[b, WS r 0 T] 1)
    (hsend : ∀ i : ℕ, i < n → l.delay.sender i ≲g[b, WS r 0 T] 1) :
    Ev (l.Regular s r T c) :=
  filter_all _idx => ⟨hr, ¡(h.path hc hw), ¡(h.principal hc (T := T)), (¡hf).shop,
    (¡hf).out.mono (subset_univ _), (¡hf).inner.mono (subset_univ _),
    (¡hs).choice, (¡hs).stencil, (¡hs).damp, (¡hs).k,
    fun hk => ⟨((¡hs).pad hk).1, fun t _ => ((¡hs).pad hk).2 t⟩,
    ¡(hd.regular_huge hc hs hf hsend)⟩

/-! ## The ordinary neighbor regime -/

theorem compact_field {E : Type} [TopologicalSpace E] {u : Ground E} {P : ℝ}
    (hc : Continuous u.uncurry) (hp : Per u univ)
    (ht : Function.Periodic u P) (hP : 0 < P) :
    IsCompact (range u.uncurry) := by
  let S := (txCLE 3) '' (Icc 0 (0+P) ×ˢ Metric.closedBall 0 (1/2))
  have e : range u.uncurry = u.uncurry '' S := by
    refine Subset.antisymm ?_ (image_subset_range ..)
    rintro _ ⟨z, rfl⟩
    obtain ⟨k, hk⟩ := exists_norm_add_grid_le (sp z)
    obtain ⟨m, hm⟩ := (existsUnique_add_zsmul_mem_Ico hP (z 0) 0).exists
    refine ⟨tx (z 0 + m • P) (sp z + grid k),
      ⟨(_, _), ⟨⟨hm.1, hm.2.le⟩, mem_closedBall_zero_iff.mpr hk⟩, rfl⟩, ?_⟩
    rw [Ground.uncurry_tx, ht.zsmul m, hp _ (mem_univ _)]
    rfl
  rw [e]
  exact ((isCompact_Icc.prod (isCompact_closedBall ..)).image (txCLE 3).continuous).image hc

private theorem thicken {K : Set (Mat 4 4)} (hk : IsCompact K)
    (hg : ∀ a ∈ K, GoodA a) :
    ∃ K', IsCompact K' ∧ (∀ a ∈ K', GoodA a) ∧
      ∃ δ > 0, ∀ a, GoodA a → ∀ b ∈ K, dist a b ≤ δ → a ∈ K' := by
  obtain ⟨δ, hd, h⟩ := hk.exists_cthickening_subset_open isOpen_lorentz
    (fun a ha _ => (hg a ha).1)
  have hc : IsClosed {a : Mat 4 4 | a 0 0 = -1} :=
    isClosed_eq (continuous_id.matrix_elem ..) continuous_const
  refine ⟨Metric.cthickening δ K ∩ _, hk.cthickening.inter_right (isClosed_isSymm.inter hc),
    fun _ ha => ⟨h ha.1 ha.2.1, ha.2.2⟩, δ, hd, ?_⟩
  exact fun a ha x hx hax => ⟨Metric.mem_cthickening_of_dist_le a x δ K hx hax,
    ha.1.isSymm, ha.2⟩

variable {l₀ : Machine I} {P : ℝ}

omit [Fintype I] in
def Pool (l : Hy (Machine I)) : Prop :=
  ∃ K, IsCompact K ∧ (∀ a ∈ K, GoodA a) ∧ Ev (∀ t x, (l.lc t x).a ∈ K)

theorem pool_close (h₀ : l₀.Established P r) (hl : Ev l.Layout)
    (h : l.lc - l₀.lc ≺₀g[Iso 0 univ] 1) : Pool l := by
  have hc := (Iso_class (k := 200009)
    (Cake_mem_iso h₀.lc).choose_spec isOpen_univ)
  have hk := compact_field
    (continuous_iff_continuousAt.mpr (fun _ => (hc.at (mem_univ _)).continuousAt))
    (Cake_mem_per h₀.lc) h₀.period.lc (zero_lt_one.trans_le h₀.one)
  obtain ⟨K, hk, hg, δ, hd, hk'⟩ := thicken (hk.image continuous_fst) (by
    rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    exact h₀.layout.good ..)
  refine ⟨K, hk, hg, ?_⟩
  have he := Iso_valid.evValid.little_one.mp h δ hd
  filter_upwards [hl, he] with _idx hlay he t x
  refine hk' _ (hlay.good t x) _ ⟨_, ⟨tx t x, Ground.uncurry_tx l₀.lc t x⟩, rfl⟩ ?_
  rw [dist_eq_norm_sub]
  refine (norm_fst_le (l.lc t x - l₀.lc t x)).trans ?_
  exact Iso_eval he (mem_univ _) x

theorem bell_similar (h₀ : l₀.Established P r) (h : l₀.Similar r l) :
    Bell .base l₀.delay.count l.delay :=
  have hr : 0 ≤ r := (show (0:ℝ) ≤ Machine.threshold by norm_num [Machine.threshold]).trans
    h₀.level
  ⟨h.count, fun i hi => (h.sensor_bound h₀ i hi).cake_of_le hr,
    fun i hi => (h.sender_bound h₀ i hi).cake_of_le hr⟩

theorem Pool.matter (h : Pool l) (hi : l.lc ≲g[b, Iso 200010 univ] 1)
    (hp : Ev (l.lc.Per univ)) :
    Matter b l :=
  let ⟨_, hk, hg, he⟩ := h
  let ⟨M, _, h⟩ := WC.compact_hyp hk hg
  ⟨hi, hp, M, b.of_bound (.const M), he.mono fun g t => h (g t)⟩

theorem matter_similar (h₀ : l₀.Established P r) (h : l₀.Similar r l) :
    Matter .base l :=
  (pool_close h₀ h.layout (h.lc.cake_iso.iso_of_le (by decide))).matter
    (h.lc_bound h₀).cake_iso (h.lc_bound h₀).cake_per

theorem established_region (h₀ : l₀.Established P r) :
    WC.Region univ 200000 l₀.w :=
  let ⟨_, hr⟩ := (matter_similar h₀ h₀.similar).region.exists
  hr

theorem afford {p : Hy (ℝ → Prop)} (h : ∀ c : Hy ℝ, Huge b c → Ev (p c)) :
    ∃ c : Hy ℝ, c ≲[b] 1 ∧ Ev (p c) :=
  let ⟨c, hb, h⟩ := He.threshold b p (fun c hp hb => h c ⟨hp, hb⟩)
  ⟨c, hb, h.mono fun g => g.2 _ le_rfl⟩

theorem afford_std {p : Hy (ℝ → Prop)} (h : ∀ c : Hy ℝ, Huge .base c → Ev (p c)) :
    ∃ c : ℝ, Ev (p c) :=
  let ⟨c, _, h⟩ := He.threshold_std p (fun c hp hb => h c ⟨hp, Budget.strict_base.mpr hb⟩)
  ⟨c, h.mono fun g => g _ le_rfl⟩

theorem regular_similar [RegAPI] (h : l₀.Similar r l) (h₀ : l₀.Established P r)
    (hf : Ev (l.Fit s)) :
    ∃ c : ℝ, Ev (l.Regular s r univ c) :=
  afford_std fun _ hc =>
    (matter_similar h₀ h).regular_huge (bell_similar h₀ h)
      (h.layout.mono fun g => settings_layout g) hf hc h₀.level (h.lc_bound h₀).cake_ws
      (fun i hi => (h.sender_bound h₀ i hi).cake_ws)

theorem bell_no (h : Ev l.NoDelay) : Bell b 0 l.delay :=
  ⟨h, fun i hi => (Nat.not_lt_zero i hi).elim, fun i hi => (Nat.not_lt_zero i hi).elim⟩

theorem Matter.regular_huge_no [RegAPI] (h : Matter b l) (hd : Ev l.NoDelay)
    (hs : Ev (Settings l s)) (hf : Ev (l.Fit s)) (hc : Huge b c)
    (hr : Machine.threshold ≤ r) (hw : l.lc ≲g[b, WS r 0 T] 1) :
    Ev (l.Regular s r T c) :=
  h.regular_huge (bell_no hd) hs hf hc hr hw (fun i hi => (Nat.not_lt_zero i hi).elim)

theorem ready_no [RegAPI] {l : Machine I} {s : Shop}
    (hl : l.Layout) (hd : l.NoDelay) (hf : l.Fit s) (hp : Pool l)
    (hr : Machine.threshold ≤ r) (hm : (Cake r).mem l.lc) :
    l.Ready s r univ :=
  have he := Cake_valid.bound_const hm
  have h : ∃ C : ℝ, Ev (l.Regular s r univ C) :=
    afford_std fun _ hc =>
      (hp.matter he.cake_iso he.cake_per).regular_huge_no (.of_forall hd)
        (.of_forall (settings_layout hl)) (.of_forall hf) hc hr he.cake_ws
  let ⟨_, hc⟩ := h
  (ev_const.mp hc).ready

theorem makeLoneBenchAPI [RegAPI] : LoneBenchAPI where
  lone_ready h hl hd hf hc hr hm := by
    obtain ⟨_, hk, hg, he⟩ := pool_close h hl hc
    exact filter_all _i => ready_no ¡hl ¡hd ¡hf ⟨_, hk, hg, .of_forall ¡he⟩ hr ¡hm

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Ha.Bench.makeLoneBenchAPI

/-! ## Close coefficients give Medium -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

omit [NormedSpace ℝ E] in
theorem iso_advance {R : Hy ℝ → Hy ℝ → Prop} {u : Hy (Ground E)} {a : Hy ℝ}
    (h : GBound R (Iso k univ) u a) (d : Hy ℝ) :
    GBound R (Iso k univ) (u.advance d) a := by
  refine h.map (Ev.of_forall fun _ hu => ?_)
  change Gauge.ofNorm.cube k {z : V 4 | z 0 ∈ univ} (advance d u).uncurry _
  rw [advance_uncurry]
  exact Gauge.cube_translate hu (fun _ _ => mem_univ _)

structure Crisp (u : Ground E) (v : Hy (Ground E)) : Prop where
  ref : (Iso 200010 univ).mem u
  close : v - u ≺₀g[Iso 200010 univ] 1

variable {u : Ground E} {v : Hy (Ground E)}

namespace Crisp

theorem bound (h : Crisp u v) : v ≲g[Iso 200010 univ] 1 :=
  (Iso_evValid.add h.close.bound (Iso_valid.bound_const h.ref)).congr
    (.of_forall (sub_add_cancel ..))

theorem clm {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : Crisp u v) (L : E →L[ℝ] F) :
    Crisp (fun t x => L (u t x)) (fun t x => L (v t x)) :=
  let ⟨_, hr⟩ := h.ref
  ⟨⟨_, Iso_clm hr L⟩,
    (h.close.iso_clm L).congr (.of_forall (funext fun _ => funext fun _ => map_sub L _ _))⟩

omit [NormedSpace ℝ E] in
theorem advance (h : Crisp u v) (hp : Function.Periodic u P) (m : Hy ℤ) :
    Crisp u (v.advance (m * P)) :=
  ⟨h.ref, (iso_advance h.close (m * P)).congr (.of_forall
    (funext fun t => congrArg (_ - ·) (hp.int_mul m t)))⟩

variable [CompleteSpace E]

theorem value (h : Crisp u v) (t : Hy ℝ) (x : Hy (V 3)) :
    ‖v t x - u t x‖ ≺ 1 := by
  obtain ⟨_, he, hb⟩ := h.close
  refine (Bound.of_le (.of_forall (norm_nonneg _)) ?_).trans_strict
    (little_one_iff.mp (Budget.little_base.mp hb))
  filter_upwards [he] with _ he
  change ‖(v - u) t x‖ ≤ _
  rw [← uncurry_tx (v - u) t x]
  exact (norm_le_jnorm 200009 ..).trans (Iso_jnorm he isOpen_univ (mem_univ _))

theorem derivative (h : Crisp u v) (z : Hy (V 4)) :
    ‖fderiv ℝ v.uncurry z - fderiv ℝ u.uncurry z‖ ≺ 1 := by
  have hu := Iso_class (k := 200009) h.ref.choose_spec isOpen_univ
  obtain ⟨_, he, hb⟩ := h.close
  refine (Bound.of_le (.of_forall (norm_nonneg _)) ?_).trans_strict
    (little_one_iff.mp (Budget.little_base.mp hb))
  filter_upwards [joint h.bound (k := 1) (by decide), he] with _ hv he
  rw [← fderiv_sub ((hv.at (mem_univ _)).differentiableAt (by decide))
    ((hu.at (mem_univ _)).differentiableAt (by decide))]
  exact (fderiv_le_jnorm (k := 200009) (by decide)).trans
    (Iso_jnorm he isOpen_univ (mem_univ _))

theorem tends (h : Crisp u v) :
    TendsCOn 200000 uf (fun i => (@v i).uncurry) u.uncurry univ := by
  exact h.close.iso_tendsCOn_sub (j := 200000) (by decide) h.ref

end Crisp
end

theorem Matter.advance (h : Matter b l) (d : Hy ℝ) :
    Matter b (l.advance d) :=
  let ⟨_, hb, hh⟩ := h.hyp
  ⟨iso_advance h.iso d, h.per.mono (fun g _ _ => g _ (mem_univ _)),
    _, hb, hh.mono fun g _ => g _⟩

theorem Matter.reg (h : Matter b l) : Ev (He.Regular P l.w) :=
  h.region.mono fun h => .of_region h (subset_univ _)

theorem Matter.medium (h : Matter b l) (hc : Crisp l₀.lc l.lc) :
    He.Medium b P l₀.w l.w :=
  have hw := hc.clm includeComplex
  have ha := hw.clm (ContinuousLinearMap.fst ..)
  have hb := (hw.clm (ContinuousLinearMap.snd ..)).clm (ContinuousLinearMap.fst ..)
  ⟨h.reg, h.limited, .inl fun t _ x =>
    ((ha.value t x).add (ha.derivative _)).add (hb.value t x)⟩

theorem makeBenchLAS : BenchLAS where
  shifted_medium h h₀ n :=
    ((matter_similar h₀ h).advance _).medium
      (Crisp.advance ⟨Cake_mem_iso h₀.lc, h.lc.cake_iso⟩ h₀.period.lc n)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Ha.Bench.makeBenchLAS

end Ha.Bench

local notation "G" => Ten ℝ

/- Same instance paths, but cached on some particular types here. -/

namespace AlmanacFast

@[reducible] scoped instance (priority := 1003) : NormedAddCommGroup (Reduced.Param) :=
  inferInstance
@[reducible] scoped instance (priority := 1003) : NormedSpace ℝ (Reduced.Param) :=
  inferInstance
scoped instance (priority := 1003) : FiniteDimensional ℝ (Reduced.Param) :=
  inferInstance

@[reducible] scoped instance (priority := 1003) : NormedAddCommGroup (Jet1 G) :=
  inferInstance
@[reducible] scoped instance (priority := 1003) : NormedSpace ℝ (Jet1 G) :=
  inferInstance
scoped instance (priority := 1003) : FiniteDimensional ℝ (Jet1 G) :=
  inferInstance

@[reducible] scoped instance (priority := 1003) : NormedAddCommGroup (Jet1 G →L[ℝ] Vec ℝ) :=
  inferInstance
@[reducible] scoped instance (priority := 1003) : NormedSpace ℝ (Jet1 G →L[ℝ] Vec ℝ) :=
  inferInstance
scoped instance (priority := 1003) : FiniteDimensional ℝ (Jet1 G →L[ℝ] Vec ℝ) :=
  inferInstance

@[reducible] scoped instance (priority := 1003) : NormedAddCommGroup (Reduced.Param →L[ℝ] G) :=
  inferInstance
@[reducible] scoped instance (priority := 1003) : NormedSpace ℝ (Reduced.Param →L[ℝ] G) :=
  inferInstance
scoped instance (priority := 1003) : FiniteDimensional ℝ (Reduced.Param →L[ℝ] G) :=
  inferInstance

end AlmanacFast

open scoped AlmanacFast

namespace Ha.Bench

open Ha.Wiring

/-- Box of scenes and fields for estimates. The wires and undifferentiated
fields have standard bounds, as do first-order jets at sensors; field derivatives
in general may be expensive. -/
structure Crate (b : Budget) (B : Hy Ultra.Box) (k l : ℕ) (base : Setup)
    (s : HC Scene) (u : HC (Ground G)) : Prop where
  levels : 250000 ≤ l ∧ l ≤ k
  mix₀ : Wiring.Mix .base B (k-1) base s
  iso : u ≲g[b, (Iso l univ).box B] 1
  per : Ev (B.At (u.Per univ))
  values : SafeValues B univ u
  sensors : ∃ R : Hy (Set (V 4)), Ev (B.At (s.sensors ⊆ R)) ∧ SafeValues B R u.j1

end Ha.Bench

/-! ## Some box conversions -/

namespace Ultra.GBound
open SmoothBranching.Ultra.GBound

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {R : Hy ℝ → Hy ℝ → Prop} {B : Hy Ultra.Box}
  {j k : ℕ} {u : HC (Ground E)} {T : Hy (Set ℝ)} {a : Hy ℝ} {r : ℝ}

theorem al_class [CompleteSpace E] (h : GBound R ((Iso k univ).box B) u a)
    (hle : j + 1 ≤ k) :
    Ev (B.At (u.Class j univ)) :=
  ev_at.mpr fun _ hs =>
    let ⟨_, hu, _⟩ := (h.vertex hs).iso_of_le hle
    hu.mono fun g => Iso_class g isOpen_univ

omit [NormedSpace ℝ E] in
theorem al_value {v : Hy (Ground E)} (h : v ≲g[Iso k univ] 1)
    (t : Hy ℝ) (x : Hy (V 3)) :
    ‖v t x‖ ≲ 1 :=
  let ⟨_, hu, ha⟩ := h
  (Bound.of_le (.of_forall (norm_nonneg _)) (hu.mono fun g => Iso_eval g (mem_univ _) _)).trans
    (Budget.bound_base.mp ha)

theorem al_safe (h : u ≲g[(Iso k univ).box B] 1) {X : Hy (Set (V 4))} :
    Wiring.SafeValues B X u :=
  fun _ hs _ _ => (h.vertex hs).al_value _ _

theorem al_ws {b : Budget} [hR : GRel R b] [FiniteDimensional ℝ E] [RegAPI]
    (h : GBound R ((Iso k T).box B) u a) (hp : Ev (B.At (u.Per T)))
    (hr : 0 ≤ r) (hk : r + j + 1 ≤ k) :
    GBound R ((WS r j T).box B) u a := by
  cases k with
  | zero => push_cast at hk; linarith only [hk, hr, Nat.cast_nonneg (α := ℝ) j]
  | succ n =>
    push_cast at hk
    have hj : (j:ℝ) ≤ n := by linarith only [hr, hk]
    exact (h.box_iso_tri hp).box_tri_ws (by linarith only [hk]) (by exact_mod_cast hj)

variable [RegAPI] [FiniteDimensional ℝ E] {b : Budget} [hrel : GRel R b]
include hrel

theorem al_j2x (h : GBound R ((WS (r+2) (j+1) T).box B) u a)
    (hc : Ev (B.At (u.Class 2 T))) (ht : Ev (Span T)) :
    GBound R ((WS r j T).box B) u.j2x a :=
  (h.box_ws_of_le le_rfl (Nat.le_succ _)).box_ws_j2x
    ((h.box_ws_of_le (show r+1 ≤ r+2 by linarith only) le_rfl).box_ws_dt
      (by filter_upwards [hc] with _ g _ hs using (g hs).of_le (by decide)) ht) hc

end Ultra.GBound

namespace Ha.Bench

open Ha.Wiring

variable {b : Budget} {B : Hy Ultra.Box} {base : Setup} {s : HC Scene} {k l j : ℕ}
  {T : Hy (Set ℝ)} {u : HC (Ground G)} {r : ℝ}

namespace Crate

variable (h : Crate b B k l base s u) (γ : ℕ)

include h

theorem mix : Wiring.Mix b B (k-1) base s :=
  { h.mix₀ with size := b.of_bound (.const _), score := h.mix₀.score.mono b.base_le }

theorem cd : Ev (B.At (u.Class 2 univ)) :=
  h.iso.al_class ((by decide : 2+1 ≤ 250000).trans h.levels.1)

theorem env_per : Ev (B.At (((clip γ).env s u).Per univ)) := by
  filter_upwards [h.mix₀.shape] with _ hs _ hi t _ using ((hs hi).env _ _).per t

/-! ## The feedback environment -/

section Feedback

variable [Wiring.API]

private theorem touch {R : Hy (Set (V 4))} : Touch b B R u 1 :=
  (touch_of_iso (h.iso.box_iso_of_le ((by decide : 1 ≤ 250000).trans h.levels.1))
    (h.iso.al_class ((by decide : 1+1 ≤ 250000).trans h.levels.1)) (.of_forall .univ)).mono
    (.of_forall (fun _ => trivial))

variable [ClipAPI]

private theorem ready :
    ∃ R : Hy (Set (V 4)), CReady (clip γ) B T s R u ∧ Ev (R ⊆ {z : V 4 | z 0 ∈ T}) := by
  obtain ⟨S, hs, hv⟩ := h.sensors
  let R : Hy (Set (V 4)) := S ∩ {z : V 4 | z 0 ∈ T}
  refine ⟨R, CReady.of_smooth (ClipAPI.C_cd _) ?_ h.mix₀.envBase_safe ?_,
    .of_forall (fun hz => hz.2)⟩
  · filter_upwards [hs] with _ hs _ hi _ hz using ⟨hs hi hz.1, hz.2⟩
  · exact fun _ hi _ hz => hv _ hi _ (hz.mono fun hz => hz.1)

theorem env : (clip γ).env s u ≲g[b, (Iso (k-1) univ).box B] 1 :=
  let ⟨_, hc, _⟩ := h.ready γ (T := univ)
  h.mix.env hc h.touch (.of_forall .univ)

theorem denv {v : HC (Ground G)} {a : Hy ℝ}
    (ht : Ev (Span T)) (hl : Ev (B.At (Listens s.setup.span T)))
    (hc : Ev (B.At (v.Class 1 T)))
    (hv : v ≲g[b, (Iso 1 T).box B] a) :
    (clip γ).denv s u v ≲g[b, (Iso (k-1) T).box B] a ∧
      Ev (B.At (((clip γ).denv s u v).Per T)) := by
  obtain ⟨_, hr, hs⟩ := h.ready γ (T := T)
  refine ⟨h.mix.denv hr h.touch ((touch_of_iso hv hc ht).mono hs) ?_, ?_⟩
  · have hz : Ev (∅ ⊆ B.axes) := .of_forall (by simp)
    exact filter_all _i => ⟨¡ht, (¡(ev_at.mp h.mix.keys ∅ hz)).span ▸ ¡(ev_at.mp hl ∅ hz)⟩
  · filter_upwards [h.mix.shape] with _ hs _ hi t _ using ((hs hi).denvξ _ _ _ _).per t

theorem env_finite (a : Hy (Finset ℕ)) (ha : Ev (a ⊆ B.axes)) :
    (clip γ).env (vertex a s) (vertex a u) ≲g[Iso (k-1) univ] 1 := by
  obtain ⟨_, ⟨hcov, K, hk, hkc, he⟩, _⟩ := h.ready γ (T := univ)
  refine (h.mix₀.vertex_const ha).env_point (.of_forall .univ)
    ⟨?_, K, hk, hkc, ?_⟩
  · filter_upwards [ev_at.mp h.cd a ha] with _ hc z _ using
      (hc.of_le (by decide : 1 ≤ 2)).at (mem_univ _)

  · filter_upwards [ev_at.mp hcov a ha, ev_at.mp he a ha] with _ hs hk z hz using hk z (hs hz)

end Feedback

theorem dim : ∃ m : ℕ, Ev (B.dim ≤ m) :=
  let ⟨_, hm⟩ := std_zero_iff.mp h.mix.dim
  ⟨_, hm.mono fun e => e.le⟩

theorem compact_field : BoxCompact B T u :=
  BoxCompact.of_bound (fun a ha t _ x =>
    (h.values a ha (tx t x) (.of_forall trivial)).congr
      (.of_forall (congrArg norm (uncurry_tx ..))) (.of_forall rfl))

variable [Wiring.API] [ClipAPI]

theorem compact :
    BoxCompact B T (fun t x => ((clip γ).env s u t x, u t x)) :=
  BoxCompact.prod (BoxCompact.of_bound (fun a ha t _ => (h.env_finite γ a ha).al_value t))
    h.compact_field

theorem principal :
    ∃ K, IsCompact K ∧ (∀ z ∈ K, GoodA z) ∧
      Ev (B.At (∀ t x, ((clip γ).lc s u t x).a ∈ K)) := by
  obtain ⟨_, hk, he⟩ := h.compact γ (T := univ)
  refine ⟨_, hk.image (ClipAPI.a_cd γ).continuous, ?_, ?_⟩
  · rintro _ ⟨_, _, rfl⟩; exact ClipAPI.good γ _
  · filter_upwards [he] with _ he _ ha t x using ⟨_, he ha t (mem_univ _) x, rfl⟩

/-! ## WS estimates -/

variable [RegAPI]

section Slab
variable (hr : 8 ≤ r) (hk : r + j + 2 ≤ k)
    (hu : u.j2x ≲g[b, (WS r j T).box B] 1)

include hr hk hu in
theorem ws_data :
    (clip γ).form.WSData b B r j T ((clip γ).env s u) u :=
  ⟨ClipAPI.regular γ, by linarith only [hr], h.dim,
    ((h.env γ).al_ws (h.env_per γ) (by linarith only [hr]) (by
      rw [Nat.cast_sub (by have := h.levels; omega), Nat.cast_one]
      linarith only [hk])).box_ws_mono (.of_forall (fun _ => trivial)), hu, h.compact γ⟩

omit h [Wiring.API] [RegAPI] in
private theorem radial_quad : RadialQuad (clip γ).C := by
  intro p q d
  refine ⟨(clip γ).C (p,q,0), fderiv ℝ (clip γ).C (p,q,0) (0,0,d), 0, fun r => ?_⟩
  rw [ClipAPI.C_affine, show ((0,0,r • d) : Reduced.Param × Jet1 G) =
    r • (0,0,d) by simp, map_smul, smul_zero, add_zero]

variable [MoserAPI]

include hr hk hu

theorem feed_ws :
    ((clip γ).duty s u).feed ≲g[b, (WS r j T).box B] 1 := by
  have hc₀ : BoxCompact B T s.envBase :=
    BoxCompact.of_bound (fun _ ha t _ => (h.mix₀.bounds.envBase.vertex ha).al_value t)
  obtain ⟨_, hc, he⟩ := hc₀.prod h.compact_field
  have hp : Ev (B.At (s.envBase.Per univ)) := by
    filter_upwards [h.mix.shape] with _ hs _ ha t _ using (hs ha).smooth.envBase.per t

  have hb : s.envBase ≲g[b, (WS r j T).box B] 1 :=
    (h.mix.bounds.envBase.al_ws hp (by linarith only [hr]) (by
      rw [Nat.cast_sub (by have := h.levels; omega), Nat.cast_one]
      linarith only [hk])).box_ws_mono (.of_forall (fun _ => trivial))
  obtain ⟨_, hd⟩ := h.dim
  exact ((hb.box_ws_prod (hu.box_ws_clm (ContinuousLinearMap.fst ..))).box_ws_comp_germ
    (by linarith only [hr]) hd
    ((radial_quad γ).germ (ClipAPI.C_cd γ) hc).fderiv he).box_ws_clm
      ((ContinuousLinearMap.compL ℝ (Jet1 G) (Reduced.Param × Jet1 G) (Vec ℝ)).flip
        (.inr ..))

end Slab
end Crate

/-- Coefficients and channel profiles in a given mixed regularity. -/
structure Goods (b : Budget) (B : Hy Ultra.Box) (s : HC Scene) (D : Hy Doctrine)
    (u : HC (Ground G)) (r : ℝ) (j : ℕ) (T : Hy (Set ℝ)) : Prop where
  lc : D.lc s u ≲g[b, (WS r j T).box B] 1
  feed : (D.duty s u).feed ≲g[b, (WS r j T).box B] 1
  recv : (D.duty s u).recv ≲g[b, (WS r j T).box B] 1
  sensor (i : Hy ℕ) : (D.delay s u).sensor i ≲g[b, (WS r j T).box B] 1
  sender (i : Hy ℕ) : (D.delay s u).sender i ≲g[b, (WS r j T).box B] 1

/-- Similar, through the range allowed by the input field regularity level. -/
def Stored (b : Budget) (B : Hy Ultra.Box) (s : HC Scene) (D : Hy Doctrine)
    (u : HC (Ground G)) (l : ℕ) : Prop :=
  ∀ (r : ℝ) (j : ℕ), 8 ≤ r → r + j + 5 ≤ l → Goods b B s D u r j univ

namespace Crate

variable [Wiring.API] [ClipAPI] [RegAPI] [MoserAPI]
  (h : Crate b B k l base s u) (γ : ℕ)

include h

theorem goods (hr : 8 ≤ r) (hk : r + j + 2 ≤ k)
    (hu : u.j2x ≲g[b, (WS r j T).box B] 1) :
    Goods b B s (clip γ) u r j T :=
  let hd := h.ws_data γ hr hk hu
  let hf := h.feed_ws γ hr hk hu
  have hk' : r + j + 1 ≤ ((k-1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by have := h.levels; omega), Nat.cast_one]
    linarith only [hk]
  ⟨hd.coeff, hf, hd.recv, h.mix.bounds.sensor_ws _ hf hr hk',
    h.mix.bounds.sender_ws _ hd.recv hr hk'⟩

theorem stored : Stored b B s (clip γ) u l := by
  intro r j hr hl
  have hk : (l:ℝ) ≤ k := by exact_mod_cast h.levels.2
  apply h.goods _ hr (by linarith only [hk, hl])
  exact (h.iso.al_ws (j := j+1) (r := r+2) h.per (by linarith only [hr])
    (by push_cast; linarith only [hl])).al_j2x h.cd (.of_forall .univ)

end Crate

/-! ## Isotropic and two-layer estimates -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : HC (Ground E)}

/-- Bounds on one profile from `Stored`. -/
def Through (b : Budget) (B : Hy Ultra.Box) (l : ℕ) (v : HC (Ground E)) : Prop :=
  ∀ (r : ℝ) (j : ℕ), 8 ≤ r → r + j + 5 ≤ l → v ≲g[b, (WS r j univ).box B] 1

variable [RegAPI] [FiniteDimensional ℝ E]

theorem Through.iso (h : Through b B l v) (hk : k + 20 ≤ l) :
    v ≲g[b, (Iso k univ).box B] 1 := by
  apply GBound.box_tri_iso
  refine GBound.box_tri_of_ws fun j hj => ?_
  have hjr : (j:ℝ) ≤ k := by exact_mod_cast hj
  have hkl : (k:ℝ) + 20 ≤ l := by exact_mod_cast hk
  exact (h (k + 8 - (j:ℝ)) j (by linarith only [hjr])
    (by linarith only [hkl])).box_ws_of_le (by linarith only) le_rfl

theorem Through.cake (h : Through b B l v) (hl : 250000 ≤ l)
    (hr : 8 ≤ r) (hk : r + 20 ≤ l) :
    v ≲g[b, (Cake r).box B] 1 := by
  simp only [Cake, Gauge.box_both]
  exact ((Iso_evValid.box B).both_iff (WS_evValid.box B)).mpr
    ⟨h.iso (by omega), h r 0 hr (by push_cast; linarith only [hk])⟩

theorem Through.basic (h : Through b B l v) (hl : 250000 ≤ l) :
    v ≲g[b, (Cake 200000).box B] 1 :=
  h.cake hl (by norm_num) (by norm_num; exact_mod_cast (by omega : 200020 ≤ l))

end

namespace Stored

variable {D : Hy Doctrine} (h : Stored b B s D u l)
include h

theorem lc : Through b B l (D.lc s u) :=
  fun _ _ hr hk => (h _ _ hr hk).lc

theorem feed : Through b B l ((D.duty s u).feed) :=
  fun _ _ hr hk => (h _ _ hr hk).feed

theorem recv : Through b B l ((D.duty s u).recv) :=
  fun _ _ hr hk => (h _ _ hr hk).recv

theorem sensor (i : Hy ℕ) : Through b B l ((D.delay s u).sensor i) :=
  fun _ _ hr hk => (h _ _ hr hk).sensor i

theorem sender (i : Hy ℕ) : Through b B l ((D.delay s u).sender i) :=
  fun _ _ hr hk => (h _ _ hr hk).sender i

end Stored

end Ha.Bench

namespace Ha.Bench

/-! ## Configuration checks -/

variable {s : Scene} {u : Ground G} {P : ℝ} {γ : ℕ} {m : ℕ∞}

theorem schedule_duty (h : Shape m s) (d : Duty) :
    0 < (d.delay s).span ∧ ∃ pad > 0, (d.delay s).Timed pad :=
  let ⟨_, hp, ht⟩ := h.timed
  ⟨h.span_pos, _, hp, d.delay_timed ht h.span_pos hp⟩

theorem layout_duty (h : Shape m s) (d : Duty) {l : Ground (LC SymIx ℝ)}
    (hg : ∀ t x, (l t x).good) :
    (d.machine s l).Layout :=
  ⟨rfl, rfl, rfl, hg, fun _ => schedule_duty h d⟩

theorem period_real {d : He.Damp} {a : ℝ}
    (hs : s.Periodic P) (hu : Function.Periodic u P)
    (hd : Function.Periodic d.pulse P) :
    (s.realMach γ d a u).Periodic P where
  lc := hs.lc _ hu
  pulse := hd
  delay := ⟨fun _ => ⟨s.setup.reps P, by push_cast; exact hs.setup.reps.symm⟩,
    fun _ _ => Duty.delay_sensor_periodic _ hs (hs.duty_feed _ hu) _,
    fun _ _ => Duty.delay_sender_periodic _ hs (hs.duty_recv _ hu) _⟩

theorem period_mach {d : He.Damp} {a : ℝ} {c : WaveChoice 3}
    (hs : s.Periodic P) (hu : Function.Periodic u P)
    (hd : Function.Periodic d.pulse P) :
    (s.mach γ d a c u).Periodic P where
  lc := hs.lc _ hu
  pulse := hd
  delay := ⟨fun g => (g rfl).elim,
    fun i hi => (Nat.not_lt_zero i hi).elim, fun i hi => (Nat.not_lt_zero i hi).elim⟩

theorem raw_eq [ClipAPI] (s : Scene) (γ : ℕ) (d : He.Damp) (a : ℝ) (u v : Ground G) :
    (s.realMach γ d a u).raw v = (clip γ).deval s u v + d.op a v := by
  funext t x
  simp only [Machine.raw, Scene.realMach, Pi.add_apply, WaveChoice.op_actual]
  rw [Doctrine.deval_split _ ((ClipAPI.regular γ).smooth _), add_right_comm]

theorem quiet_sender (d : Duty) {c : Shop} {i : ℕ}
    (hgood : c.Good)
    (hquiet : ∀ z ∈ s.senders, sp z ∉ c.inner (z 0))
    (hp : ((d.delay s).sender i).Per univ) (t : ℝ) :
    c.Safe t ((d.delay s).sender i t) := by
  obtain ⟨_, hi⟩ := hgood.inner t
  intro x hx
  obtain ⟨n, hn⟩ := exists_norm_add_grid_le x
  rw [← hp _ (mem_univ _) x n, ← uncurry_tx ((d.delay s).sender i)]
  by_contra h
  refine hquiet _ (d.delay_sender_subset s i ⟨subset_tsupport _ h, ?_⟩) ?_
  · show sp _ ∈ cube
    rw [sp_tx]
    exact mem_closedBall_zero_iff.mpr hn
  · rw [tx_zero, sp_tx]

    exact (hi.torOpen.shift ..).mpr hx

/-! ## Infinitesimal edges for convergence arguments

For finite collections of nearby field pairs, we use a 1-box with a common
infinitesimal width chosen large enough that each pair passes a box test.
-/

namespace Edge

open Filter

structure Step where
  width : Hy ℝ
  tiny : width ≺₀[Budget.base] 1
  nz : Ev (width ≠ 0)

instance : Preorder Step where
  le a b := a.width ≲[Budget.base] b.width
  le_refl _ := .rfl
  le_trans _ _ _ := Budget.Bound.trans

instance : Nonempty Step :=
  let ⟨_, ht, hp⟩ := Budget.base.exists_eps
  ⟨_, ht.little, hp.mono fun h => h.ne'⟩

instance : Std.Total (α := Step) (· ≤ ·) :=
  ⟨fun _ _ => Budget.total ..⟩

private theorem eventually_above {a : Hy ℝ} (h : a ≺₀[Budget.base] 1) :
    ∀ᶠ d : Step in atTop, a ≲[Budget.base] d.width := by
  by_cases ha : Ev (a ≠ 0)
  · exact eventually_ge_atTop (⟨a,h,ha⟩ : Step)
  · have hzero : Ev (a = 0) := by simpa using ev_not.mpr ha
    exact .of_forall fun _ => Budget.base.of_bound (.of_abs_le (hzero.mono fun e => by simp [e]))

local notation "O" => Box.unit ∅

abbrev Step.box (d : Step) : Hy Ultra.Box := (O).raise d.width

abbrev link {Y : Type} (x y : Y) : Cu Y := (O).join x y

variable {Y E : Type} [AddCommGroup E] [Module ℝ E]
  {x : Y} {y : Hy Y} {p : Gauge E}

theorem pack (hp : p.Valid) (f : Y → E) (hx : p.mem (f x)) (hy : f y - f x ≺₀g[p] 1) :
    ∀ᶠ d : Step in atTop, f (link x y) ≲g[p.box d.box] 1 := by
  obtain ⟨_, he, ha⟩ := hy
  filter_upwards [eventually_above ha] with d hd
  have hv : f y - f x ≲g[p] 1 * d.width := ⟨_, he, by simpa only [one_mul]⟩

  exact (((hp.bound_const hx).const_box hp.evValid O).box_raise hp.evValid
    (hv.const_box hp.evValid O)
    (Budget.bound_base.mpr (Budget.little_base.mp d.tiny).bound)).box_congr
      (.of_forall (fun _ => ((O).map_join x y f).symm))

theorem unpack (d : Step) (hp : p.Valid) (f : Y → E)
    (h : f (link x y) ≲g[p.box d.box] 1) :
    f y - f x ≺₀g[p] 1 :=
  let ⟨_, he, ha⟩ := (h.delta_of_box_raise_map f hp.evValid d.nz).of_const_box
  ⟨_, he, Budget.little_base.mpr ((Budget.bound_base.mp ha).trans_little
    (by simpa only [one_mul] using Budget.little_base.mp d.tiny))⟩

theorem at_link (d : Step) (P : Y → Prop) (hx : P x) (hy : Ev (P y)) :
    Ev (d.box.At (P (link x y))) :=
  hy.mono fun hy => ((O).at_join ..).mpr ⟨fun _ _ => hx, fun _ _ => hy⟩

end Edge

/-! ## Ordinary certificates -/

open Ha.Wiring

variable {k l : ℕ} {B : Hy Ultra.Box} {base : Setup}

theorem build_mix {x : HC Scene} (hk : 1 ≤ k)
    (hd : Std 0 B.dim) (hk' : Ev (B.At (base.Keys x.setup)))
    (hs : Ev (B.At (Shape k x))) (hv : x.sheet ≲g[(Score k).box B] 1) :
    Wiring.Mix .base B (k-1) base x where
  dim := hd
  keys := hk'
  shape := by rw [← Nat.cast_add_one, Nat.sub_add_cancel hk]; exact hs
  size := Budget.base.of_bound (.const _)
  score := by rw [Nat.sub_add_cancel hk]; exact hv

theorem crate_base {x : HC Scene} {w : HC (Ground G)}
    (h : Wiring.Mix .base B (k-1) base x)
    (hi : w ≲g[(Iso l univ).box B] 1) (hp : Ev (B.At (w.Per univ)))
    (hl : 250000 ≤ l) (hk : l ≤ k) :
    Crate .base B k l base x w where
  levels := ⟨hl, hk⟩
  mix₀ := h
  iso := hi
  per := hp
  values := hi.al_safe
  sensors :=
    ⟨univ, .of_forall (by intro _ _ _ _ _; trivial),
      ((hi.box_iso_of_le (by omega)).box_iso_j1 (k := 0)
        (hi.al_class (by omega)) (.of_forall .univ)).al_safe⟩

theorem crate_label (h : Label s P k u) :
    Crate .base (.unit ∅) k k s.setup s u :=
  have hl := h.level
  crate_base (build_mix (by omega) (.const _)
    (.of_forall fun _ => Setup.Keys.refl _)
    (.of_forall fun _ => h.shape)
    ((Score_valid.bound_const (h.shape.score h.period)).const_box Score_valid.evValid _))
    ((Iso_valid.bound_const h.iso).const_box Iso_evValid _)
    (.of_forall fun _ => h.per) (by omega) le_rfl

private theorem unbox {E : Type} [AddCommGroup E] [Module ℝ E] {p : Gauge E}
    {x : E} (h : x ≲g[p.box B] 1) : p.mem x :=
  ev_const.mp h.of_const_box.mem

private theorem clip_good [ClipAPI] (s : Scene) (γ : ℕ) (u : Ground G) (t x) :
    ((clip γ).lc s u t x).good := ClipAPI.good γ _

variable [Wiring.API] [ClipAPI]

theorem label_env (h : Label s P k u) (γ : ℕ) :
    (Iso (k-1) univ).mem ((clip γ).env s u) ∧ ((clip γ).env s u).Per univ :=
  ⟨unbox ((crate_label h).env γ),
    ev_const.mp (ev_at.mp ((crate_label h).env_per γ) ∅ (.of_forall (by simp)))⟩

variable {r : ℝ} {s' : Hy Scene} {v : Hy (Ground G)}

section

variable [RegAPI] [MoserAPI]

theorem label_ref (h : Label s P k u) (γ : ℕ)
    (hr : Machine.threshold ≤ r) (hk : r + 20 ≤ k) :
    (s.realMach γ 0 0 u).Established P r ∧
      (Cake r).mem ((clip γ).duty s u).feed ∧ (Cake r).mem ((clip γ).duty s u).recv :=
  have hc := crate_label h
  have hd := hc.stored γ
  have hl := hc.levels.1
  have hr' := (show 8 ≤ Machine.threshold by norm_num [Machine.threshold]).trans hr
  ⟨⟨h.one, hr, layout_duty h.shape _ (clip_good _ _ _),
    period_real h.period h.periodic (fun _ => rfl),
    unbox (hd.lc.cake hl hr' hk), fun i _ => unbox ((hd.sensor i).cake hl hr' hk),
    fun i _ => unbox ((hd.sender i).cake hl hr' hk)⟩,
    unbox (hd.feed.cake hl hr' hk), unbox (hd.recv.cake hl hr' hk)⟩

end

open Edge Filter

omit [Wiring.API] [ClipAPI] in
private theorem link_mix {Y : Type} (scene : Y → Scene) {x : Y} {y : Hy Y}
    (h : Label (scene x) P k u) (hs : (scene x).Resemble k (scene y)) :
    ∀ᶠ d : Step in atTop,
      Wiring.Mix .base d.box (k-1) (scene x).setup (scene (link x y)) := by
  filter_upwards [pack (y := y) Score_valid (fun a => (scene a).sheet)
    (h.shape.score h.period) hs.sheet] with d hd

  exact build_mix (by have := h.level; omega)
    (std_zero_iff.mpr ⟨_, .of_forall (Box.dim_raise _ _)⟩)
    (at_link d (fun a => (scene x).setup.Keys (scene a).setup) (Setup.Keys.refl _) hs.keys)
    (at_link d (fun a => Shape k (scene a)) h.shape hs.shape) hd

omit [Wiring.API] [ClipAPI] in
private theorem link_crate (h : Label s P k u) (hs : s.Resemble k s')
    (hv : v - u ≺₀g[Iso k univ] 1) (hp : Ev (v.Per univ)) :
    ∃ d : Step, Crate .base d.box k k s.setup (link (s,u) (s',v)).1 (link (s,u) (s',v)).2 :=
  let hm := link_mix Prod.fst (x := (s,u)) (y := (s',v)) h hs
  let he := pack (x := (s,u)) (y := (s',v)) Iso_valid Prod.snd h.iso hv
  let ⟨d, hm, he⟩ := (hm.and he).exists
  ⟨d, crate_base hm he (at_link d (fun a : Scene × Ground G => a.2.Per univ) h.per hp)
    ((by decide : 250000 ≤ 300000).trans h.level) le_rfl⟩

theorem label_env_close (h : Label s P k u) (γ : ℕ) (hs : s.Resemble k s')
    (hv : v - u ≺₀g[Iso k univ] 1) (hp : Ev (v.Per univ)) :
    (clip γ).env s' v - (clip γ).env s u ≺₀g[Iso (k-1) univ] 1 ∧
      Ev (((clip γ).env s' v).Per univ) := by
  obtain ⟨d, hd⟩ := link_crate h hs hv hp
  have he := unpack (x := (s,u)) (y := (s',v)) d Iso_valid
    (fun a => (clip γ).env a.1 a.2) (hd.env γ)
  refine ⟨he, ?_⟩
  filter_upwards [hs.shape] with _ hs t _
  have hs' : Shape (((k-1:ℕ) : ℕ∞) + 1) s' := by
    rw [← Nat.cast_add_one, Nat.sub_add_cancel (by have := h.level; omega)]
    exact hs
  exact (hs'.env _ _).per t

omit [Wiring.API] [ClipAPI] in
private theorem box_cake {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : HC (Ground E)} :
    x ≲g[(Cake r).box B] 1 ↔
    x ≲g[(Iso 200010 univ).box B] 1 ∧ x ≲g[(WS r 0 univ).box B] 1 := by
  simp only [Cake, Gauge.box_both]
  exact (Iso_evValid.box B).both_iff (WS_evValid.box B)

omit [ClipAPI] in
private theorem delay_cake {s : HC Scene} (hm : Wiring.Mix .base B (k-1) base s)
    (hk : 300000 ≤ k) (hr : Machine.threshold ≤ r) (hk' : r + 20 ≤ k)
    {d : HC Duty}
    (hf : d.feed ≲g[(Cake r).box B] 1)
    (hv : d.recv ≲g[(Cake r).box B] 1) (i : Hy ℕ) :
    (d.delay s).sensor i ≲g[(Cake r).box B] 1 ∧
    (d.delay s).sender i ≲g[(Cake r).box B] 1 := by
  rw [box_cake] at hf hv
  have hi := (hm.of_le (j := 200010) (by omega)).bounds
  have hw := hm.bounds
  have hr' := (show 8 ≤ Machine.threshold by norm_num [Machine.threshold]).trans hr
  have hle : r + ↑(0:ℕ) + 1 ≤ ↑(k-1 : ℕ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_zero]
    linarith only [hk']
  exact ⟨box_cake.mpr ⟨hi.sensor_iso d hf.1 i, hw.sensor_ws d hf.2 hr' hle i⟩,
    box_cake.mpr ⟨hi.sender_iso d hv.1 i, hw.sender_ws d hv.2 hr' hle i⟩⟩

omit [Wiring.API] [ClipAPI] in
theorem channels_key {s s' : Setup} (h : s.Keys s') :
    s.nx + (s.nc + (s.na + 1)) = s'.nx + (s'.nc + (s'.na + 1)) := by rw [h.nx,h.nc,h.na]

variable [RegAPI] [MoserAPI]

theorem label_similar_of_duty (h : Label s P k u) (γ : ℕ)
    (hr : Machine.threshold ≤ r) (hk : r + 20 ≤ k)
    {l : Hy (Ground (LC SymIx ℝ))} {d : Hy Duty}
    (hs : s.Resemble k s') (hg : Ev (∀ t x, (l t x).good))
    (hl : l - (clip γ).lc s u ≺₀g[Cake r] 1)
    (hf : d.feed - ((clip γ).duty s u).feed ≺₀g[Cake r] 1)
    (hv : d.recv - ((clip γ).duty s u).recv ≺₀g[Cake r] 1) :
    (s.realMach γ 0 0 u).Similar r (d.machine s' l) := by
  let x := (s, (clip γ).duty s u)
  let y : Hy (Scene × Duty) := (s', d)
  obtain ⟨hf₀, hv₀⟩ := (label_ref h γ hr hk).2
  have h₁ := link_mix Prod.fst (x := x) (y := y) h hs
  have h₂ := pack (x := x) (y := y) Cake_valid (fun a => a.2.feed) hf₀ hf
  have h₃ := pack (x := x) (y := y) Cake_valid (fun a => a.2.recv) hv₀ hv
  obtain ⟨e, h₁, h₂, h₃⟩ := (h₁.and (h₂.and h₃)).exists
  have hdelay := delay_cake h₁ h.level hr hk h₂ h₃

  exact {
    layout := filter_all _i => layout_duty ¡(hs.shape) d ¡hg
    count := hs.keys.mono fun h => (channels_key h).symm
    span := hs.keys.mono fun h => h.span.symm
    lc := hl
    sensor := fun i _ => unpack (x := x) (y := y) e Cake_valid
      (fun a => (a.2.delay a.1).sensor i) (hdelay i).1
    sender := fun i _ => unpack (x := x) (y := y) e Cake_valid
      (fun a => (a.2.delay a.1).sender i) (hdelay i).2 }

theorem label_similar (h : Label s P k u) (γ : ℕ)
    (hr : Machine.threshold ≤ r) (hk : r + 20 ≤ k)
    (hs : s.Resemble k s') (hv : v - u ≺₀g[Iso k univ] 1) (hp : Ev (v.Per univ)) :
    (s.realMach γ 0 0 u).Similar r (s'.realMach γ 0 0 v) := by
  obtain ⟨d, hc⟩ := link_crate h hs hv hp
  have hd := hc.stored γ
  have hl := hc.levels.1
  have hr' := (show 8 ≤ Machine.threshold by norm_num [Machine.threshold]).trans hr

  exact label_similar_of_duty h γ hr hk hs (.of_forall (clip_good _ _ _))
    (unpack (x := (s,u)) (y := (s',v)) d Cake_valid
      (fun a => (clip γ).lc a.1 a.2) (hd.lc.cake hl hr' hk))
    (unpack (x := (s,u)) (y := (s',v)) d Cake_valid
      (fun a => ((clip γ).duty a.1 a.2).feed) (hd.feed.cake hl hr' hk))
    (unpack (x := (s,u)) (y := (s',v)) d Cake_valid
      (fun a => ((clip γ).duty a.1 a.2).recv) (hd.recv.cake hl hr' hk))

theorem makeLabelAPI : LabelAPI where
  region := established_region
  regular := regular_similar
  raw_eq := raw_eq
  sender_safe d _ _ _ h hq hp _ := quiet_sender d h hq hp
  env := label_env
  env_close h γ := label_env_close h γ
  duty h γ hr hk := (label_ref h γ hr hk).2
  established h γ hr hk := (label_ref h γ hr hk).1
  similar h γ hr hk := label_similar h γ hr hk
  similar_of_duty h γ hr hk := label_similar_of_duty h γ hr hk

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Ha.Bench.makeLabelAPI

end Ha.Bench

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
