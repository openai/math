module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Signal.Volley.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Signal.Volley.Engine.Engine
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisCompactIntegral
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Weak retarded fields

For PRS III.D. We define these functionals by smooth advanced solutions
against periodized tests. We check their wave equation, support properties,
compatibility with solutions for a packet, covariance under short zooms,
and crude estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Signal.Volley.Engine

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

noncomputable section

section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open EAlg WJ _root_.Set _root_.Filter MeasureTheory
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

open Micro hiding adj
open Shard PDE

section Weak

variable {Q : Forecast} {T : ℝ} {s : Source}

/-! ## Adjoint coefficients -/

theorem adj_windy (h : Windy Q) : Windy (adj Q) := by
  refine ⟨h.good, contDiff_iff_contDiffAt.mpr fun _ =>
    adj_cd h.smooth.contDiffAt (by decide), per_iff.mp (fun x i => ?_)⟩
  rw [adj, ← j2_translate]
  exact adj_congr (.of_forall fun _ => (per_iff.mpr h.per) _ i)

theorem adj_sharp (m M) : ∃ C, ∀ {P : Forecast}, Windy P →
    Sharp (m+2) M P → Sharp m C (adj P) := by
  let L := adjCoeffsL (Fin 10) ℝ
  refine ⟨max M (‖L‖*M), fun {P} h hs =>
    ⟨hs.one_le.trans (le_max_left ..), fun x => ?_, fun x =>
      (inv_anti₀ (zero_lt_one.trans_le hs.one_le) (le_max_left ..)).trans (hs.det x)⟩⟩
  exact (jnorm_clm_comp L (j2_cd h.smooth.contDiffAt (m := m)
    (WithTop.coe_le_coe.mpr (le_top : (m:ℕ∞)+2 ≤ ⊤)))).trans ((mul_le_mul_of_nonneg_left
      ((jnorm_j2 h.smooth.contDiffAt).trans (hs.jets x)) (norm_nonneg L)).trans (le_max_right ..))

/-! ## Advanced solutions -/

section
variable {K : Type} [RCLike K] {p : Op K} {f g u v : Field K}

/-- Return a test as a periodic smooth field. -/
structure Returns (p : Op K) (T : ℝ) (f u : Field K) : Prop extends Sol p (roll f) u where
  zero : ∀ x : V 4, T ≤ x 0 → u x = 0

theorem Returns.later (h : Returns p T f u) {t} (ht : T ≤ t) : Returns p t f u :=
  ⟨h.toSol, fun _ hx => h.zero _ (ht.trans hx)⟩

theorem Returns.side (h : Returns p T f u) : OneSide T u :=
  .inr (fun _ hx => h.zero _ hx.le)

theorem test_supported (hf : Test (room T) f) : Supported f :=
  fun x hx => image_eq_zero_of_notMem_tsupport fun ha =>
    hx.not_ge ((hf.supp ha).2.le.trans (by norm_num))

theorem roll_late (hf : Test (room T) f) (x : V 4) (hx : T ≤ x 0) : roll f x = 0 := by
  rw [roll]
  refine image_eq_zero_of_notMem_tsupport (fun h => ?_)
  exact (hf.supp h).1.not_ge (by simpa)

theorem advanced [TorAPI] (hp : Weather p) (hc : ContDiff ℝ ∞ f) (hf : Supported f)
    (hz : ∀ x : V 4, T ≤ x 0 → roll f x = 0) : ∃ u, Returns p T f u := by
  obtain ⟨u, hu, h⟩ := solve hp (hf.cd hc) (roll_per _) T
  exact ⟨u, hu, fun x hx => h x (by rw [uIcc_of_le hx]; exact fun _ e => hz _ e.1)⟩

def back (p : Op K) (T : ℝ) (f : Field K) : Field K :=
  Classical.epsilon (Returns p T f)

theorem back_ok [TorAPI] (hp : Weather p) (hf : Test (room T) f) :
    Returns p T f (back p T f) :=
  Classical.epsilon_spec (advanced hp hf.cd (test_supported hf) (roll_late hf))

theorem Returns.unique [FinitePropagation] (hp : Weather p)
    (h : Returns p T f u) (i : Returns p T f v) : u = v :=
  Engine.unique hp h.smooth i.smooth (a := T)
    (.inr (fun _ hx => sub_eq_zero.mpr ((h.zero _ hx.le).trans (i.zero _ hx.le).symm)))
    (h.eqn.trans i.eqn.symm)

theorem Returns.add (h : Returns p T f u) (i : Returns p T g v) :
    Returns p T (f+g) (u+v) := by
  refine ⟨⟨h.smooth.add i.smooth, fun _ _ => congrArg₂ (· + ·) (h.per ..) (i.per ..), ?_⟩,
    fun _ hx => by rw [Pi.add_apply, h.zero _ hx, i.zero _ hx, zero_add]⟩
  funext x
  rw [act_add _ ((h.smooth.of_le (by decide)).contDiffAt)
    ((i.smooth.of_le (by decide)).contDiffAt), h.eqn, i.eqn]
  rfl

theorem Returns.smul (h : Returns p T f u) (c : K) :
    Returns p T (c • f) (c • u) := by
  refine ⟨⟨h.smooth.const_smul c, fun _ _ => congrArg (c • ·) (h.per ..), ?_⟩,
    fun _ hx => by rw [Pi.smul_apply, h.zero _ hx, smul_zero]⟩
  rw [act_smul, h.eqn]; rfl

end

def C (Q : Forecast) : Op ℂ := tint ∘ Q

theorem good (h : Windy Q) : Weather (C Q) :=
  (weather_iff.mpr h).tinted

theorem Returns.complex {f u} (h : Returns Q T f u) :
    Returns (C Q) T (complexifyL ∘ f) (complexifyL ∘ u) := by
  refine ⟨⟨complexifyL.contDiff.comp h.smooth, fun _ _ => congrArg complexifyL (h.per ..), ?_⟩,
    fun x hx => by rw [Function.comp_apply, h.zero _ hx, map_zero]⟩
  funext x
  exact (act_toComplex (p := Q) ((h.smooth.of_le (by decide)).contDiffAt)).trans
    (congrArg complexifyL (congrFun h.eqn x))

/-! ## The weak retarded field -/

variable {f u : Field ℂ}

def line (s : Source) (u : Field ℂ) (t : ℝ) : ℂ :=
  complexify (s.amt t) ⬝ᵥ u (s.path t)

def pairing (T : ℝ) (s : Source) (u : Field ℂ) : ℂ :=
  ∫ t in s.start..T, line s u t

/-- Pair against the advanced solution. Require linearity on all fields to allow
algebraic manipulations on expressions which are not themselves tests. Only
the values on tests are intended to be meaningful. -/
def field (Q : Forecast) (T : ℝ) (s : Source) : ProbeMap :=
  Classical.epsilon fun w => ∀ f u, Returns (C Q) T f u → w f = pairing T s u

theorem line_cont (hs : Runs T s) (hc : Continuous u) :
    ContinuousOn (line s u) (Icc s.start T) :=
  (continuous_fst.dotProduct continuous_snd).comp_continuousOn
    ((complexifyL.continuous.comp_continuousOn hs.amt).prodMk
      (hc.comp_continuousOn hs.path))

theorem line_ii (hs : Runs T s) (hc : Continuous u) :
    IntervalIntegrable (line s u) volume s.start T :=
  (line_cont hs hc).intervalIntegrable_of_Icc hs.le

def space (Q : Forecast) (T : ℝ) : Submodule ℂ (Field ℂ) where
  carrier := {f | ∃ u, Returns (C Q) T f u}
  add_mem' := by rintro _ _ ⟨_, h⟩ ⟨_, i⟩; exact ⟨_, h.add i⟩
  smul_mem' := by rintro c _ ⟨_, h⟩; exact ⟨_, h.smul c⟩
  zero_mem' := ⟨0, ⟨contDiff_const, fun _ _ => rfl, act_zero _⟩, fun _ _ => rfl⟩

theorem field_eq [FinitePropagation] (hq : Windy Q) (hs : Runs T s)
    (h : Returns (C Q) T f u) : field Q T s f = pairing T s u := by
  have hp := good hq
  suffices w : ∃ w : ProbeMap, ∀ f u, Returns (C Q) T f u → w f = pairing T s u from
    Classical.epsilon_spec w f u h
  let V := space Q T
  choose g hg using (show ∀ x : V, ∃ y, Returns (C Q) T x y from fun x => x.2)
  let L : V →ₗ[ℂ] ℂ := {
    toFun := fun x => pairing T s (g x)
    map_add' := fun x y => by
      rw [(hg (x+y)).unique hp ((hg x).add (hg y)), pairing, pairing, pairing,
        ← intervalIntegral.integral_add (line_ii hs (hg x).smooth.continuous)
          (line_ii hs (hg y).smooth.continuous)]
      exact intervalIntegral.integral_congr (fun _ _ => dotProduct_add ..)
    map_smul' := fun c x => by
      rw [(hg (c • x)).unique hp ((hg x).smul c), pairing, pairing,
        ← intervalIntegral.integral_smul]
      exact intervalIntegral.integral_congr (fun t _ =>
        dotProduct_smul c (complexify (s.amt t)) (g x (s.path t)))
  }
  obtain ⟨w, hw⟩ := L.exists_extend
  refine ⟨w, fun f u h => ?_⟩
  let x : V := ⟨f, u, h⟩
  rw [h.unique hp (hg x)]
  exact DFunLike.congr_fun hw x

theorem field_real [FinitePropagation] (hq : Windy Q) (hs : Runs T s) {f u}
    (h : Returns Q T f u) :
    re (field Q T s) f = ∫ t in s.start..T, s.amt t ⬝ᵥ u (s.path t) := by
  change (field Q T s (complexifyL ∘ f)).re = _
  rw [field_eq hq hs h.complex]
  refine (congrArg Complex.re ?_).trans (Complex.ofReal_re _)
  rw [← intervalIntegral.integral_ofReal]
  exact intervalIntegral.integral_congr (fun t _ => by
    simp only [line, Function.comp_apply, complexifyL_apply, complexify, dotProduct,
      Complex.ofReal_sum, Complex.ofReal_mul])

/-! ## Equation and support -/

theorem pairing_zero (hs : Runs T s) (hu : ∀ t ∈ Icc s.start T, u (s.path t) = 0) :
    pairing T s u = 0 := by
  have h (t) (ht : t ∈ Icc s.start T) : line s u t = 0 := by
    rw [line, hu t ht, dotProduct_zero]
  simpa [pairing] using intervalIntegral.integral_congr (μ := volume) (g := fun _ => 0)
    (show EqOn (line s u) _ (uIcc s.start T) by rw [uIcc_of_le hs.le]; exact fun _ => h _)

theorem solves [TorAPI] [FinitePropagation] (hq : Windy Q) (hs : Runs T s) :
    Solves Q T s (field Q T s) := by
  have hp := good hq
  refine ⟨?_, ?_, ?_⟩
  · intro f hf
    have h : Test (room T) f := ⟨hf.cd, hf.compact, fun _ e => (hf.supp e).1⟩
    have z (x : V 4) (hx : s.start < x 0) : roll f x = 0 := by
      rw [roll]
      refine image_eq_zero_of_notMem_tsupport (fun e => ?_)
      have b : rep x 0 ≤ s.start := (hf.supp e).2
      rw [rep_time] at b
      exact hx.not_ge b
    have hz : OneSide s.start (roll f) := .inr z
    obtain ⟨u, hu⟩ := advanced hp h.cd (test_supported h) (T := s.start) (by
      intro x hx
      rcases hx.eq_or_lt with e|e
      · exact (hz.flat ((test_supported h).cd h.cd) e.symm).1
      · exact z x e)
    rw [field_eq hq hs (hu.later hs.le)]
    exact pairing_zero hs (fun t ht => hu.zero _ (by rw [hs.time _ ht]; exact ht.1))
  · intro f hf
    have sf := test_supported hf
    have hu : Returns (C Q) T (act (C Q) f) (roll f) :=
      ⟨⟨sf.cd hf.cd, roll_per _, sf.act hp.per⟩, roll_late hf⟩
    change field Q T s (act (C Q) f) = _
    rw [field_eq hq hs hu, pairing]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hs.le]
    intro t ht
    rw [line, roll_eq _ ((hs.inside t ht).trans_lt (by norm_num))]
  · intro hr hi f hf
    have h : Test (room T) f := ⟨hf.cd, hf.compact, fun _ e => (hf.supp e).1⟩
    have hu := back_ok hp h
    rw [field_eq hq hs hu]
    refine pairing_zero hs (fun t ht => zero_interior hp hr hu.smooth hu.side ?_
      (by rw [hs.time _ ht]; exact ht.2) (hi _ ht))
    intro y hy
    rw [hu.eqn, roll_eq _ (hy.trans_lt (by norm_num))]
    exact image_eq_zero_of_notMem_tsupport (fun e => hy.not_gt (hf.supp e).2)

/-! ## Compatibility with packets -/

open Stab.Port Stab.Port.Control

theorem continuous_trace {L : Set Desk} {s : Desk → Source} (hb : InBeam T L s)
    {v : Field ℝ} (hv : Continuous v) :
    ContinuousOn (fun l => ∫ t in (s l).start..T, (s l).amt t ⬝ᵥ v ((s l).path t)) L := by
  have hs : Continuous (fun l : L => (s l).start) :=
    continuousOn_iff_continuous_domRestrict.mp
      (fun l hl => (hb.start _ hl).continuousWithinAt)
  let c (l : L) (t : ℝ) := max (s l).start (min T t)
  have hc : Continuous (Function.uncurry c) :=
    (hs.comp continuous_fst).max (continuous_const.min continuous_snd)
  have hp : Continuous (fun x : L × ℝ => (x.1.val, c x.1 x.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk hc
  have h : Continuous (Function.uncurry
      (fun (l : L) t => (s l).amt (c l t) ⬝ᵥ v ((s l).path (c l t)))) := by
    refine continuous_iff_continuousAt.mpr ?_
    rintro ⟨l, t⟩
    have ht : c l t ∈ Icc (s l).start T :=
      ⟨le_max_left .., max_le (hb.le _ l.2) (min_le_left ..)⟩
    have ha := hp.continuousAt (x := (l, t))
    exact (continuous_fst.dotProduct continuous_snd).continuousAt.comp
      (((hb.amt _ l.2 _ ht).comp (x := (l, t)) (f := fun x => (x.1.val, c x.1 x.2)) ha).prodMk
        (hv.continuousAt.comp ((hb.path _ l.2 _ ht).comp (x := (l, t))
          (f := fun x => (x.1.val, c x.1 x.2)) ha)))
  refine continuousOn_iff_continuous_domRestrict.mpr
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (a₀ := T) (μ := volume) h hs).neg.congr (fun l => ?_))
  simp only [Pi.neg_apply, domRestrict_apply]
  rw [← intervalIntegral.integral_symm]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (hb.le _ l.2)]
  intro t ht
  simp only [c, min_eq_right ht.2, max_eq_right ht.1]

/-- Truncate an advanced field far from the packet region and far to the past. -/
theorem truncate {v : Field ℝ} (hc : ContDiff ℝ ∞ v)
    (hz : ∀ x : V 4, T ≤ x 0 → v x = 0) (a : ℝ) :
    ∃ w, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧
      (∀ x : V 4, T ≤ x 0 → w x = 0) ∧
      ∀ x : V 4, rad (sp x) ≤ 0.2 → a ≤ x 0 → w =ᶠ[𝓝 x] v := by
  obtain ⟨r, hr⟩ := (compact_cylinder 0.2 a T).isBounded.subset_ball 0
  let b : ContDiffBump (0 : V 4) := ⟨max 1 r, max 1 r + 1, by positivity, lt_add_one _⟩
  refine ⟨(b : V 4 → ℝ) • v, b.contDiff.smul hc,
    b.hasCompactSupport.smul_right,
    fun _ h => by rw [Pi.smul_apply', hz _ h, smul_zero], fun x hx ha => ?_⟩
  rcases le_or_gt (x 0) T with ht|ht
  · filter_upwards [Metric.isOpen_ball.mem_nhds (hr (a := x) ⟨hx, ha, ht⟩)] with y hy
    rw [Pi.smul_apply', b.one_of_mem_closedBall
      (le_trans (Metric.mem_ball.mp hy).le (le_max_right 1 r)), one_smul]
  · filter_upwards [(continuous_apply 0).continuousAt.eventually (le_mem_nhds ht)] with y hy
    rw [Pi.smul_apply', hz _ hy, smul_zero]

theorem answers [TorAPI] [FinitePropagation] {g P a r} (hp : Windy P)
    (hb : InBeam T (Metric.ball 0 r) (Source.beam g a)) :
    Fan.Answers g P a r (fun l => re (field (adj P) T (Source.beam g a l))) (room T) := by
  intro Z u hu hs f hf
  let s := Source.beam g a
  let resp (l) := re (field (adj P) T (s l)) f
  have hq := adj_windy hp
  let v := back (adj P) T f
  have hv : Returns _ _ _ v := back_ok (weather_iff.mpr hq) hf
  have price (l) (hl : l ∈ Metric.ball 0 r) :
      resp l = ∫ t in (s l).start..T, (s l).amt t ⬝ᵥ v ((s l).path t) :=
    field_real hq (hb.runs hl) hv
  constructor
  · have cr : ContinuousOn resp (Metric.ball 0 r) :=
      (continuous_trace hb hv.smooth.continuous).congr (fun l => price l)
    have c : Continuous (Z * resp) := by
      refine continuous_iff_continuousAt.mpr fun l => ?_
      by_cases h : l ∈ tsupport Z
      · exact hu.cd.continuous.continuousAt.mul
          (cr.continuousAt (Metric.isOpen_ball.mem_nhds (hs h)))
      · have e : Z * resp =ᶠ[𝓝 l] 0 := by
          filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with y hy
          rw [Pi.mul_apply, hy, Pi.zero_apply, zero_mul]
        exact continuousAt_const.congr e.symm
    exact c.integrable_of_hasCompactSupport hu.compact.mul_right
  obtain ⟨t₀, h₀⟩ := hu.past
  obtain ⟨t₁, h₁⟩ := (hu.compact.isCompact.image_of_continuousOn
    (show ContinuousOn (fun l => (s l).start) _ from
      fun _ h => (hb.start _ (hs h)).continuousWithinAt)).bddBelow
  obtain ⟨w, cw, kw, zw, ew⟩ := truncate hv.smooth hv.zero (min t₀ t₁)
  refine Eq.trans ?_ ((hu.eqn w cw kw).trans ?_)
  · refine integral_congr_ae (.of_forall fun x => ?_)
    beta_reduce
    by_cases h : u x = 0
    · rw [h, zero_dotProduct, zero_dotProduct]
    have hx := hu.supp x h
    have hx' : rad (sp x) ≤ 0.2 := hx.trans (by norm_num)
    have ht : t₀ < x 0 := lt_of_not_ge (fun e => h (h₀ x e))
    rw [act_congr rfl (ew x hx' ((min_le_left ..).trans ht.le)), hv.eqn,
      roll_eq _ (hx'.trans_lt (by norm_num))]
  · refine integral_congr_ae (.of_forall fun l => ?_)
    change Z l * (s l).pair w = Z l * resp l
    by_cases h : l ∈ tsupport Z
    swap
    · rw [image_eq_zero_of_notMem_tsupport h, zero_mul, zero_mul]
    have hl := hs h
    congr 1
    have ht : t₁ ≤ (s l).start := h₁ ⟨l, h, rfl⟩
    rw [price l hl, Source.pair,
      intervalIntegral.integral_of_le (hb.le l hl), ← integral_Icc_eq_integral_Ioc]
    have time (t) : (s l).start ≤ t → (s l).path t 0 = t := hb.time l hl _
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ici
      (show Icc (s l).start T ⊆ Ici _ from Icc_subset_Ici_self)]
    · refine setIntegral_congr_fun measurableSet_Icc (fun t e => ?_)
      have := ew ((s l).path t) (hb.inside l hl t e)
        (by rw [time t e.1]; exact le_trans (min_le_right ..) (ht.trans e.1))
      exact congrArg ((s l).amt t ⬝ᵥ ·) this.self_of_nhds
    · rintro t ⟨e, ne⟩
      have ht : T < t := lt_of_not_ge (fun he => ne ⟨e, he⟩)
      rw [zw ((s l).path t) (by rw [time t e]; exact ht.le), dotProduct_zero]

end Weak

/-! ## Pointwise jet costs -/

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f : E → F} {k : ℕ} {x : E} {M N : ℝ}

structure Price (k : ℕ) (f : E → F) (x : E) (M : ℝ) : Prop where
  cd : ContDiffAt ℝ k f x
  jn : jnorm k f x ≤ M

theorem Price.nn (h : Price k f x M) : 0 ≤ M :=
  (jnorm_nonneg ..).trans h.jn

theorem Price.up (h : Price k f x M) (hn : M ≤ N) : Price k f x N :=
  ⟨h.cd, h.jn.trans hn⟩

theorem Price.prod (h : Price k f x M) {g : E → G} (i : Price k g x N) :
    Price k (fun z => (f z, g z)) x (max M N) :=
  ⟨h.cd.prodMk i.cd, (jnorm_prodMk h.cd i.cd).trans_le (max_le_max h.jn i.jn)⟩

theorem Price.add (h : Price k f x M) {g : E → F} (i : Price k g x N) :
    Price k (fun z => f z + g z) x (M+N) :=
  ⟨h.cd.add i.cd, (jnorm_add h.cd i.cd).trans (add_le_add h.jn i.jn)⟩

theorem Price.smul {r : E → ℝ} (h : Price k r x M) (i : Price k f x N) :
    Price k (fun z => r z • f z) x (2^k*M*N) := by
  refine ⟨h.cd.smul i.cd, (jnorm_smul h.cd i.cd).trans ?_⟩
  exact mul_le_mul (mul_le_mul_of_nonneg_left h.jn (by positivity)) i.jn (jnorm_nonneg ..)
    (mul_nonneg (by positivity) h.nn)

theorem Price.scale (h : Price k f x M) (c : ℝ) :
    Price k (fun z => c • f z) x (‖c‖*M) :=
  ⟨h.cd.const_smul c, (jnorm_const_smul c h.cd).trans_le
    (mul_le_mul_of_nonneg_left h.jn (norm_nonneg c))⟩

theorem Price.comp {g : F → G} (i : Price k g (f x) N) (h : Price k f x M) :
    Price k (fun z => g (f z)) x (k.factorial * N * (max 1 M)^k) :=
  ⟨i.cd.comp x h.cd, (jnorm_comp i.cd h.cd).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left i.jn (by positivity))
    (pow_le_pow_left₀ (by positivity) (max_le_max le_rfl h.jn) k) (by positivity)
    (mul_nonneg (by positivity) i.nn))⟩

theorem Price.pre {g : F → G} (L : E →L[ℝ] F) (i : Price k g (L x) N)
    (hl : ‖L‖ ≤ 1) : Price k (fun z => g (L z)) x N := by
  refine ⟨i.cd.comp x L.contDiff.contDiffAt, (jnorm_comp_clm L i.cd).trans ?_⟩
  rw [max_eq_left hl, one_pow, one_mul]
  exact i.jn

theorem Price.left (h : Price k f x M) (y : G) :
    Price k (fun z => f z.1) (x, y) M :=
  Price.pre (ContinuousLinearMap.fst ℝ E G) h
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      (fun z => by rw [one_mul]; exact norm_fst_le z))

theorem Price.right (h : Price k f x M) (y : G) :
    Price k (fun z => f z.2) (y, x) M :=
  Price.pre (ContinuousLinearMap.snd ℝ G E) h
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      (fun z => by rw [one_mul]; exact norm_snd_le z))

theorem Price.self (h : 1 ≤ M) (hx : ‖x‖ ≤ M) : Price k (fun z => z) x M := by
  refine ⟨contDiffAt_id, ?_⟩
  cases k with
  | zero => rw [jnorm_zero]; exact hx
  | succ k =>
    have e : fderiv ℝ (fun z : E => z) = (fun _ => ContinuousLinearMap.id ℝ E) :=
      funext fun _ => fderiv_fun_id
    rw [jnorm_succ', e, jnorm_const]
    exact max_le hx ((ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      (fun z => by rw [one_mul]; exact le_rfl)).trans h)

theorem lower (h : ContDiffAt ℝ ∞ f x) (k : ℕ) : ContDiffAt ℝ k f x :=
  h.of_le (WithTop.coe_le_coe.mpr (le_top : (k:ℕ∞) ≤ ⊤))

theorem compact_price (k) {S} (hs : IsCompact S) (hc : ∀ x ∈ S, ContDiffAt ℝ ∞ f x) :
    ∃ P, ∀ x ∈ S, Price k f x P := by
  obtain ⟨P, h⟩ := hs.exists_bound_of_continuousOn
    (fun x hx => (lower (hc x hx) k).continuousAt_jnorm.continuousWithinAt)
  exact ⟨P, fun _ hx => ⟨lower (hc _ hx) k, (le_abs_self _).trans (h _ hx)⟩⟩

theorem compose_price [ProperSpace F] {g : F → G} (hg : ContDiff ℝ ∞ g) (k M) :
    ∃ P, ∀ {f : E → F} {x}, Price k f x M → Price k (fun z => g (f z)) x P := by
  obtain ⟨R, hR⟩ := compact_price k (isCompact_closedBall 0 M) (fun _ _ => hg.contDiffAt)
  exact ⟨_, fun h => (hR _ (mem_closedBall_zero_iff.mpr
    ((norm_le_jnorm ..).trans h.jn))).comp h⟩

end

theorem rep_rad (x : V 4) : rad (sp (rep x)) ≤ 1 := by
  have h : Real.sqrt ↑(3:ℕ) ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
  refine (rad_le _).trans ((mul_le_mul h (rep_le x) (norm_nonneg _) zero_le_two).trans ?_)
  norm_num

/-! ## Local zoom operators -/

section Zoom

def retractCut (y : V 4) : V 4 :=
  let b : ContDiffBump (0 : ℝ) := ⟨0.04, 0.09, by norm_num, by norm_num⟩
  b (rad (sp y)^2) • y

theorem retract_cut :
    ContDiff ℝ ∞ retractCut ∧ Supported retractCut ∧
      ∀ y, rad (sp y) ≤ 0.2 → retractCut y = y := by
  unfold retractCut
  let b : ContDiffBump (0 : ℝ) := ⟨0.04, 0.09, by norm_num, by norm_num⟩
  have d (r : ℝ) : dist (r^2) 0 = r^2 := by rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
  have c : ContDiff ℝ ∞ (fun y : V 4 => rad (sp y)^2) := by
    have a (i : Fin 3) : ContDiff ℝ ∞ (fun y : V 4 => sp y i) :=
      contDiff_pi.mp contDiff_sp i
    simp only [rad_sq, dotProduct]
    exact ContDiff.sum (fun i _ => (a i).mul (a i))
  refine ⟨(b.contDiff.comp c).smul contDiff_id, fun y hy => ?_, fun y hy => ?_⟩
  · have : b.rOut ≤ dist (rad (sp y)^2) 0 := by
      rw [d]; exact (by norm_num [b] : b.rOut ≤ 0.3^2).trans (by gcongr)
    exact (congrArg (· • y) (b.zero_of_le_dist this)).trans (zero_smul _ _)
  · have : dist (rad (sp y)^2) 0 ≤ b.rIn := by
      have := rad_nonneg (sp y)
      rw [d]; calc
        _ ≤ 0.2^2 := by gcongr
        _ ≤ b.rIn := by norm_num [b]
    exact (congrArg (· • y) (b.one_of_mem_closedBall this)).trans (one_smul _ _)

def retract := roll retractCut

theorem retract_eq {y} (h : rad (sp y) ≤ 0.2) : retract y = y :=
  (roll_eq _ (h.trans_lt (by norm_num))).trans (retract_cut.2.2 y h)

theorem retract_cd : ContDiff ℝ ∞ retract :=
  retract_cut.2.1.cd retract_cut.1

theorem retract_price (k R) :
    ∃ D, ∀ y : V 4, y 0 ∈ Icc (-R) R → Price k retract y D := by
  obtain ⟨D, h⟩ := compact_price k (compact_cylinder 1 (-R) R)
    (fun _ _ => retract_cut.1.contDiffAt)
  exact ⟨D, fun y hy => ⟨(contDiff_infty.mp retract_cd k).contDiffAt,
    (retract_cut.2.1.jn ..).trans_le (h _ ⟨rep_rad y, by simpa⟩).jn⟩⟩

def resize (z : ℝ × LC (Fin 10) ℝ) : LC (Fin 10) ℝ :=
  (z.2.a, z.1 • z.2.b, z.1^2 • z.2.c)

theorem resize_cd : ContDiff ℝ ∞ resize :=
  contDiff_snd.fst.prodMk ((contDiff_fst.smul contDiff_snd.snd.fst).prodMk
    ((contDiff_fst.pow 2).smul contDiff_snd.snd.snd))

/-- The natural scaling of coefficients within the zoom radius, extended
periodically via a map on the argument. In particular we never have to
preserve hyperbolicity while interpolating between principal symbols. -/
def lens (Q : Forecast) (x : V 4) (σ : ℝ) : Forecast :=
  fun y => resize (σ, Q (x + σ • retract y))

variable {Q : Forecast}

theorem lens_windy (h : Windy Q) (x σ) : Windy (lens Q x σ) := by
  refine ⟨fun y => h.good _, resize_cd.comp (contDiff_const.prodMk
    (h.smooth.comp (contDiff_const.add (retract_cd.const_smul σ)))),
    per_iff.mp (fun y i => ?_)⟩
  unfold lens retract
  rw [roll_per]

theorem lens_tools : ZoomTools lens := by
  refine ⟨fun Q x σ y hy => by rw [lens, retract_eq hy]; rfl,
    fun _ _ h => lens_windy h _ _, ?_, ?_⟩
  · intro Q A x σ h hx hσ
    refine ⟨fun _ _ => lens_windy h _ _, fun θ e y => ?_⟩
    have cx := (hx θ e).comp (θ, y) contDiffAt_fst
    have cs := (hσ θ e).comp (θ, y) contDiffAt_fst
    exact resize_cd.contDiffAt.comp _ (cs.prodMk
      (h.smooth.contDiffAt.comp _ (cx.add
        (cs.smul (retract_cd.contDiffAt.comp _ contDiffAt_snd)))))
  intro m M R
  obtain ⟨D, d⟩ := retract_price m R
  let P := m.factorial * M * (max 1 (R+2^m*R*D))^m
  obtain ⟨B, b⟩ := compose_price (E := Θ × V 4) resize_cd m (max R P)
  refine ⟨max M B, ?_⟩
  intro Q h hs A x σ hx hσ
  refine ⟨hs.one_le.trans (le_max_left ..), fun θ e y hy => ?_, fun _ _ _ _ =>
    (inv_anti₀ (zero_lt_one.trans_le hs.one_le) (le_max_left ..)).trans (hs.det _)⟩
  have px : Price m x θ R := ⟨lower (hx _ e).1 m, (hx _ e).2⟩
  have ps : Price m σ θ R := ⟨lower (hσ _ e).1 m, (hσ _ e).2⟩
  have pg := (px.left y).add ((ps.left y).smul ((d y hy).right θ))
  have q (z) : Price m Q z M := ⟨lower h.smooth.contDiffAt m, hs.jets z⟩
  exact (b ((ps.left y).prod ((q _).comp pg))).jn.trans (le_max_right ..)

variable {x : V 4} {σ : ℝ} {f u : Field ℂ}

theorem pd_zoom (hu : ContDiff ℝ ∞ u) (i : Fin 4) :
    pd i (fun y => u (x + σ • y)) = σ • fun y => pd i u (x + σ • y) := by
  funext y
  have z := ((hu.differentiable (by decide) _).hasFDerivAt.comp y
    (((hasFDerivAt_id y).const_smul σ).const_add x)).fderiv
  simp only [Function.comp_def, Pi.smul_apply, id_eq] at z
  rw [pd, z, ContinuousLinearMap.comp_apply, smul_apply, map_smul]
  rfl

theorem lens_act (hu : ContDiff ℝ ∞ u) {y} (hy : rad (sp y) ≤ 0.2) :
    act (C (lens Q x σ)) (fun z => u (x + σ • z)) y = σ^2 • act (C Q) u (x + σ • y) := by
  have d1 (i) : grad (fun z => u (x + σ • z)) y i = σ • grad u (x + σ • y) i :=
    congrFun (pd_zoom hu i) y
  have d2 (i j) : hess (fun z => u (x + σ • z)) y i j = σ^2 • hess u (x + σ • y) i j := by
    rw [hess, pd_zoom hu, pd_const_smul, pd_zoom (hu.pd j (by decide)), Pi.smul_apply,
      smul_smul, ← sq]
    rfl
  let l := Q (x + σ • y)
  let L := (resize (σ, l)).toComplex
  have e : C (lens Q x σ) y = L := by rw [C, Function.comp_apply, lens, retract_eq hy]; rfl
  have ea : L.a = (C Q (x + σ • y)).a := rfl
  have eb (i) : L.b i = σ • (C Q (x + σ • y)).b i :=
    Matrix.ext fun _ _ => Complex.ofRealCLM.map_smul σ _
  have ec : L.c = σ^2 • (C Q (x + σ • y)).c :=
    Matrix.ext fun _ _ => Complex.ofRealCLM.map_smul (σ^2) _
  simp only [act, e, LC.resid, LC.lower, j2, j1, boxJet, ea, eb, ec, d1, d2,
    Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, ← sq,
    smul_neg, smul_add, Finset.smul_sum, mul_comm]

/-! ## Covariance of the probe -/

variable {Q' : Forecast} {T T' t : ℝ} {s s' : Source}

theorem pairing_trim (hs : Runs T s) (ht : t ∈ Icc s.start T)
    (hu : Returns (C Q) t f u) : pairing T s u = pairing t s u := by
  rw [pairing, pairing, intervalIntegral.integral_of_le hs.le,
    intervalIntegral.integral_of_le ht.1]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
    (Ioc_subset_Ioc_right ht.2) ?_
  rintro r ⟨⟨hr, hT⟩, hn⟩
  have h : t < r := lt_of_not_ge (fun e => hn ⟨hr, e⟩)
  rw [line, hu.zero _ (by rw [hs.time _ ⟨hr.le, hT⟩]; exact h.le), dotProduct_zero]

variable [TorAPI] [FinitePropagation]

/-- To match fields through a view, it suffices to identify the advanced
solutions (up to scaling) on the path. -/
theorem transport (hq : Windy Q) (hq' : Windy Q')
    (hs : Runs T s) (hs' : Runs T' s')
    (hv : View s x σ T' s') (hσ : 0 < σ) (ht : x 0 + σ*T' ≤ T)
    (comp : ∀ {f g u v}, (∀ y, f (x + σ • y) = g y) →
      Returns (C Q) (x 0 + σ*T') f u → Returns (C Q') T' g v →
      ∀ r ∈ Icc s'.start T', u (x + σ • s'.path r) = σ^2 • v (s'.path r)) :
    Covaries (field Q T s) (field Q' T' s') T T' x σ := by
  refine ⟨?_⟩
  intro f g hf hg he
  have hz (z : V 4) (hz : x 0 + σ*T' ≤ z 0) : roll f z = 0 := by
    let y := σ⁻¹ • (rep z - x)
    have e : x + σ • y = rep z := by
      dsimp [y]; rw [smul_inv_smul₀ hσ.ne']; abel
    rw [roll, ← e, he]
    refine image_eq_zero_of_notMem_tsupport (fun h => ?_)
    have e₀ := congrFun e 0
    rw [rep_time, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e₀
    linarith only [hz, e₀, mul_lt_mul_of_pos_left (hg.supp h).1 hσ]
  obtain ⟨u, hu⟩ := advanced (good hq) hf.cd (test_supported hf) hz
  have w := back_ok (good hq') hg
  have hstart : s.start ≤ x 0 + σ*T' := by rw [hv.start]; gcongr; exact hs'.le
  rw [field_eq hq hs (hu.later ht), field_eq hq' hs' w,
    pairing_trim hs ⟨hstart, ht⟩ hu, pairing, pairing, hv.start,
    ← intervalIntegral.smul_integral_comp_add_mul, show σ^3 = σ * σ^2 by ring,
    mul_smul, ← intervalIntegral.integral_smul (σ^2)]
  refine congrArg (σ • ·) (intervalIntegral.integral_congr ?_)
  rw [uIcc_of_le hs'.le]
  intro r hr
  beta_reduce
  rw [line, line, hv.path r hr, hv.amt r hr, comp he hu w r hr, dotProduct_smul]

theorem shift_field {τ} (hq : Windy Q) (hs : Runs T s) (hs' : Runs T' s')
    (ht : T = τ + T') (hv : View s (tx τ 0) 1 T' s') :
    Covaries (field Q T s) (field (shift Q τ) T' s') T T' (tx τ 0) 1 := by
  have hq' := windy_shift hq τ
  refine transport hq hq' hs hs' hv zero_lt_one (by rw [ht, one_mul]; exact le_rfl) ?_
  intro f g u v he hu w r hr
  have g_eq : g = fun z => f (tx τ 0 + z) := funext fun z => by rw [← he, one_smul]
  let u' := fun z => u (z + tx τ 0)
  have ret : Returns (C (shift Q τ)) T' g u' := by
    refine ⟨?_, fun z hz => hu.zero _ (by rw [one_mul, add_comm z]; exact add_le_add le_rfl hz)⟩
    have eq : C (shift Q τ) = fun z => C Q (z + tx τ 0) := funext fun z => by
      rw [add_comm z]
      rfl
    have eg : roll g = fun z => roll f (z + tx τ 0) := funext fun z => by
      rw [g_eq, roll_time, add_comm z]
    rw [eq, eg]
    exact hu.toSol.translate _
  rw [one_smul, one_pow, one_smul, add_comm, ← ret.unique (good hq') w]

theorem lens_field (M) : ∃ h, 0 < h ∧
    ∀ {Q}, Windy Q → Sharp 0 M Q →
    ∀ {T T' s s' x σ}, Runs T s → Runs T' s' →
    View s x σ T' s' → 0 < σ → σ ≤ 0.1 → rad (sp x) ≤ 0.16 →
    x 0 + σ*T' ≤ T → T' - s'.start ≤ h → Inside T' s' 0.02 →
    Covaries (field Q T s) (field (lens Q x σ) T' s') T T' x σ := by
  by_cases hm : 0 < M
  swap
  · exact ⟨1, zero_lt_one, fun _ hs => (hm (zero_lt_one.trans_le hs.one_le)).elim⟩
  obtain ⟨D, hD, spd⟩ := uniform_speed hm
  refine ⟨0.05/D, by positivity, ?_⟩
  intro Q hq hj T T' s s' x σ hs hs' hv hσ hσ' hx ht len hi
  have hq' := lens_windy hq x σ
  -- Uniform speed in the zoom, from the same symbol family.
  have speed (y) : Speed D (C (lens Q x σ) y).a :=
    spd _ ((of_sharp hq hj).cone trivial)
  refine transport hq hq' hs hs' hv hσ ht ?_
  intro f g u v he hu w r hr
  let u' (y) := u (x + σ • y)
  have cu : ContDiff ℝ ∞ u' :=
    hu.smooth.comp (contDiff_const.add (contDiff_id.const_smul σ))
  have cv : ContDiff ℝ ∞ (σ^2 • v) := w.smooth.const_smul (σ^2)
  have hz : OneSide T' (u' - σ^2 • v) := by
    refine .inr fun y hy => ?_
    rw [Pi.sub_apply, Pi.smul_apply, w.zero _ hy.le, smul_zero, sub_zero]
    exact hu.zero _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hy.le hσ.le))
  apply sub_eq_zero.mp
  -- In the domain-of-dependence test, still well within the zoom radius.
  refine zero_future (x := s'.path r) (good hq') (cu.sub cv) hz hD speed
    (by rw [hs'.time _ hr]; exact hr.2) ?_
  intro y _ hy
  rw [hs'.time _ hr] at hy
  have hd : ‖y - s'.path r‖ ≤ 0.05 := by
    rw [← dist_eq_norm, ← mul_div_cancel₀ 0.05 hD.ne']
    exact hy.trans (mul_le_mul_of_nonneg_left ((sub_le_sub_left hr.1 _).trans len) hD.le)
  have hb : rad (sp (y - s'.path r)) ≤ 2*0.05 :=
    (rad_le _).trans (mul_le_mul (by rw [Real.sqrt_le_iff]; norm_num)
      ((norm_sp_le _).trans hd) (norm_nonneg _) zero_le_two)
  have hry : rad (sp y) ≤ 0.2 := by
    rw [← sub_add_cancel y (s'.path r), sp_add]
    exact (rad_add_le ..).trans ((add_le_add hb (hi r hr)).trans (by norm_num))
  have hx' : rad (sp (x + σ • y)) < 0.5 := by
    rw [sp_add, sp_smul]
    refine (rad_add_le ..).trans_lt ?_
    rw [rad_smul, abs_of_pos hσ]
    exact (add_le_add hx (mul_le_mul hσ' hry (rad_nonneg _) (by norm_num))).trans_lt (by norm_num)
  refine sub_eqn cu cv ?_
  dsimp only [u']
  rw [lens_act hu.smooth hry, act_real_smul, Pi.smul_apply, hu.eqn, w.eqn, roll_eq _ hx',
    roll_eq _ (hry.trans_lt (by norm_num)), he]

end Zoom

/-! ## Crude test estimate -/

section Crude
open Function ContinuousLinearMap

variable {j : ℕ}

theorem Price.slice {f : Θ × ℝ → ℂ} {x : Θ} {t P : ℝ}
    (h : Price j f (x, t) P) : Price j (fun z => f (z, t)) x P := by
  let L := inl ℝ Θ ℝ
  let v : Θ × ℝ := (0, t)
  have e (z) : L z + v = (z, t) := Prod.ext (add_zero z) (zero_add t)
  have hh : Price j (fun q => f (q + v)) (L x) P := by
    rw [← e x] at h
    exact ⟨h.cd.comp (f := fun z => z + v) (L x) (contDiffAt_id.add contDiffAt_const),
      (jnorm_comp_add_right ..).trans_le h.jn⟩
  have p := Price.pre L hh (L.opNorm_le_bound zero_le_one
    (fun z => by rw [one_mul]; simp [L]))
  simpa only [e] using p

theorem integrate {f : Θ → ℝ → ℂ} {x : Θ} {P : ℝ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, Price j (uncurry f) (x, t) P) :
    Price j (fun z => ∫ t in (0:ℝ)..1, f z t) x P := by
  simp only [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  refine ⟨contDiffAt_setIntegral_compact isCompact_Icc (fun t e => (h t e).cd)
    (by simp), jnorm_le_iff.mpr (fun i hi => ?_)⟩
  rw [iteratedFDeriv_setIntegral_compact isCompact_Icc
    (fun t e => (h t e).cd.of_le (by exact_mod_cast hi))]
  exact (norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top
    (fun t e => jnorm_le_iff.mp (h t e).slice.jn i hi)).trans (by rw [Real.volume_real_Icc]; simp)

def charge : Ten ℝ →L[ℝ] Ten ℂ →L[ℝ] ℂ :=
  bundle₂ (fun a v => complexifyL a ⬝ᵥ v)
    (by intros; rw [map_add, add_dotProduct]) (by intros; rw [map_smul, smul_dotProduct])
    (by intros; rw [dotProduct_add]) (by intros; rw [dotProduct_smul])

theorem Price.charged {a : Θ × ℝ → Ten ℝ} {v : Θ × ℝ → Ten ℂ} {q M N}
    (ha : Price j a q M) (hv : Price j v q N) :
    Price j (fun z => complexify (a z) ⬝ᵥ v z) q (‖charge‖ * (2^j * M * N)) :=
  ⟨(charge.contDiff.contDiffAt.comp _ ha.cd).clm_apply hv.cd,
    (jnorm_bilinear charge ha.cd hv.cd).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul_of_nonneg_left ha.jn (by positivity)) hv.jn
        (jnorm_nonneg ..) (mul_nonneg (by positivity) ha.nn))
      (norm_nonneg charge))⟩

theorem fee_ge (j : ℕ) : j ≤ fee j :=
  (Nat.le_add_right ..).trans (Nat.le_mul_of_pos_left _ (by decide))

variable {A : Set Θ} {Q : Θ → Forecast} {T L : ℝ} {s : Θ → Source}

/-- Substitute `t=(T-start)r+start`. We pay `R` for the source,
`R^j` twice for compositions, and `R` for `T-start`. -/
theorem pairing_price (j : ℕ) :
    ∃ P : ℝ, ∀ {A T L s}, Family A T L s → ∀ {R}, RunBounds (fee j) R A T s →
      ∀ {u : Θ → Field ℂ} {N} {θ}, θ ∈ A →
        (∀ x : V 4, x 0 ∈ Icc (T-L) T → Price j (uncurry u) (θ, x) N) →
        Price j (fun z => pairing T (s z) (u z)) θ (P * N * R^(2*j+2)) := by
  let F : ℝ := j.factorial
  let d : ℝ := 2^j
  let k := d*2+1
  refine ⟨d*2*F*‖charge‖*d*F*k^j, ?_⟩
  intro A T L s h R hr u N θ e w
  have ex := subset_closure e
  have r1 := hr.one_le
  have id := Price.self (k := j) r1 (hr.param θ e)
  have curve (t) (ht : t ∈ Icc (s θ).start T) :
      Price j (fun q : Θ × ℝ => line (s q.1) (u q.1) q.2) (θ, t)
        (‖charge‖ * (d*R*(F*N*R^j))) := by
    have p : Price j (fun q : Θ × ℝ => (s q.1).path q.2) (θ, t) R :=
      ⟨lower (h.path θ ex t ht) j, (jnorm_mono (fee_ge j)).trans (hr.path θ e t ht)⟩
    have a : Price j (fun q : Θ × ℝ => (s q.1).amt q.2) (θ, t) R :=
      ⟨lower (h.amt θ ex t ht) j, (jnorm_mono (fee_ge j)).trans (hr.amt θ e t ht)⟩
    have ww := w ((s θ).path t)
      (by rw [h.time θ ex t ht]; exact ⟨(h.le θ ex).1.trans ht.1, ht.2⟩)
    have c := a.charged (Price.comp ww ((id.left t).prod p))
    rw [max_self, max_eq_right r1] at c
    exact c
  let b (z) := (s z).start
  let span (z) := T - b z
  have pb : Price j b θ R := ⟨lower (h.start θ ex) j,
    (jnorm_mono (fee_ge j)).trans (hr.start θ e)⟩
  have ps : Price j span θ (2*R) := by
    unfold span
    rw [two_mul]
    exact ⟨contDiffAt_const.sub pb.cd, (jnorm_sub contDiffAt_const pb.cd).trans
      (add_le_add ((jnorm_const ..).trans_le hr.horizon) pb.jn)⟩
  let time (q : Θ × ℝ) := span q.1 * q.2 + b q.1
  have rk : R ≤ k*R := le_mul_of_one_le_left (zero_le_one.trans r1)
    (le_add_of_nonneg_left (by unfold d; positivity))
  let cc := ‖charge‖ * (d*R*(F*N*R^j))
  let integrand z r := line (s z) (u z) (time (z, r))
  have pay (r) (er : r ∈ Icc (0:ℝ) 1) :
      Price j (uncurry integrand) (θ, r) (F*cc*(k*R)^j) := by
    have rr := Price.self (k := j) (x := r) le_rfl ((Real.norm_of_nonneg er.1).trans_le er.2)
    have tm : Price j time (θ, r) (k*R) :=
      (((ps.left r).smul (rr.right θ)).add (pb.left r)).up
        (by unfold k d; exact le_of_eq (by ring))
    have span0 : 0 ≤ span θ := sub_nonneg.mpr (h.le θ ex).2
    have ht : span θ * r + b θ ∈ Icc (s θ).start T :=
      ⟨le_add_of_nonneg_left (mul_nonneg span0 er.1),
        (add_le_add (mul_le_of_le_one_right span0 er.2) le_rfl).trans_eq
          (sub_add_cancel ..)⟩
    have c := Price.comp (x := (θ, r)) (f := fun z => (z.1, time z))
      (curve (time (θ, r)) ht) ((id.left r).prod tm)
    rw [max_eq_right rk, max_eq_right (r1.trans rk)] at c
    exact c
  have eq : (fun z => pairing T (s z) (u z)) =
      (fun z => span z • ∫ r in (0:ℝ)..1, integrand z r) := by
    funext z
    dsimp only [integrand, time]
    rw [intervalIntegral.smul_integral_comp_mul_add, mul_zero, zero_add, mul_one]
    unfold span
    rw [sub_add_cancel]
    rfl
  rw [eq]
  exact (ps.smul (integrate pay)).up (by
    rw [mul_pow k, pow_add, pow_mul' R]
    unfold cc
    change d * _ * _ ≤ _
    exact le_of_eq (by ring))

def inflation (M : ℝ) := max M (‖tint (K := ℝ)‖ * M)

/-- Prepare the hypotheses for joint regularity, paying also for
complexification. Periodization locally costs nothing (translation). -/
theorem series {M} {f u : Θ → Field ℂ}
    (ho : IsOpen A) (q : CoeffFamily A Q) (hl : 0 ≤ L)
    (qb : CoeffBounds (fee j) M A (Icc (T-L-1) (T+1)) Q)
    (h : ∀ θ ∈ A, Test (room T) (f θ) ∧ Returns (C (Q θ)) T (f θ) (u θ))
    (hc : ContDiffOn ℝ ∞ (uncurry f) (A ×ˢ univ))
    (hf : ∀ θ ∈ A, ∀ x, jnorm (fee j) (uncurry f) (θ, x) ≤ 1) :
    Series j A T L (fun θ => C (Q θ)) (fun θ => roll (f θ)) u (inflation M) := by
  have cd θ (e : θ ∈ A) := q.smooth θ (subset_closure e)
  have e {θ} (he : θ ∈ A) (x : V 4) :
      uncurry (fun θ => roll (f θ)) =ᶠ[𝓝 (θ, x)]
        (fun z => uncurry f (z + (0, zg (mark x)))) := by
    filter_upwards [continuous_fst.continuousAt.eventually (ho.mem_nhds he),
      continuous_snd.continuousAt.eventually (roll_near (F := Ten ℂ) x)] with z hz hw
    change roll (f z.1) z.2 = f (z.1 + 0) (z.2 + _)
    rw [add_zero]
    exact hw _ (test_supported (h _ hz).1)
  refine ⟨ho, hl, fun θ he => good (q.windy θ (subset_closure he)),
    fun _ he => (h _ he).2.toSol, fun _ he _ hx => (h _ he).2.zero _ hx.le,
    fun z hz => ((tint (K := ℝ)).contDiff.contDiffAt.comp _ (cd _ hz.1 z.2)).contDiffWithinAt,
    ?_, ?_⟩
  · rintro ⟨θ, x⟩ hx
    have d := hc.contDiffAt ((ho.prod isOpen_univ).mem_nhds
      (show (θ, x) + (0, zg (mark x)) ∈ A ×ˢ univ from
        ⟨show θ + 0 ∈ A by rw [add_zero]; exact hx.1, trivial⟩))
    exact ((d.comp (f := fun z => z + (0, zg (mark x))) (θ, x)
      (contDiffAt_id.add contDiffAt_const)).congr_of_eventuallyEq (e hx.1 x)).contDiffWithinAt
  · intro θ he x hx
    have cp := (jnorm_clm_comp (tint (K := ℝ)) (lower (cd θ he x) (fee j))).trans
      ((mul_le_mul_of_nonneg_left (qb.jets θ he x hx)
        (norm_nonneg (tint (K := ℝ)))).trans (le_max_right M _))
    have det := inv_anti₀ (zero_lt_one.trans_le qb.one_le)
      (show M ≤ inflation M from le_max_left ..)
    refine ⟨cp, ?_,
      det.trans (qb.det θ he x hx)⟩
    rw [jnorm_congr (e he x), jnorm_comp_add_right, Prod.mk_add_mk, add_zero]
    exact hf _ he _

section
variable [TorAPI] [Ground.RegAPI] [PhaseAPI] [BasicTorAPI] [WaveWPAPI] [FinitePropagation]

theorem crude (j M) : ∃ B, 0 ≤ B ∧ ∀ {A Q T L s}, IsOpen A →
    CoeffFamily A Q → Family A T L s → 0 ≤ L →
    CoeffBounds (fee j) M A (Icc (T-L-1) (T+1)) Q →
    ∀ {K}, IsCompact K → K ⊆ room T →
    ∀ {R c D : ℝ}, RunBounds (fee j) R A T s →
    |c| * (Real.exp (B * (1+L)) * R^(2*j+2)) ≤ D →
    Scene.Estimate A K (fun θ f => c • field (Q θ) T (s θ) f) j (fee j) D := by
  by_cases hm : 0 < M
  swap
  · exact ⟨0, le_rfl, fun _ _ _ _ h => (hm (zero_lt_one.trans_le h.one_le)).elim⟩
  obtain ⟨P, p⟩ := pairing_price j
  obtain ⟨B, hB, w⟩ := joint ℂ Θ j (show 0 < inflation M from hm.trans_le (le_max_left ..))
  refine ⟨|P|+B, by positivity, ?_⟩
  intro A Q T L s ho q h hl qb K hk hs R c D hr hc g cd supp jets
  let f := Function.curry g
  let u θ := back (C (Q θ)) T (f θ)
  have ok θ (e : θ ∈ A) : Test (room T) (f θ) ∧ Returns (C (Q θ)) T (f θ) (u θ) := by
    have test : Test (room T) (f θ) :=
      ⟨cd.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => ⟨e, trivial⟩),
        hk.of_isClosed_subset (isClosed_tsupport _) (supp θ e), (supp θ e).trans hs⟩
    exact ⟨test, back_ok (good (q.windy _ (subset_closure e))) test⟩
  have charged := w (series ho q hl qb ok cd jets)
  have total θ (e : θ ∈ A) :
      Price j (fun z => c • field (Q z) T (s z) (f z)) θ D := by
    have eq : (fun z => c • field (Q z) T (s z) (f z)) =ᶠ[𝓝 θ]
        (fun z => c • pairing T (s z) (u z)) := by
      filter_upwards [ho.mem_nhds e] with z ez
      rw [field_eq (q.windy _ (subset_closure ez)) (h.runs ez) (ok _ ez).2]
    have b := (p h hr (u := u) e (fun x hx => ⟨(charged θ e x hx).1, (charged θ e x hx).2⟩)).scale c
    exact ⟨b.cd.congr_of_eventuallyEq eq, (jnorm_congr eq).trans_le (b.jn.trans (le_trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right (le_abs_self P) (Real.exp_pos _).le).trans
          (absorb (abs_nonneg _) (le_add_of_nonneg_right hl)))
        (pow_nonneg (zero_le_one.trans hr.one_le) _)) (abs_nonneg _)) hc))⟩
  exact ⟨fun θ e => (total θ e).cd.contDiffWithinAt, fun θ e => (total θ e).jn⟩

end

theorem coeff_high (ho : IsOpen A) (hk : IsCompact (closure A)) (h : CoeffFamily A Q)
    (k a b) : ∃ M, CoeffBounds k M A (Icc a b) Q := by
  let D := closure A ×ˢ {y : V 4 | rad (sp y) ≤ 1 ∧ y 0 ∈ Icc a b}
  have hd : IsCompact D := hk.prod (compact_cylinder ..)
  have c : ∀ z ∈ D, ContDiffAt ℝ ∞ (uncurry Q) z :=
    fun _ e => h.smooth _ e.1 _
  have d θ (e : θ ∈ closure A) x : 0 < |(Q θ x).a.det| :=
    abs_pos.mpr ((h.windy _ e).good x).1.det_ne
  have c' : ContinuousOn (fun z => |(Q z.1 z.2).a.det|) D :=
    continuous_fst.matrix_det.abs.comp_continuousOn
      (show ContinuousOn (uncurry Q) D from
        fun _ e => (c _ e).continuousAt.continuousWithinAt)
  obtain ⟨P, p⟩ := compact_price k hd c
  obtain ⟨R, r⟩ := hd.exists_bound_of_continuousOn
    (c'.inv₀ (fun _ e => (d _ e.1 _).ne'))
  have mem θ (e : θ ∈ A) (x : V 4) (hx : x 0 ∈ Icc a b) :
      (θ, rep x) ∈ D := ⟨subset_closure e, rep_rad x, by simpa⟩
  have per θ (e : θ ∈ A) := (weather_iff.mpr (h.windy _ (subset_closure e))).per
  refine ⟨max 1 (max P R), le_max_left .., ?_, ?_⟩
  · intro θ e x hx
    have eq : uncurry Q =ᶠ[𝓝 (θ, x)] (fun z => uncurry Q (z + (0, zg (mark x)))) := by
      filter_upwards [continuous_fst.continuousAt.eventually (ho.mem_nhds e)] with z hz
      change _ = Q (z.1+0) _
      rw [add_zero]; exact (per _ hz _ _).symm
    rw [jnorm_congr eq, jnorm_comp_add_right, Prod.mk_add_mk, add_zero]
    exact (p _ (mem θ e x hx)).jn.trans (le_max_of_le_right (le_max_left ..))
  · intro θ e x hx
    rw [inv_le_comm₀ (by positivity) (d _ (subset_closure e) _),
      ← per θ e x (mark x)]
    exact ((le_abs_self _).trans (r _ (mem θ e x hx))).trans
      (le_max_of_le_right (le_max_right ..))

theorem run_high (hk : IsCompact (closure A)) (h : Family A T L s)
    (k) : ∃ R, RunBounds k R A T s := by
  let D := {z : Θ × ℝ | z.1 ∈ closure A ∧ z.2 ∈ Icc (s z.1).start T}
  have sub : D ⊆ closure A ×ˢ Icc (T-L) T :=
    fun _ e => ⟨e.1, (h.le _ e.1).1.trans e.2.1, e.2.2⟩
  have cd : IsClosed D := by
    refine isClosed_iff_frequently.mpr fun z hz => ?_
    have mem := isClosed_iff_frequently.mp (isClosed_closure.prod isClosed_Icc) z
      (hz.mono fun _ e => sub e)
    refine ⟨mem.1, ?_, mem.2.2⟩
    have c : ContinuousAt (fun z : Θ × ℝ => (s z.1).start) z :=
      (h.start _ mem.1).continuousAt.comp continuous_fst.continuousAt
    exact le_of_tendsto_of_tendsto_of_frequently c continuous_snd.continuousAt
      (hz.mono (fun _ e => e.2.1))
  have hd := (hk.prod isCompact_Icc).of_isClosed_subset cd sub
  obtain ⟨P, p⟩ := compact_price k hk h.start
  obtain ⟨S, w⟩ := compact_price k hd (fun z e => h.path _ e.1 _ e.2)
  obtain ⟨M, m⟩ := compact_price k hd (fun z e => h.amt _ e.1 _ e.2)
  obtain ⟨N, n⟩ := hk.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨R, r⟩ := (show ( {1, |T|, P, S, M, N} : Set ℝ ).Finite from by simp).bddAbove
  exact ⟨R, r (by simp), fun _ e => (n _ (subset_closure e)).trans (r (by simp)), r (by simp),
    fun _ e => (p _ (subset_closure e)).jn.trans (r (by simp)),
    fun θ e t ht => (w (θ, t) ⟨subset_closure e, ht⟩).jn.trans (r (by simp)),
    fun θ e t ht => (m (θ, t) ⟨subset_closure e, ht⟩).jn.trans (r (by simp))⟩

end Crude

/-- Weak retarded fields and smooth retarded solves. -/
public theorem provide [TorAPI] [Ground.RegAPI] [PhaseAPI] [BasicTorAPI] [WaveWPAPI]
    [FinitePropagation] : Volley.API := by
  refine Volley.API.of_laws (d := ⟨lens, field⟩) ⟨volley_cost, solves, answers,
    adj_windy, adj_sharp, lens_tools, shift_field, lens_field, crude, ?_⟩
  intro A Q T L s c ho hk q h hl K k sub j
  obtain ⟨M, m⟩ := coeff_high ho hk q (fee j) (T-L-1) (T+1)
  obtain ⟨R, r⟩ := run_high hk h (fee j)
  obtain ⟨B, _, w⟩ := crude j M
  exact ⟨_, w ho q h hl m k sub r le_rfl⟩

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Signal.Volley.Engine.provide

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Signal.Volley.Engine
