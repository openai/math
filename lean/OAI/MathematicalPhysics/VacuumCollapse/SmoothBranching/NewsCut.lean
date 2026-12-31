module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.News.NewsControl
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.G.Integral
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.News.NewsPowerAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import Mathlib.Data.Set.Finite.List
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear

/-!
# Chopping both tails of the news

Instead of cutting off the news and adding a compact correction to its
memory, here we cut off the primitive that vanishes at the end in
question. That leaves memory unchanged. For data quiet at one end, we
show exact agreement of shear throughout a given interval about the quiet
end as soon as the chopping radius is large enough. The symbol estimates
for primitives give control of approximation in the news seminorms.

Shared between pulse approximation, cutting a quiet reference solution
while preserving a portion of cylinder data, and the equal-power cube.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

noncomputable section

section
namespace NP.G.Flux
open SmoothBranching.Extensions

open _root_.Filter News News.Power Ultra _root_.Set MeasureTheory
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

/-! ## Removing an end -/

def mask (R : ℝ) (p : V 4) : ℝ := Real.smoothTransition (p 0 / R - 1)

def tail (R : ℝ) (f : News) : News := mask R • earlyIntegral f

/-- Time derivative of `tail`, wherever it matters. -/
def loss (R : ℝ) (f : News) : News :=
  pd 0 (mask R) • earlyIntegral f + mask R • f

def shorten (R : ℝ) (f : News) : News := f - loss R f

variable {f : News} {p : V 4} {R a b : ℝ} {n : V 3}

lemma mask_cd (R) : ContDiff ℝ ∞ (mask R) :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

lemma mask_zero (hR : 1 ≤ R) (hp : p 0 < R) : mask R =ᶠ[𝓝 p] fun _ => 0 :=
  ((continuous_apply 0).continuousAt.eventually (ge_mem_nhds hp)).mono fun _ hq =>
    Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr
      ((div_le_one (zero_lt_one.trans_le hR)).mpr hq))

lemma mask_one (hR : 1 ≤ R) (hp : 2*R < p 0) : mask R =ᶠ[𝓝 p] fun _ => 1 := by
  refine ((continuous_apply 0).continuousAt.eventually (le_mem_nhds hp)).mono fun q hq => ?_
  exact Real.smoothTransition.one_of_one_le (le_sub_iff_add_le.mpr
    ((le_div_iff₀ (zero_lt_one.trans_le hR)).mpr (by rwa [one_add_one_eq_two])))

lemma loss_constant {c : ℝ} (he : mask R =ᶠ[𝓝 p] fun _ => c) :
    loss R f p = c • f p := by
  rw [loss, Pi.add_apply, Pi.smul_apply', Pi.smul_apply', he.pd_eq, pd_const,
    he.self_of_nhds, zero_smul, zero_add]

lemma same (hR : 1 ≤ R) (hp : p 0 < R) : shorten R f p = f p := by
  rw [shorten, Pi.sub_apply, loss_constant (mask_zero hR hp), zero_smul, sub_zero]

lemma off (hR : 1 ≤ R) (hp : 2*R < p 0) : shorten R f p = 0 := by
  rw [shorten, Pi.sub_apply, loss_constant (mask_one hR hp), one_smul, sub_self]

lemma Symbol.smooth_shorten (h : Has a a f) (ha : 2 ≤ a) (hf : Smooth f) :
    Smooth (shorten R f) := by
  refine hf.sub (Smooth.add ?_ (hf.smul' (fun _ _ => (mask_cd R).contDiffAt) (fun _ => rfl)))
  refine (h.smooth_early ha hf).smul' (fun _ _ => (mask_cd R).contDiffAt.pd 0 le_rfl) fun p => ?_
  have e (t : ℝ) (n) := (hasDerivAt_tx_left
    ((mask_cd R).differentiable (by decide) (tx t n))).deriv
  conv_lhs => rw [← tx_sp p]
  rw [← e, ← e]
  rfl

lemma differentiates (h : FlowAt f p) : pd 0 (tail R f) p = loss R f p := by
  rw [tail, pd_smul ((mask_cd R).differentiable (by decide) _) h.diff, h.time]
  rfl

section

variable {R : Hy ℝ} {f : Hy News}

/-- Symbol estimates, including vanishing to all orders at the late end. -/
lemma mask_symbol (hR : Ev (1 ≤ R)) : Symbol 0 b 1 (mask R) := by
  intro p _
  have hp : Ev (0 < R) := hR.mono fun hr => zero_lt_one.trans_le hr
  rcases ev_or.mp (.of_forall (lt_or_ge (p 0) R)) with hz | hz
  · exact AllJetAt.zero.congr ((hR.and hz).mono fun h =>
      (mask_zero h.1 h.2).comp_tendsto (window_lim _))
  have hn : Ev (0 ≤ p 0) := (hp.and hz).mono fun h => h.1.le.trans h.2
  refine AllJetAt.mono (A := 1) ?_ (.of_ev_eq (hn.mono fun h => by simp [wt, h]))
  rcases ev_or.mp (.of_forall (lt_or_ge (2*R) (p 0))) with h | h
  · exact (AllJetAt.const (Budget.bound_base.mpr (.const _))).congr ((hR.and h).mono fun h =>
      (mask_one h.1 h.2).comp_tendsto (window_lim _))
  -- In the transition band the rescaled window has bounded slope and offset.
  apply AllJetAt.comp_centered (f := fun y => window p y 0 / R - 1)
    (g := Real.smoothTransition)
  · refine .of_compact (s := Icc 0 1) isCompact_Icc (fun _ _ => Real.smoothTransition.contDiffAt) ?_
    filter_upwards [hp, hz, h] with _ hp hz h
    rw [window_zero]
    exact ⟨sub_nonneg.mpr ((one_le_div hp).mpr hz), sub_le_iff_le_add.mpr
      ((div_le_iff₀ hp).mpr (by rwa [one_add_one_eq_two]))⟩
  · have slope : step (p 0) 0 / R ≲ 1 := by
      refine bound_one_iff.mpr ⟨3, ?_⟩
      filter_upwards [hp, hR, hn, h] with _ hp hR hn h
      rw [abs_of_pos (div_pos step_pos hp), step, ite_eq_left rfl, abs_of_nonneg hn]
      exact (div_le_iff₀ hp).mpr (by linarith)
    have j : AllJetAt .base 1 (fun y : V 4 => y) 0 :=
      .id (by simp only [norm_zero]; exact .zero)
    have d := (j.apply 0).const_smul (Budget.bound_base.mpr slope)
    simp only [one_mul, smul_eq_mul] at d
    refine d.congr (.of_forall (.of_forall fun y => ?_))
    dsimp only
    rw [window_zero, sub_sub_sub_cancel_right, ← sub_div, window,
      add_sub_cancel_left, div_mul_eq_mul_div]

lemma Symbol.tail' (h : Symbol a a 1 f) (ha : 2 ≤ a) (hR : Ev (1 ≤ R)) :
    Symbol (a-1) (a-1) 1 (tail R f) := by
  simpa only [zero_add, add_zero] using!
    (mask_symbol (b := a-1) hR).smul (h.integrate (pair_eq ha))

lemma Symbol.loss' (h : Symbol a a 1 f) (ha : 2 ≤ a) (hR : Ev (1 ≤ R)) :
    Symbol a a 1 (loss R f) := by
  have d := (h.tail' ha hR).deriv 0
  simp only [charge, ite_true, sub_add_cancel] at d
  exact d.congr_ev ((h.flows (pair_eq ha)).mono fun h p hp => (differentiates (h p hp)).symm)

lemma Symbol.shorten' (h : Symbol a a 1 f) (ha : 2 ≤ a) (hR : Ev (1 ≤ R)) :
    Symbol a a 1 (shorten R f) :=
  h.sub (h.loss' ha hR)

end

lemma Symbol.memory_shorten (h : Has a a f) (ha : 2 ≤ a) (hR : 1 ≤ R)
    (hn : n ∈ ring3) : memory (shorten R f) n = memory f n := by
  have s := h.tail' ha (.of_forall hR)
  have i := (h.loss' ha (.of_forall hR)).integrable ha hn
  have pos : 0 < a-1 := by linarith
  have d t : HasDerivAt (fun t => tail R f (tx t n)) (loss R f (tx t n)) t := by
    have m := ring_tx t hn
    rw [← differentiates (h.flow (pair_eq ha) m)]
    exact hasDerivAt_tx_left (s.diffAt m)
  unfold memory shorten
  simp only [Pi.sub_apply]
  rw [integral_sub (h.integrable ha hn) i,
    integral_of_hasDerivAt_of_tendsto d i (s.bot pos hn) (s.top pos hn), sub_self, sub_zero]

lemma quiet (h : ∀ t, p 0 ≤ t → f (tx t (sp p)) = 0) :
    shorten R f p = 0 := by
  have i : earlyIntegral f p = 0 := by
    rw [← tx_sp p, earlyIntegral_tx]
    rw [setIntegral_congr_fun measurableSet_Ioi (show EqOn _ 0 _ from
      fun t ht => h t (le_of_lt ht))]
    simp
  have z := h _ le_rfl
  rw [tx_sp] at z
  simp [shorten, loss, i, z]

/-! ## Shorten on both ends -/

/-- Chop by removing both ends at scale `R`. -/
public def cut (R : ℝ) (f : News) : News :=
  shorten R (shorten R f ∘ flipTime) ∘ flipTime

lemma smooth_flip (hf : Smooth f) : Smooth (f ∘ flipTime) where
  angular p hp := by
    have e : sp (flipTime p) = sp p := sp_tx ..
    have m : flipTime p ∈ cyl := by change sp _ ∈ sky; rw [e]; exact hp
    have c : ContDiffAt ℝ ∞ flipTime p :=
      (contDiffAt_apply ..).neg.tx contDiff_sp.contDiffAt
    refine angular_at ((hf.angular _ m).cd.comp p c) ?_
    rw [← e]
    exact smooth_mem hf m
  degree p := by simpa [flipTime] using hf.degree (flipTime p)
  zero u := by simp [flip_tx, hf.zero]

lemma memory_flip (f : News) (n) :
    memory (f ∘ flipTime) n = memory f n := by
  simp only [memory, Function.comp_apply, flip_tx]
  exact (Measure.measurePreserving_neg volume).integral_comp measurableEmbedding_neg
    (fun t => f (tx t n))

lemma back (hR : 1 ≤ R) (hp : -p 0 < R) : cut R f p = shorten R f p := by
  rw [cut, Function.comp_apply, same hR hp, Function.comp_apply]
  simp [flipTime, tx_sp]

public lemma cut_same (hR : 1 ≤ R) (hp : |p 0| < R) : cut R f p = f p := by
  rw [back hR ((neg_le_abs _).trans_lt hp), same hR ((le_abs_self _).trans_lt hp)]

public lemma cut_compact (hR : 1 ≤ R) (f : News) : CompactTime (cut R f) := by
  refine ⟨2*R+1, fun p hp => ?_⟩
  rcases lt_abs.mp ((lt_add_one _).trans_le hp) with h | h
  · rw [back hR (by linarith), off hR h]
  · exact off (p := flipTime p) hR h

/-- Full rate, uniformly even for an infinite chop radius. -/
public lemma Symbol.cut' {f : Hy News} {R : Hy ℝ}
    (h : Symbol a a 1 f) (ha : 2 ≤ a) (hR : Ev (1 ≤ R)) :
    Symbol a a 1 (cut R f) :=
  ((h.shorten' ha hR).flip.shorten' ha hR).flip

public lemma Symbol.memory_cut (h : Has a a f) (ha : 2 ≤ a) (hR : 1 ≤ R)
    (hn : n ∈ sky) : memory (cut R f) n = memory f n := by
  have m := sky_ring hn
  rw [cut, memory_flip, (h.shorten' ha (.of_forall hR)).flip.memory_shorten ha hR m,
    memory_flip, h.memory_shorten ha hR m]

public lemma Symbol.pulse (h : Has a a f) (ha : 2 ≤ a) (hf : Smooth f) (hR : 1 ≤ R) :
    Schwartz (cut R f) := by
  have k := (h.shorten' ha (.of_forall hR)).flip
  refine Smooth.schwartz ?_ (cut_compact hR _)
  exact smooth_flip (k.smooth_shorten ha (smooth_flip (h.smooth_shorten ha hf)))

/-! ### Data with a quiet end -/

public lemma cut_quiet (hR : 1 ≤ R) (hu : a ≤ R)
    (hf : ∀ p ∈ cyl, p 0 < a → f p = 0)
    (p) (hp : p ∈ cyl) (ht : p 0 < a) : cut R f p = 0 := by
  apply quiet (p := flipTime p)
  intro t (h : -p 0 ≤ t)
  have h' : -t < a := (neg_le.mp h).trans_lt ht
  simp only [Function.comp_apply, flip_tx, show sp (flipTime p) = sp p from sp_tx ..]
  rw [same hR (show (tx (-t) (sp p)) 0 < R from h'.trans_le hu)]
  exact hf _ (by change sp _ ∈ sky; rw [sp_tx]; exact hp) h'

lemma Symbol.dataS_late (h : Has a a f) (ha : 2 ≤ a) (hn : n ∈ sky) (t : ℝ) :
    dataS f (tx t n) =
      (2 : ℝ)⁻¹ • (memory f n - ∫ v in Iic t, f (tx v n)) := by
  have i := h.integrable ha (sky_ring hn)
  rw [dataS_tx, memory,
    ← intervalIntegral.integral_Iic_add_Ioi (b := t) i.integrableOn i.integrableOn,
    add_sub_cancel_left]

/-- Exact agreement on a given late interval, including shear memory. -/
public lemma Symbol.dataS_cut (h : Has a a f) (ha : 2 ≤ a)
    (hf : ∃ t, ∀ p ∈ cyl, p 0 < t → f p = 0) (T : ℝ) :
    ∀ᶠ R in atTop, ∀ p ∈ cyl, p 0 ≤ T → dataS (cut R f) p = dataS f p := by
  obtain ⟨t, ht⟩ := hf
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop t,
      eventually_gt_atTop (-t), eventually_gt_atTop T] with R hR hu hl hT p hp hpt
  have hn : sp p ∈ sky := hp
  rw [← tx_sp p, (h.cut' ha (.of_forall hR)).dataS_late ha hn,
    h.dataS_late ha hn, h.memory_cut ha hR hn]
  congr 2
  apply setIntegral_congr_fun measurableSet_Iic
  intro x (hx : x ≤ p 0)
  rcases lt_or_ge x t with hxt | hxt
  · have m : tx x (sp p) ∈ cyl := by change sp _ ∈ sky; rwa [sp_tx]
    exact (cut_quiet hR hu ht _ m hxt).trans (ht _ m hxt).symm
  · exact cut_same hR (show |x| < R by rw [abs_lt]; constructor <;> linarith)

/-! ## Approximation estimates -/

/-- Away from the central interval the time weight can be traded for
a gain in the uniform scale. -/
public lemma Symbol.away {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Hy (V 4 → F)} {R : Hy ℝ} (h : Symbol a a 1 g) (hb : b ≤ a) (hR : Ev (1 ≤ R))
    (hz : Ev (∀ p : V 4, |p 0| < R → g p = 0)) :
    Symbol b b (R ^ (b - a)) g := by
  intro p hp
  rcases ev_or.mp (.of_forall (lt_or_ge |p 0| R)) with hh | hh
  · refine AllJetAt.zero.congr ?_
    filter_upwards [hz, hh] with _ hz hh
    have m := (continuous_apply 0).abs.continuousAt.eventually (gt_mem_nhds hh)
    exact (window_lim _).eventually (m.mono hz)
  specialize h p hp
  simp only [one_mul] at h
  refine h.mono (.of_le (.of_forall wt_pos.le) ?_)
  filter_upwards [hR, hh] with _ hR hh
  have e : wt a a (p 0) = (1 + |p 0|) ^ (b - a) * wt b b (p 0) := by
    rw [wt, wt, ← Real.rpow_add (by positivity), ite_self, ite_self, sub_add_eq_add_sub,
      add_neg_cancel, zero_sub]
  rw [e]
  refine mul_le_mul_of_nonneg_right ?_ wt_pos.le
  exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hR)
    (hh.trans (le_add_of_nonneg_left zero_le_one)) (sub_nonpos.mpr hb)

lemma Symbol.control {g : Hy News} {s : Hy ℝ} (h : Symbol a a s g)
    (hs : s ≺ 1) (k : ℕ) {ε : ℝ} (he : 0 < ε) : Ev (Control k a g ε) := by
  apply (List.finite_length_le _ k).eventually_all.mpr
  intro l hl; clear hl
  have d : Symbol (a + l.count 0) (a + l.count 0) s (pds l g) := by
    induction l with
    | nil => simpa
    | cons i l ih =>
      simpa [pds_cons, charge, List.count_cons, add_assoc] using ih.deriv i
  obtain ⟨C, hc, _, hC⟩ := d.uniform
  filter_upwards [hC, (near_zero_iff.mpr (hc.trans_strict hs)).eventually (ge_mem_nhds he)]
    with _ hC hc p hp
  have b := (norm_le_jnorm ..).trans (hC _ (sub_annulus hp)).2
  rw [wt, ite_self, Real.rpow_neg (by positivity)] at b
  exact ((le_mul_inv_iff₀ (by positivity)).mp b).trans hc

public lemma Symbol.approx (h : Has a a f) (ha : 2 ≤ a) (k : ℕ) (hb : b < a)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ R in atTop, Control k b (cut R f - f) ε := by
  refine eventually_iff_near.mpr fun R hr => ?_
  have hR := near_atTop.mp hr 1
  have d := ((h.cut' ha hR).sub h).away hb.le hR (hR.mono fun hR p hp =>
    sub_eq_zero.mpr (cut_same hR hp))
  refine d.control (near_zero_iff.mp ?_) k he
  have l := tendsto_rpow_neg_atTop (sub_pos.mpr hb)
  rw [neg_sub] at l
  exact l.comp hr

public lemma rapid {f : News} (h : Schwartz f) (a) : Has a a f :=
  initial h.toSmooth (fun k => h.rapid k _)

/-- Schwartz approximation by pulses preserving memory. The rate adjusts to
any requested seminorm without changing the cutting procedure. -/
public lemma chop (h : Schwartz f) :
    ∃ g : ℕ → News, (∀ i, Schwartz (g i) ∧ CompactTime (g i) ∧
      ∀ n ∈ sky, memory (g i) n = memory f n) ∧
      ∀ k w ε, 0 < ε → ∀ᶠ i in atTop, Control k w (g i - f) ε := by
  let R (i : ℕ) := max 1 (i : ℝ)
  have t : Tendsto R atTop atTop :=
    tendsto_atTop_mono (fun _ => le_max_right ..) tendsto_natCast_atTop_atTop
  refine ⟨fun i => cut (R i) f, fun i => ?_, fun k w _ he => ?_⟩
  · have r : 1 ≤ R i := le_max_left ..
    exact ⟨(rapid h _).pulse le_rfl h.toSmooth r, cut_compact r _,
      fun _ => (rapid h _).memory_cut le_rfl r⟩
  · exact t.eventually ((rapid h _).approx (le_max_left ..) k
      ((lt_add_one w).trans_le (le_max_right ..)) he)

/-! ## Energy cost -/

public lemma Symbol.flux {F G : Hy News}
    (hf : Symbol a a 1 F) (hg : Symbol b b 1 G) :
    Symbol (a+b) (a+b) 1 (fun p => fluxPair (F p) (G p)) := by
  have h : Symbol (a+b) (a+b) 1 (fun p => ∑ i, ∑ j, F p i j * G p i j) :=
    .sum fun i => .sum fun j => (hf.entry i j).mul (hg.entry i j)
  intro p hp
  simpa only [one_mul] using! (h p hp).const_smul (c := 1/8) (.const _)

public lemma Symbol.energy_cd (h : Has 4 4 f) (hn : n ∈ sky) :
    ContDiffAt ℝ ∞ (energy f) n := by
  have t : Has 0 0 (energy f ∘ sp) := (h.flux h).total (by norm_num)
  simpa only [Function.comp_def, sp_tx] using
    (t.cd (ring_tx 0 (sky_ring hn))).comp n (ContDiffAt.tx contDiffAt_const contDiffAt_id)

lemma Symbol.tends {s : Hy ℝ} {g : Hy (V 4 → ℝ)}
    (h : Symbol 0 0 s g) (hs : s ≺ 1) (hp : p ∈ annulus) :
    TendsCAt ∞ uf @g 0 p := by
  apply TendsCAt.infty
  intro k
  refine TendsCAt.of_near_jet contDiffAt_const fun v hv => ?_
  have d := h.normal (hv.ev (open_annulus.eventually_mem hp)) k
  simp [wt] at d
  refine ⟨d.cd, fun j hj => ?_⟩
  rw [iteratedFDeriv_zero, Pi.zero_apply]
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (near_zero_iff.mpr
    ((Budget.bound_base.mp (d.iter (.of_forall (by exact_mod_cast hj)))).trans_strict hs))

/-- The energy deficit is small even compared with a charge move of size
`1/R`. Indeed it is the integral of a symbol of order of decay eight
supported off the central interval. Trade two orders for a quadratic
gain before integrating. -/
public lemma Symbol.cost (h : Has 4 4 f) (hn : n ∈ sky) :
    TendsCAt ∞ atTop
      (fun R n => R * (energy f n - energy (cut R f) n)) 0 n := by
  refine TendsCAt.of_near contDiffAt_const fun R hr => ?_
  have hR := near_atTop.mp hr 1
  have c := h.cut' (by norm_num) hR
  have d := ((h.flux h).sub (c.flux c)).away (b := 6) (by norm_num) hR (hR.mono fun hR p hp =>
    sub_eq_zero.mpr (by rw [cut_same hR hp]))
  have t : Symbol 0 0 (R ^ ((6:ℝ)-(4+4)))
      ((energy f - energy (cut R f)) ∘ sp) := by
    refine (d.total (by norm_num)).congr_ev ?_
    filter_upwards [(h.flux h).integrable_ev (by norm_num),
      (c.flux c).integrable_ev (by norm_num)] with _ i j p hp
    exact (integral_sub (i _ hp) (j _ hp)).symm
  have t' : Symbol 0 0 R⁻¹ (fun p => R * (energy f (sp p) - energy (cut R f) (sp p))) := by
    intro p hp
    refine ((t p hp).const_smul (c := R) .rfl).mono (.of_ev_eq ?_)
    filter_upwards [hR] with _ hr
    have pR := zero_lt_one.trans_le hr
    nth_rw 1 [← Real.rpow_one R]
    rw [← mul_assoc, ← Real.rpow_add pR, show (1:ℝ)+(6-(4+4)) = -1 by norm_num,
      Real.rpow_neg pR.le, Real.rpow_one]
  have l := t'.tends (near_zero_iff.mp (tendsto_inv_atTop_zero.comp hr))
    (ring_tx 0 (sky_ring hn))
  have z : ContDiffAt ℝ ∞ (tx 0) n := contDiffAt_const.tx contDiffAt_id
  simpa only [sp_tx] using! z.tendsCAt.andThen l

end NP.G.Flux
end

/-! ## Nonempty open balls; pulse density -/

namespace News

open Filter Set NP.G.Flux
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

public lemma OpenAtOrder.dense {k} {s} (h : OpenAtOrder k s) : PulseDense s := by
  intro f hf
  obtain ⟨g, hg, t⟩ := chop (h.schwartz f hf)
  obtain ⟨ε, he, hε⟩ := h.contains f hf
  obtain ⟨i, hi⟩ := eventually_atTop.mp (t k 3.9 ε he)
  refine ⟨fun n => g (i + n), fun n =>
    ⟨hε _ (hg _).1 (hi _ (Nat.le_add_right ..)), (hg _).2.1⟩, ?_⟩
  have l : Tendsto (fun n => i + n) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_add_left ..) tendsto_id
  exact fun k w ε he => l.eventually (t k w ε he)

public lemma ball_nonempty {F} (h : Smooth F) (hc : ∀ k, ∃ c, Control k 4 F c)
    (k) {ε : ℝ} (he : 0 < ε) :
    (controlBall k F ε).Nonempty := by
  obtain ⟨δ, hδ, hlt⟩ := exists_between he
  have s := initial h hc
  have ok : (2:ℝ) ≤ 4 := by norm_num
  obtain ⟨_, hR, hcut⟩ := ((eventually_ge_atTop 1).and
    (s.approx ok k (by norm_num : (3.9:ℝ)<4) hδ)).exists
  exact ⟨_, s.pulse ok h hR, δ, hlt, hcut⟩

public lemma ball_open {F} (h : Smooth F) (k ε) : OpenAtOrder k (controlBall k F ε) := by
  refine ⟨fun _ hf => hf.1, ?_⟩
  rintro f ⟨hf, δ, hδ, hd⟩
  obtain ⟨t, ht, ht'⟩ := exists_between (sub_pos.mpr hδ)
  refine ⟨t, ht, fun g hg hc => ⟨hg, t + δ, lt_sub_iff_add_lt.mp ht', ?_⟩⟩
  rw [← sub_add_sub_cancel g f F]
  exact hc.add hd (hg.toSmooth.sub hf.toSmooth) (hf.toSmooth.sub h)

end News

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
