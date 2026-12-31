module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchWave
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSlowC
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger.Budgets
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger.Worker
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger.Shallow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorCone
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalBaseE
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix

/-!
# Overlap comparisons and the splice

From calibration estimates to the comparison for the actual I
solution and the prototype for expansion. Contents:

* shrinking-chamber estimates (`makeTracks`, `makeAccuracy`, `Supply`);
* quantitative mollification to make smooth background fields;
* splicing and the E prototype (`proto`, `fine_proto`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open scoped FastInstances Matrix.Norms.Elementwise FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-!
# Estimates in the contracting chamber

We give the windowed comparisons in chamber I. These include all-orders
convergence for *increments* of drift, as well as convergence through high
orders for metric fields. Our budgets are:

* power of wavelength for accuracy;
* power of inverse year when passing on to E.

We also pass on all-order *subexponential* control to E, for use on
the gates.
-/

section
open _root_.Filter _root_.Set Era
open BaseStation (P)
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise

public lemma tiny_of_bound {E F I : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {l : Filter I} {f : I → E → F} {x : E} {c b : I → ℝ}
    (ht : Tendsto (fun i => c i * b i) l (𝓝 0))
    (hc : ∀ i, 0 < c i)
    (he : ∀ᶠ p in l ×ˢ 𝓝 x, ContDiffAt ℝ k (f p.1) p.2 ∧ jnorm k (f p.1) p.2 ≤ b p.1) :
    TendsCAt k l (fun i y => c i • f i y) 0 x := by
  refine ⟨contDiffAt_const, fun h _ =>
    he.mono fun _ e => contDiffAt_const.smul (e.1.of_le h), ?_⟩
  intro j hj
  simp only [iteratedFDeriv_zero, Pi.zero_apply]
  refine squeeze_zero_norm' (he.mono fun p e => ?_) (ht.comp tendsto_fst)
  apply le_trans (iteratedFDeriv_le_jnorm (show j ≤ k by exact_mod_cast hj))
  rw [jnorm_fun_const_smul _ e.1, Real.norm_of_nonneg (hc _).le]
  exact mul_le_mul_of_nonneg_left e.2 (hc _).le

/-! ### Windows

For time near a fixed phase in cycle k, we may use estimates
in an actual cycle ℓ with bounded offset.
-/

namespace Shrink

open Interior Interior.Service

variable [BaseStation] [Service]

lemma phase (hP : 0 < P) (hm : margin < P) {t : ℝ} (ht : -margin < t) :
    ∃ ℓ : ℕ, t ∈ times ℓ ∧ -P ≤ t - ℓ * P ∧ t - ℓ * P ≤ P := by
  rcases le_total t P with h|h
  · refine ⟨0, by simpa [times] using And.intro ht h, ?_⟩
    simpa using And.intro ((neg_lt_neg hm).trans ht).le h
  let ℓ := ⌊t / P⌋₊
  have ha : ℓ * P ≤ t := (le_div_iff₀ hP).mp (Nat.floor_le (div_nonneg (hP.le.trans h) hP.le))
  have hb : t < (ℓ+1 : ℕ) * P := by
    push_cast
    exact (div_lt_iff₀ hP).mp (Nat.lt_floor_add_one _)
  have hn : ℓ ≠ 0 := by
    intro e
    rw [e, zero_add, Nat.cast_one, one_mul] at hb
    exact hb.not_ge h
  refine ⟨ℓ, by rw [times, ite_eq_right hn]; exact ⟨ha, hb.le⟩, ?_⟩
  push_cast at hb
  constructor
  · linarith only [ha, hP]
  · linarith only [hb]

lemma offset (hP : 0 < P) (hm : margin < P) (t : ℝ) :
    ∃ D : ℕ, ∀ᶠ s in 𝓝 t, ∀ k : ℤ, -margin < k * P + s →
      ∃ ℓ : ℕ, k * P + s ∈ times ℓ ∧ k ≤ ℓ + (D : ℤ) ∧ (ℓ:ℤ) ≤ k + D := by
  obtain ⟨D, hD⟩ := exists_nat_gt ((P + |t|)/P)
  have ht := (div_lt_iff₀ hP).mp hD
  refine ⟨D, ?_⟩
  filter_upwards [(continuousAt_const.add continuousAt_id.abs).eventually
    (gt_mem_nhds ht)] with s hs
  have hs := abs_lt.mp (show |s| < D * P - P by
    exact (lt_sub_iff_add_lt').mpr hs)
  intro k hk
  obtain ⟨ℓ, e, a, b⟩ := phase hP hm hk
  have hi : (k:ℝ) ≤ ℓ + (D:ℝ) := le_of_mul_le_mul_right (by linarith only [b, hs.1]) hP
  have lo : (ℓ:ℝ) ≤ k + (D:ℝ) := le_of_mul_le_mul_right (by linarith only [a, hs.2]) hP
  exact ⟨_, e, by exact_mod_cast hi, by exact_mod_cast lo⟩

lemma space_offset (hP : 0 < P) (hm : margin < P)
    {p : V 4} (ht : -margin < p 0) (hx : rad (sp p) < 0.1304) :
    ∃ D : ℕ, ∀ᶠ q in 𝓝 p, ∀ k : ℕ, ∃ ℓ : ℕ,
      tx (k*P) 0 + q ∈ Interior.cycle ℓ ∧ k ≤ ℓ + D ∧ ℓ ≤ k + D := by
  obtain ⟨D, hD⟩ := offset hP hm (p 0)
  refine ⟨D, ?_⟩
  have hc := (continuous_apply (0:Fin 4) (A := fun _ => ℝ)).continuousAt (x := p)
  filter_upwards [hc.eventually hD, hc.eventually (lt_mem_nhds ht),
    (continuous_rad.comp continuous_sp).continuousAt.eventually (gt_mem_nhds hx)] with q e t x
  intro k
  specialize e k
  rw [Int.cast_natCast] at e
  obtain ⟨ℓ, l, lo, hi⟩ := e (lt_of_lt_of_le t (le_add_of_nonneg_left (by positivity)))
  refine ⟨_, ⟨l, ?_⟩, by exact_mod_cast lo, by exact_mod_cast hi⟩
  rw [sp_add, sp_tx, zero_add]
  exact x

end Shrink

public lemma compact_box {a b R : ℝ} :
    IsCompact {p : V 4 | p 0 ∈ Icc a b ∧ rad (sp p) ≤ R} := by
  let K := Icc a b ×ˢ {x : V 3 | rad x ≤ R}
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_rad_le R)
  exact (txCLE 3).symm.toHomeomorph.isCompact_preimage.mpr hK

private lemma look [BaseStation] [BiSeries] (n k : ℕ) (p : V 4) :
    BiSeries.i n (tx (k * P) 0 + p) = BiSeries.i (n+k) p := by
  rw [BiSeries.i, BiSeries.i, ← add_assoc, ← tx_add, zero_add,
    Nat.cast_add, add_mul]

open Interior Interior.Service Merger.Shrink

section

variable [Target] [Era] [BaseStation] [BaseOK] [Issue] [BiSeries] [BiGauge] [ECore]
  [Scene] [OnSchedule] [ISeries] [Service] [API]

/-- Uniform approximation right from the bottom of the tube. -/
public theorem raw : IUniform where
  close {R} hR ε hε := by
    obtain ⟨N, near⟩ := API.close
    have small := tendsto_h.rpow_const (.inr API.alpha_pos.le)
    rw [Real.zero_rpow API.alpha_pos.ne'] at small
    have conv : ∀ᶠ n in atTop, ∀ p : V 4, (p 0 ∈ Icc (-P) P ∧ rad (sp p) ≤ R) →
        dist (BaseStation.i p) (BiSeries.i n p) < ε/2 :=
      compact_box.eventually_all fun p hp => Metric.tendstoUniformlyOnFilter_iff.mp
        (ISeries.limit p (hp.2.trans_lt hR)).uniform _ (half_pos hε)
    obtain ⟨M, hM⟩ := eventually_atTop.1 ((OnSchedule.wave.and conv).and
      (small.eventually (gt_mem_nhds (half_pos hε))))
    filter_upwards [eventually_ge_atTop N, eventually_ge_atTop M] with n hn hm
    intro r p ht hx
    obtain ⟨k, tk, htk⟩ := Shrink.phase BaseOK.P_pos API.margin_lt ht
    obtain ⟨⟨hw, hc⟩, h⟩ := hM (n+k) (hm.trans (Nat.le_add_right ..))
    refine (dist_triangle _ (BiSeries.i n p) _).trans_lt
      ((add_lt_add (d := ε/2) (b := ε/2) ?_ ?_).trans_eq (add_halves ε))
    · have e := (near n k (hn.trans (Nat.le_add_right ..)) r p
        ⟨tk, hx.trans_lt hR⟩).2
      rw [hw] at e
      rw [dist_eq_norm]
      exact (norm_le_jnorm _ ((run n r).u - BiSeries.i n) p).trans_lt (e.trans_lt h)
    · let q := tx (p 0 - k * P) (sp p)
      have eq : tx (k * P) 0 + q = p := by
        unfold q
        rw [← tx_add, zero_add, add_sub_cancel, tx_sp]
      have per : BaseStation.i p = BaseStation.i q := by
        simpa only [wake, Int.cast_natCast, eq] using periodic_wake BaseOK.period_i k q
      rw [dist_comm, per, ← eq, look]
      exact hc q ⟨htk, by simpa [q]⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Merger.raw

end

/-! ### A robust outflow test -/

@[expose] public def Strict (g : Mat 4 4) (u : V 4 →L[ℝ] ℝ) : Prop :=
  ∀ v, (Cone.ofSlice g).causal v → v ≠ 0 → 0 < u v

public lemma Strict.stable {I : Type*} {l : Filter I} {g : I → Mat 4 4} {u : I → V 4 →L[ℝ] ℝ}
    {g₀ u₀} (h : Strict g₀ u₀)
    (hg : Tendsto g l (𝓝 g₀)) (hu : Tendsto u l (𝓝 u₀)) :
    ∀ᶠ i in l, Strict (g i) (u i) := by
  suffices hs : ∀ᶠ i in l, ∀ v ∈ Metric.sphere 0 1, (Cone.ofSlice (g i)).causal v →
      0 < u i v by
    filter_upwards [hs] with i hi
    intro v hv hn
    have hp := norm_pos_iff.mpr hn
    have hr := (inv_pos.mpr hp).le
    have hs := hi (‖v‖⁻¹ • v)
      (by rw [Metric.mem_sphere, dist_zero_right, norm_smul_of_nonneg hr, inv_mul_cancel₀ hp.ne'])
      (hv.smul hr)
    rw [map_smul, smul_eq_mul] at hs
    exact pos_of_mul_pos_right hs hr
  apply (isCompact_sphere ..).eventually_all
  intro v hv
  by_cases a : (Cone.ofSlice g₀).causal v
  · have hn : v ≠ 0 := by rintro rfl; simp at hv
    exact (((continuous_fst.clm_apply continuous_snd).continuousAt.tendsto.comp
      ((hu.comp tendsto_fst).prodMk_nhds tendsto_snd)).eventually
      (lt_mem_nhds (h v a hn))).mono fun _ e _ => e
  unfold Cone.causal at a
  have hg : Tendsto (g ∘ Prod.fst) (l ×ˢ 𝓝 v) (𝓝 g₀) := hg.comp tendsto_fst
  rcases not_and_or.mp a with f | f
  · have p : 0 < bil g₀ v v := not_le.mp f
    filter_upwards [(hg.bil tendsto_snd tendsto_snd).eventually (lt_mem_nhds p)] with i hi
    exact fun hc => (not_lt.mpr hc.1 hi).elim
  · push Not at f
    obtain ⟨w, ⟨(hw : bil g₀ w w < 0), ht⟩, (hp : 0 < bil g₀ w v)⟩ := f
    filter_upwards [(hg.bil tendsto_const_nhds tendsto_const_nhds).eventually (gt_mem_nhds hw),
      (hg.bil tendsto_const_nhds tendsto_snd).eventually (lt_mem_nhds hp)] with i hw hp
    exact fun hc => (not_lt.mpr (hc.2 w ⟨hw, ht⟩) hp).elim

public lemma Strict.scale {g u} (h : Strict g u) {r : ℝ} (hr : 0 < r) :
    Strict (r • g) u := by
  unfold Strict Cone.causal Cone.ofSlice at *
  have l (a) : r * a ≤ 0 ↔ a ≤ 0 := by simpa using (mul_le_mul_iff_right₀ hr (b := a) (c := 0))
  have n (a) : r * a < 0 ↔ a < 0 := by simpa using (mul_lt_mul_iff_right₀ hr (b := a) (c := 0))
  simpa only [smul_bil, l, n]

open World

public lemma radius_two : radiusAt 2 < 0.1302 := by
  unfold radiusAt rim
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)) (by norm_num))
    (by norm_num)

public lemma small_rad {x : V 3} (hx : radClock x ≤ 2) : rad x < 0.1302 :=
  ((radClock_le_iff (by norm_num)).mp hx).trans_lt radius_two

@[expose] public def copy [BaseStation] [IField] (i : ℕ × ℕ) (p : V 4) :=
  IField.i i.1 (tx (i.2 * P) 0 + p)

public lemma temporal [BaseStation] [BaseOK] [IBase] [IField] {k : ℕ∞ω}
    (h : ∀ p : V 4, -IField.margin < p 0 → rad (sp p) < 0.1302 →
      TendsCAt k shallowI copy BaseStation.i p) :
    ∀ᶠ n in atTop, ∀ p : V 4, 0 ≤ p 0 → radClock (sp p) ∈ Icc 0 1 →
      Strict (IField.phys n p) (fderiv ℝ (fun q => switch q 0) p) := by
  let K := {p : V 4 | p 0 ∈ Icc 0 P ∧ radClock (sp p) ∈ Icc 0 1}
  have hx (p) (hp : p ∈ K) := small_rad (hp.2.2.trans (by norm_num))
  have hK : IsCompact K :=
    compact_box.of_isClosed_subset
      ((isClosed_Icc.preimage (continuous_apply 0)).inter
        (isClosed_Icc.preimage (continuous_radClock.comp continuous_sp)))
      (fun p hp => ⟨hp.1, (hx p hp).le⟩)
  let u := fderiv ℝ (fun q => switch q 0)
  have cu : Continuous u :=
    ((contDiff_apply ..).comp contDiff_switch).continuous_fderiv (by simp)
  have test : ∀ᶠ i in shallowI, ∀ p ∈ K, Strict (copy i p) (u p) :=
    hK.eventually_all fun p hp => Strict.stable (IBase.temporal p hp.2)
      (h p ((neg_neg_of_pos IField.margin_pos).trans_le hp.1.1) (hx p hp)).tendsto
      (cu.continuousAt.tendsto.comp tendsto_snd)
  filter_upwards [eventually_shallower.mp test] with n hn
  intro p ht hx
  let k := ⌊p 0 / P⌋₊
  let q := tx (p 0 - k * P) (sp p)
  have eq : tx (k * P) 0 + q = p := by
    unfold q
    rw [← tx_add, zero_add, add_sub_cancel, tx_sp]
  have sq : sp q = sp p := sp_tx ..
  have hq : q ∈ K := by
    refine ⟨?_, sq.symm ▸ hx⟩
    have lo := (le_div_iff₀ BaseOK.P_pos).mp (Nat.floor_le (div_nonneg ht BaseOK.P_pos.le))
    have hi := (div_lt_iff₀ BaseOK.P_pos).mp (Nat.lt_floor_add_one (p 0 / P))
    rw [add_mul, one_mul] at hi
    exact ⟨sub_nonneg.mpr lo, sub_le_iff_le_add'.mpr hi.le⟩
  have g : Strict (IField.i n p) (u p) := by
    have d := contDiff_switch.differentiable (by simp)
    have e : u q = u p := by
      rw [show u q = _ from fderiv_apply (d q) 0, show u p = _ from fderiv_apply (d p) 0,
        fderiv_switch_eq sq]
    simpa only [copy, eq, e] using hn k q hq
  exact g.scale (Real.exp_pos _)

/-! ### Comparison budgets -/

open WaveRequest
open scoped Assembly.Target

namespace Shrink

section

variable [Era]

def allowance (D j : ℕ) (b : ℝ) := h (j-D) ^ b

lemma tends_allowance (D : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Tendsto (fun j => cost a j * allowance D j b) atTop (𝓝 0) := by
  have t : Tendsto (fun j => j - D) atTop atTop := tendsto_atTop.2 fun m =>
    (eventually_ge_atTop (m+D)).mono fun j hj => show m ≤ j-D by omega
  refine (cost_close (m := fun j => j) ha.le hab t D (.of_forall fun j => by omega)).congr ?_
  intro j
  rw [cost, cost, div_inv_eq_mul, allowance]

lemma use_allowance {D j i : ℕ} {b : ℝ} (hb : 0 ≤ b) (hj : j ≤ i + D) :
    h i ^ b ≤ allowance D j b :=
  Real.rpow_le_rpow (h_pos i).le (cal.h_strictAnti.antitone
    (cal.yearOfCycle_monotone (Int.ofNat_le.mpr (show j-D ≤ i by omega)))) hb

end

def count (i : ℕ × ℕ) := i.1 + i.2

def refCopy [BaseStation] [BiSeries] (i : ℕ × ℕ) := BiSeries.i (count i)

variable [BaseStation] [BiSeries] [IField] [Service] [WaveRequest] [IPerformance]

lemma copy_jnorm (j n k : ℕ) (p : V 4) :
    jnorm j (copy (n, k) - refCopy (n, k)) p =
      jnorm j ((run n (req n)).u - BiSeries.i n) (tx (k * P) 0 + p) := by
  rw [← jnorm_comp_add_left]
  simp only [Pi.sub_apply, look, ← IPerformance.iEq]
  rfl

variable [Run] [Era] [Issue] [ECore] [BiGauge] [Scene] [OnSchedule] [API]

lemma copy_low {p : V 4} (ht : -margin < p 0) (hx : rad (sp p) < 0.1304) :
    ∃ D, ∀ᶠ z in deepI ×ˢ 𝓝 p, ContDiffAt ℝ ∞ (copy z.1) z.2 ∧
      jnorm (reserve Run.r) (copy z.1 - refCopy z.1) z.2 ≤ allowance D (count z.1) α := by
  have hP := API.margin_pos.trans API.margin_lt
  obtain ⟨D, hD⟩ := space_offset hP API.margin_lt ht hx
  obtain ⟨N, hN⟩ := API.close
  obtain ⟨M, hM⟩ := eventually_atTop.1 OnSchedule.wave
  refine ⟨D, ?_⟩
  filter_upwards [tendsto_snd.eventually hD,
    (add_tendsto.comp tendsto_fst).eventually (eventually_ge_atTop (M+N+D))]
    with ⟨⟨n, k⟩, q⟩ e h
  change M+N+D ≤ n+k at h
  obtain ⟨ℓ, hq, hk, _⟩ := e k
  obtain ⟨hc, hj⟩ := hN n ℓ (by omega) (req n) _ hq
  constructor
  · rw [← IPerformance.iEq] at hc
    exact hc.comp q (contDiffAt_const.add contDiffAt_id)
  · rw [hM _ (by omega)] at hj
    rw [copy_jnorm]
    exact hj.trans (use_allowance API.alpha_pos.le (show n+k ≤ n+ℓ+D by omega))

variable [ISeries]

lemma copy_near {a : ℝ} (ha : 0 < a) (hab : a < α)
    {p : V 4} (ht : -margin < p 0) (hx : rad (sp p) < 0.1304) :
    Near (reserve Run.r) deepI (cost a ∘ count) copy refCopy BaseStation.i p := by
  have r := (ISeries.limit _ hx).reindex add_tendsto
  refine Near.of_small ((tends_cost ha).comp add_tendsto) r ?_
  obtain ⟨D, h⟩ := copy_low ht hx
  apply tiny_of_bound (f := fun i => copy i - refCopy i)
    ((tends_allowance D ha hab).comp add_tendsto) (fun _ => cost_pos ..)
  filter_upwards [h, r.eventually_contDiffAt le_rfl (by simp)] with z hz hr
  exact ⟨(hz.1.of_le (WithTop.coe_le_coe.mpr le_top)).sub hr, hz.2⟩

lemma copy_slow (n : ℕ) {p : V 4} (ht : -margin < p 0) (hx : rad (sp p) < 0.1304) :
    SlowCAt (atTop : Filter ℕ) (fun k => k) (fun k => copy (n, k)) p := by
  have ref : SlowCAt (atTop : Filter ℕ) (fun k => k) (fun k => refCopy (n, k)) p := by
    have u : Tendsto (fun k => n+k) atTop atTop :=
      add_tendsto.comp (tendsto_deeper_mk n)
    refine ((ISeries.slow _ hx).reindex u).time_le (B := n) zero_lt_one ?_
    filter_upwards with k
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
      Nat.cast_add, one_mul, add_comm]
  suffices err : SlowCAt (atTop : Filter ℕ) (fun k => k)
      (fun k => copy (n, k) - refCopy (n, k)) p from
    (err.add ref).congr (.of_forall fun _ => sub_add_cancel ..)
  refine ⟨?_, ?_⟩
  · obtain ⟨_, hc⟩ := copy_low ht hx
    filter_upwards [((tendsto_deeper_mk n).prodMap tendsto_id).eventually hc, ref.smooth]
      with z hc hr
    exact hc.1.sub hr
  intro j
  have hP := API.margin_pos.trans API.margin_lt
  obtain ⟨D, hD⟩ := space_offset hP API.margin_lt ht hx
  obtain ⟨d, hd⟩ := API.high n (req n) j
  obtain ⟨N, hN⟩ := eventually_atTop.mp hd
  obtain ⟨M, hM⟩ := eventually_atTop.mp (OnSchedule.wave.and (cost_le d))
  apply (slow_time.add (slow_const (n+D:ℝ))).of_le_real
  filter_upwards [tendsto_snd.eventually hD,
    tendsto_fst.eventually (eventually_ge_atTop (N+M+D))] with ⟨k, q⟩ e h
  change N+M+D ≤ k at h
  obtain ⟨ℓ, hq, a, b⟩ := e k
  apply (iteratedFDeriv_le_jnorm le_rfl).trans
  rw [copy_jnorm]
  apply (hN ℓ (by omega) _ hq).trans
  obtain ⟨hw, hc⟩ := hM (n+ℓ) (by omega)
  rw [hw, ← Real.rpow_natCast]
  refine hc.trans ?_
  exact_mod_cast (show n+ℓ ≤ k+(n+D) by omega)

end Shrink

@[expose] public def increment [BaseStation] [IField] (i : Slot) (s : ℝ) :=
  IField.c i.1 (-(i.2 * P) + s) - IField.c i.1 (-(i.2 * P))

namespace Shrink

variable [BaseStation] [IField]

def vel (i : Slot) (s : ℝ) := deriv (IField.c i.1) (-(i.2 * P) + s)

variable [Service] [WaveRequest] [IPerformance] [Run] [BiSeries] [BiGauge] [Scene] [API]

lemma start (n) : ContDiff ℝ ∞ (IField.c n) ∧ ∀ t < margin, IField.c n t = 0 := by
  rw [IPerformance.cEq]
  exact API.drift n _

lemma cd_vel (i) : ContDiff ℝ ∞ (vel i) := by
  have cd : ContDiff ℝ ∞ (deriv (IField.c i.1)) :=
    ((start i.1).1.fderiv_right (by simp)).clm_apply contDiff_const
  exact cd.comp (contDiff_const.add contDiff_id)

lemma primitive (i) (t) : (∫ s in (0:ℝ)..t, vel i s) = increment i t := by
  have e := ((start i.1).1.differentiable (by simp))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := vel i)
      (f := fun s => IField.c i.1 (-(i.2*P) + s))
    (fun s _ => (e _).hasDerivAt.comp_const_add _ _) ((cd_vel i).continuous.intervalIntegrable ..),
    add_zero, increment]

variable [Era] [Issue] [ECore] [OnSchedule]

lemma vel_small {a : ℝ} (ha : 0 < a) (hab : a < α) (j : ℕ) (t : ℝ) :
    TendsCAt j deep (fun i s => cost a (page i) • vel i s) 0 t := by
  have hP := API.margin_pos.trans API.margin_lt
  obtain ⟨D, hD⟩ := offset hP API.margin_lt t
  refine tiny_of_bound ((tends_allowance D ha hab).comp page_tendsto) (fun _ => cost_pos ..) ?_
  obtain ⟨N, hN⟩ := API.drift_small j
  obtain ⟨M, hM⟩ := eventually_atTop.1 OnSchedule.wave
  filter_upwards [tendsto_snd.eventually hD,
    (page_tendsto.comp tendsto_fst).eventually (eventually_ge_atTop (M+N+D))]
    with ⟨⟨n, k⟩, s⟩ e h
  refine ⟨(cd_vel _).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top), ?_⟩
  unfold vel
  rw [jnorm_comp_add_left]
  change jnorm j (deriv (IField.c n)) (-(k*P) + s) ≤ allowance D (n + (-k).toNat) α
  rcases lt_or_ge (-margin) (-(k*P) + s) with hs | hs
  · specialize e (-k)
    rw [Int.cast_neg, neg_mul] at e
    obtain ⟨ℓ, hℓ, hk, _⟩ := e hs
    change M+N+D ≤ n + (-k).toNat at h
    rw [IPerformance.cEq]
    apply (hN n ℓ (by omega) _ _ hℓ).trans
    rw [hM _ (by omega)]
    exact use_allowance API.alpha_pos.le (by omega)
  · have hz : IField.c n =ᶠ[𝓝 (-(k*P) + s)] 0 :=
      (gt_mem_nhds (hs.trans_lt (neg_lt_self API.margin_pos))).mono (start n).2
    rw [jnorm_congr hz.deriv, deriv_zero, jnorm_zero_fun]
    exact Real.rpow_nonneg (h_pos _).le _

lemma drift_near {a : ℝ} (ha : 0 < a) (hab : a < α) (j : ℕ) (t : ℝ) :
    Near j deep (cost a ∘ page) increment 0 0 t := by
  refine Near.of_small ((tends_cost ha).comp page_tendsto) (tendsCAt_fixed (c := 0)) ?_
  have v (s : ℝ) : TendsCAt j deep (fun i p => cost a (page i) • vel i p.2) 0 (t, s) :=
    (tendsCAt_snd (p := (t, s))).andThen (vel_small ha hab j s)
  refine ((tendsCAt_fixed (c := 0)).integral contDiffAt_id.tendsCAt (fun s _ => v s)
    (by simp)).congr ?_ ?_
  · filter_upwards with ⟨i, s⟩
    simp only [id_eq, smul_eq_mul, intervalIntegral.integral_const_mul, primitive,
      Pi.zero_apply, sub_zero, Function.comp_apply]
  · filter_upwards with s
    simp

end Shrink

/-! ### Window conversion -/

public lemma Near.stamped {I : Type*} {k : ℕ} {l : Filter I} {c : I → ℝ}
    {f g : I → V 4 → Mat 4 4} {z p} (h : Near k l c f g z p)
    {τ : V 4 → ℝ} (hc : ContDiffAt ℝ k τ p)
    {d : I → ℝ → ℝ} (hd : Near k l c d 0 0 (τ p)) :
    Near k l c (fun i x => Real.exp (2 * stamp (d i) (τ x)) • f i x)
      (fun i x => Real.exp (2 * stamp 0 (τ x)) • g i x)
      (fun x => Real.exp (2 * stamp 0 (τ x)) • z x) p :=
  (h.prodMk ((Near.refl hc.tendsCAt).prodMk (hd.pre hc.tendsCAt))).post
    (φ := fun u => Real.exp (2 * (-u.2.1 + u.2.2)) • u.1) (by fun_prop)

public lemma shift_stamp (c : ℝ → ℝ) (t s : ℝ) :
    stamp (fun x => c (t + x) - c t) s = stamp c (t + s) - stamp c t := by
  simp only [stamp]; abel

public lemma shift_unit [IField] (n) (t s : ℝ) :
    Real.exp (2 * stamp (fun x => IField.c n (t + x) - IField.c n t) s) =
      (IField.unit n t ^ 2)⁻¹ * Real.exp (2 * stamp (IField.c n) (t + s)) := by
  rw [shift_stamp, mul_sub, Real.exp_sub, div_eq_inv_mul,
    IField.unit, ← Real.exp_nat_mul, Nat.cast_ofNat]

public lemma order_order2 [Run] : order Run.r ≤ order2 := by
  change _ + 11300 ≤ Run.r + 12000 - 2
  omega

public lemma order2_le [Target] : order2 ≤ reserve Target.r := Nat.sub_le ..

/-! ### Packing -/

private lemma lower [IField] [IZone] [Service] [IMargin] [IRule] {t : ℝ}
    (ht : -IField.margin < t) : -margin < t := by
  rw [IRule.eq] at ht
  exact (neg_le_neg IMargin.le).trans_lt ht

/-- Estimates to use when passing on to E. -/
public class Supply [Run] [Era] [BaseStation] [BiSeries] [IField] : Prop where
  smooth (n) : ContDiff ℝ ∞ (IField.c n)
  tiny : Tendsto (fun n => price n * Run.lambda n) atTop (𝓝 0)
  drift (j : ℕ) (t) : Near j deep weight increment 0 0 t
  near {p : V 4} : -IField.margin < p 0 → rad (sp p) < 0.1304 →
    Near (reserve Run.r) deepI (fun i => price (i.1 + i.2))
      copy (fun i => BiSeries.i (i.1 + i.2)) BaseStation.i p
  slow (n) {p : V 4} : -IField.margin < p 0 → rad (sp p) < 0.1304 →
    SlowCAt (atTop : Filter ℕ) (fun k => k) (fun k => copy (n,k)) p

open Merger.Shrink

variable [Run] [Era] [BaseStation] [Issue] [BiSeries] [BiGauge] [ECore]
  [Scene] [OnSchedule] [Service] [API] [IField] [WaveRequest] [IPerformance]

private lemma drift_copy {a : ℝ} (ha : 0 < a) (hal : a < α) (j : ℕ) (t) :
    Near j deepI (cost a ∘ count)
      (fun i s => IField.c i.1 (i.2 * P + s) - IField.c i.1 (i.2 * P)) 0 0 t := by
  have e : Tendsto (fun k : ℕ => -(k:ℤ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  have u := (drift_near ha hal j t).reindex e.deeper
  unfold increment at u
  simpa [page, pageIndex, count, Function.comp_def] using! u

variable [ISeries] [IZone] [IRule] [IMargin]

public theorem makeAccuracy : IAccuracy where
  rate := by
    obtain ⟨b, hb, ht⟩ := OnSchedule.track
    obtain ⟨a, ha, h⟩ := exists_between (lt_min hb API.alpha_pos)
    obtain ⟨hab, hal⟩ := lt_min_iff.mp h
    have pages {p : V 4} (hx : rad (sp p) < 0.1304) :
        Near order2 atTop (cost a) BiSeries.i Issue.i BaseStation.i p := by
      have tr := Near.of_small (tends_cost hb)
        ((OnSchedule.limit p hx).of_le (by exact_mod_cast order2_le)) (ht p hx)
      exact tr.ratio (.of_forall fun _ => (cost_pos ..).ne')
        (cost_close ha.le hab tendsto_id 0 (.of_forall fun _ => le_rfl))
    have cp {p : V 4} (t : -IField.margin < p 0) (x : rad (sp p) < 0.1302) :
        Near (order Run.r) deepI (cost a ∘ count)
          copy (fun i => Issue.i (count i)) BaseStation.i p := by
      have hx := x.trans (show (0.1302:ℝ) < 0.1304 by norm_num)
      exact (((copy_near ha hal (lower t) hx).of_le order2_le).trans
        ((pages hx).reindex add_tendsto)).of_le order_order2
    have cd := drift_copy ha hal (order Run.r)
    refine ⟨a, ha, fun t x => (cp t x).small, ?_, ?_⟩
    · intro p t x
      have s := (cp t x).stamped ((contDiff_apply _ _ 0).contDiffAt) (cd (p 0))
      refine s.small.congr ?_ (.refl ..)
      filter_upwards with ⟨i, q⟩
      rw [shift_unit, Coord.window, IField.phys, contracting, smul_smul]
      rfl
    · intro t
      simpa only [Pi.zero_apply, sub_zero] using! (cd t).small

public theorem makeSupply [WaveLaunch] : Supply where
  smooth n := (start n).1
  tiny := by
    refine squeeze_zero_norm' ?_ (price_cost (Nat.cast_pos.mpr OnSchedule.q_pos))
    filter_upwards [OnSchedule.wave, WaveLaunch.ok] with n hw ho
    rw [norm_mul, Real.norm_of_nonneg (price_pos n).le, Real.norm_eq_abs,
      ← ho.lam_eq, cost, div_inv_eq_mul, Real.rpow_natCast, ← hw]
    exact mul_le_mul_of_nonneg_left ho.ready.lam_small (price_pos n).le
  drift j t := by
    obtain ⟨a, ha, hal⟩ := exists_between API.alpha_pos
    exact (drift_near ha hal j t).ratio (.of_forall fun _ => (cost_pos ..).ne')
      ((price_cost ha).comp page_tendsto)
  near ht hx := by
    obtain ⟨a, ha, hal⟩ := exists_between API.alpha_pos
    exact (copy_near ha hal (lower ht) hx).ratio (.of_forall fun _ => (cost_pos ..).ne')
      ((price_cost ha).comp add_tendsto)
  slow n _ ht hx := copy_slow n (lower ht) hx

public theorem makeTracks [BaseOK] [IBase] [IFacts] : ITracks := by
  obtain ⟨a, ha, hal⟩ := exists_between API.alpha_pos
  have ic (p : V 4) (ht : -IField.margin < p 0) (hx : rad (sp p) < 0.1302) :=
    ((copy_near ha hal (lower ht) (hx.trans (by norm_num))).of_le
      (order_order2.trans order2_le)).left
  exact
    { tends := ic _
      smooth := IFacts.smooth
      temporal := temporal (fun p ht hx => (ic p ht hx).reindex
        (tendsto_id.mono_left comap_fst_le_deeper))
      tends_c := fun t => (drift_near ha hal _ t).left
      drift := .of_forall fun n => ⟨(start n).2 _ API.margin_pos, (start n).1⟩ }

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.Merger.makeTracks SmoothBranching.Merger.makeSupply SmoothBranching.Merger.makeAccuracy

end

/-!
# Background field in E from the ticket book

We use quantitative mollification, for smooth estimates on gates in the
actual expanding spacetime. In particular even though the stationary
extension and tickets aren't assumed smooth, the background for correction
will itself be smooth with subexponential growth of derivatives. The
mollification scale (cubed slack) has two roles:

* the cost in fixed high order is negligible relative to the square budget;
* zooming on the mollification scale, we have convergence in **all**
  derivatives. Going back to the original scale only costs subexponential.

We mollify *page by page*; then we blend the fields using that even adjacent
pages are near in the square budget.
-/

section

open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff

/-! ## Quantitative mollification -/

namespace Mollify

open MeasureTheory

variable {E F G I : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

omit [NormedSpace ℝ E] in
/-- Integrate an expression depending on a parameter. Convergence
of the integrands is phrased in the compact continuous path space. -/
lemma integral_paths [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsLocallyFiniteMeasure μ] (K : Set E) [CompactSpace K]
    {g : I → G → E → F} {g₀ : G → E → F} {l : Filter I} {x : G} {k : ℕ∞ω}
    {path : I → G → C(K, F)} {path₀ : G → C(K, F)}
    (h : TendsCAt k l path path₀ x)
    (he : ∀ᶠ p in l ×ˢ 𝓝 x,
      (∀ y, path p.1 p.2 y = g p.1 p.2 y) ∧ ∀ y ∉ K, g p.1 p.2 y = 0)
    (he₀ : ∀ᶠ z in 𝓝 x, (∀ y, path₀ z y = g₀ z y) ∧ ∀ y ∉ K, g₀ z y = 0) :
    TendsCAt k l (fun i z => ∫ y, g i z y ∂μ) (fun z => ∫ y, g₀ z y ∂μ) x := by
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  let m : Measure K := Measure.comap Subtype.val μ
  have : IsFiniteMeasure m := by
    refine ⟨?_⟩
    unfold m
    rw [(MeasurableEmbedding.subtype_coe hK.measurableSet).comap_apply,
      image_univ, Subtype.range_coe]
    exact hK.measure_lt_top
  have hi (f : C(K, F)) : Integrable f m :=
    f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  let A : C(K, F) →ₗ[ℝ] F :=
    { toFun := fun f => ∫ y, f y ∂m
      map_add' := fun p q => integral_add (hi p) (hi q)
      map_smul' := fun c f => integral_smul c f }
  let L := A.mkContinuous (m.real univ) fun f => by
    rw [mul_comm]
    exact norm_integral_le_of_norm_le_const (.of_forall f.norm_coe_le_norm)
  have agree {f : C(K, F)} {u : E → F}
      (hyp : (∀ y, f y = u y) ∧ ∀ y ∉ K, u y = 0) :
      L f = ∫ y, u y ∂μ := by
    change ∫ y, f y ∂Measure.comap Subtype.val μ = _
    rw [funext hyp.1, integral_subtype_comap hK.measurableSet,
      setIntegral_eq_integral_of_forall_compl_eq_zero hyp.2]
  exact (h.clm L).congr (he.mono fun _ => agree) (he₀.mono fun _ => agree)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def φ : E → ℝ :=
  (default : ContDiffBump (0 : E)).normed Measure.addHaar

lemma smooth : ContDiff ℝ ∞ (φ (E := E)) :=
  ContDiffBump.contDiff_normed default

lemma compact : HasCompactSupport (φ (E := E)) :=
  ContDiffBump.hasCompactSupport_normed default

public def avg (f : E → F) (s : ℝ) (x : E) : F :=
  ∫ y, φ y • f (x + s • y) ∂Measure.addHaar

public lemma avg_zero [CompleteSpace F] (f : E → F) (x : E) :
    avg f 0 x = f x := by
  simp only [avg, zero_smul, add_zero]
  exact ContDiffBump.integral_normed_smul _ _ _

public lemma periodic {f : E → F} {v : E} (h : Function.Periodic f v) (s : ℝ) :
    Function.Periodic (avg f s) v := by
  intro x
  simp only [avg, add_right_comm x v, h _]

variable {l : Filter I} {f : I → E → F} {f₀ : E → F}

public lemma joint {k : ℕ} (h : ∀ y, TendsCAt k l f f₀ y)
    (hc : ∀ i, Continuous (f i)) (x : E) :
    TendsCAt k l (fun i (p : ℝ × E) => avg (f i) p.1 p.2)
      (fun p => avg f₀ p.1 p.2) ((0 : ℝ), x) := by
  let K := tsupport (φ (E := E))
  have : CompactSpace K := isCompact_iff_compactSpace.mp compact
  let w (u : E → F) (z : (ℝ × E) × E) := φ z.2 • u (z.1.2 + z.1.1 • z.2)
  have ht (y) : TendsCAt k l (fun i => w (f i)) (w f₀) (((0 : ℝ), x), y) :=
    ((smooth.of_le (WithTop.coe_le_coe.mpr le_top)).comp contDiff_snd).contDiffAt.tendsCAt.smul
      ((tendsCAt_fst.snd.add (tendsCAt_fst.fst.smul tendsCAt_snd)).andThen (h _))
  have eq {u : E → F} (hu : Continuous u) (p : ℝ × E) :
      (∀ y, ContinuousMap.mkD (fun y : K => w u (p, y)) 0 y = w u (p, y)) ∧
        ∀ y ∉ K, w u (p, y) = 0 := by
    have hw : Continuous (fun y : K => w u (p, y)) :=
      (smooth.continuous.comp continuous_subtype_val).smul
        (hu.comp (show Continuous (fun y : K => p.2 + p.1 • (y : E)) by fun_prop))
    rw [ContinuousMap.mkD_of_continuous hw]
    exact ⟨fun _ => rfl, fun _ hy => smul_eq_zero_of_left
      (image_eq_zero_of_notMem_tsupport hy) _⟩
  have hc₀ := continuous_iff_continuousAt.mpr fun y => (h y).contDiffAt.continuousAt
  let γ : C(K, E) := ⟨_, continuous_subtype_val⟩
  exact integral_paths Measure.addHaar K (g := fun i p y => w (f i) (p, y))
    (g₀ := fun p y => w f₀ (p, y))
    (TendsCAt.mkD (γ := γ) (fun _ => ht _) (by simp))
    (.of_forall fun _ => eq (hc _) _) (.of_forall fun _ => eq hc₀ _)

lemma near [CompleteSpace F] {k : ℕ} {s c : I → ℝ}
    (h : ∀ y, TendsCAt (k+1 : ℕ) l f f₀ y)
    (hc : ∀ i, Continuous (f i)) (hs : Tendsto s l (𝓝 0))
    (hp : Tendsto (fun i => c i * s i) l (𝓝 0)) (x : E) :
    Near k l c (fun i => avg (f i) (s i)) f f₀ x := by
  have hw : Near k l c (fun i _ => s i) (fun _ _ => 0) (fun _ => 0) x :=
    ⟨tendsCAt_const hs, tendsCAt_const tendsto_const_nhds, by
      simp only [sub_zero, smul_eq_mul]
      exact tendsCAt_const hp⟩
  have ht := joint h hc x
  rw [Nat.cast_add, Nat.cast_one] at ht
  simpa only [avg_zero] using (hw.prodMk (Near.refl tendsCAt_id)).map ht

lemma zoom_eq (f : E → F) (x z : E) (s : ℝ) :
    avg f s (x + s • z) =
      ∫ y, φ (y - z) • f (x + s • y) ∂Measure.addHaar := by
  simpa only [avg, add_sub_cancel_left, smul_add, ← add_assoc] using
    (integral_add_left_eq_self (μ := Measure.addHaar)
      (fun y => φ (y - z) • f (x + s • y)) z)

lemma zoom {s : I → ℝ} {x : I → E} {s₀ : ℝ} {x₀ : E}
    (h : ∀ y, TendsCAt 0 l f f₀ y) (hc : ∀ i, Continuous (f i))
    (hs : Tendsto s l (𝓝 s₀)) (hx : Tendsto x l (𝓝 x₀)) :
    TendsCAt ∞ l
      (fun i z => avg (f i) (s i) (x i + s i • z))
      (fun z => avg f₀ s₀ (x₀ + s₀ • z)) 0 := by
  let K := (fun p : E × E => p.1 + p.2) ''
    (tsupport φ ×ˢ Metric.closedBall (0 : E) 1)
  have hK : IsCompact K :=
    ((show IsCompact (tsupport (φ (E := E))) from compact).prod
      (isCompact_closedBall _ _)).image (continuous_fst.add continuous_snd)
  have := isCompact_iff_compactSpace.mp hK
  let γ : C(K, E) := ⟨_, continuous_subtype_val⟩

  -- Paths for values: convergent, hence smooth as constant families.
  let g (i : I) (p : E × E) := f i (x i + s i • p.2)
  let g₀ (p : E × E) := f₀ (x₀ + s₀ • p.2)
  have hg (p : E × E) : TendsCAt 0 l g g₀ p :=
    ((tendsCAt_const hx).add ((tendsCAt_const hs).smul tendsCAt_snd)).andThen (h _)
  let r (u : E × E → F) : C(K, F) := ContinuousMap.mkD (fun y => u (0, γ y)) 0
  have hr : Tendsto (fun i => r (g i)) l (𝓝 (r g₀)) :=
    (TendsCAt.mkD (γ := γ) (fun y => hg (0, γ y)) (by decide)).tendsto.comp
      (tendsto_id.prodMk (tendsto_const_nhds (x := (0:E))))

  -- Paths for kernel (as a continuous linear map to apply to values).
  let u (p : E × E) : F →L[ℝ] F :=
    ContinuousLinearMap.lsmul ℝ ℝ (φ (p.2 - p.1))
  have hu : ContDiff ℝ ∞ u := (ContinuousLinearMap.lsmul ℝ ℝ (E := F)).contDiff.comp
    (smooth.comp (contDiff_snd.sub contDiff_fst))
  let p (z : E) : C(K, F →L[ℝ] F) := ContinuousMap.mkD (fun y => u (z, γ y)) 0
  have hp : TendsCAt ∞ l (fun _ => p) p 0 :=
    (contDiffAt_mkD (γ := γ) (fun _ => hu.contDiffAt) (by simp)).tendsCAt
  have hz := (hp.clm nemCLM).clm_apply (tendsCAt_const hr)

  -- Agreement and support on K.
  have eq {v : E × E → F} (hv : Continuous v) {z : E} (hz : z ∈ Metric.closedBall 0 1) :
      (∀ y : K, nemCLM (p z) (r v) y = φ (y.1 - z) • v (0, y)) ∧
      ∀ y ∉ K, φ (y - z) • v (0, y) = 0 := by
    constructor
    · intro y
      rw [nemCLM_apply]
      unfold p r
      rw [ContinuousMap.mkD_of_continuous
            (show Continuous (fun y => u (z, γ y)) from
              hu.continuous.comp (continuous_const.prodMk γ.continuous)),
          ContinuousMap.mkD_of_continuous
            (show Continuous (fun y => v (0, γ y)) from
              hv.comp (continuous_const.prodMk γ.continuous))]
      rfl
    · intro y hy
      have : y - z ∉ tsupport φ :=
        fun hs => hy ⟨(y - z, z), ⟨hs, hz⟩, sub_add_cancel _ _⟩
      exact smul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport this) _

  have cg (i) : Continuous (g i) :=
    (hc i).comp (by fun_prop)
  have cg₀ : Continuous g₀ :=
    continuous_iff_continuousAt.mpr fun p => (hg p).contDiffAt.continuousAt
  have he : ∀ᶠ z in 𝓝 (0 : E), z ∈ Metric.closedBall 0 1 :=
    Metric.closedBall_mem_nhds _ zero_lt_one
  simp_rw [zoom_eq]
  exact integral_paths Measure.addHaar K hz
    ((tendsto_snd.eventually he).mono fun _ => eq (cg _))
    (he.mono fun _ => eq cg₀)

public lemma cd {f : E → F} (hf : Continuous f) {s : ℝ} (hs : s ≠ 0) :
    ContDiff ℝ ∞ (avg f s) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  let z (y : E) := s⁻¹ • (y - x)
  have hz : ContDiffAt ℝ ∞ z x :=
    contDiffAt_const.smul (contDiffAt_id.sub contDiffAt_const)
  have ha := (zoom (l := pure ()) (s₀ := s) (x₀ := x)
    (fun _ => (contDiff_zero.mpr hf).contDiffAt.tendsCAt) (fun _ => hf)
    tendsto_const_nhds tendsto_const_nhds).contDiffAt
  have he : z x = 0 := by simp [z]
  rw [← he] at ha
  simpa only [Function.comp_def, z, smul_inv_smul₀ hs, add_sub_cancel] using ha.comp x hz

lemma slow {t s : I → ℝ} {s₀ : ℝ}
    (h : ∀ y, TendsCAt 0 l f f₀ y) (hc : ∀ i, Continuous (f i))
    (hs : Tendsto s l (𝓝 s₀)) (hne : ∀ i, s i ≠ 0)
    (hi : Slow l t (fun i => (s i)⁻¹)) (x : E) :
    SlowCAt l t (fun i => avg (f i) (s i)) x where
  smooth := .of_forall fun _ => (cd (hc _) (hne _)).contDiffAt
  jet j := by
    -- Zoomed around varying points near x.
    let L := l ×ˢ 𝓝 x
    have fst : Tendsto Prod.fst L l := tendsto_fst
    have hz := zoom (fun y => (h y).reindex fst) (fun _ => hc _) (hs.comp fst) tendsto_snd
    have hj : (j : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    have hb := (hz.tendsto_jet j hj).comp (tendsto_id.prodMk tendsto_const_nhds)
    refine (((hi.pow j).comp fst).smul (Slow.of_tendsto hb)).congr ?_
    apply Eventually.of_forall
    rintro ⟨i, p⟩
    let a := avg (f i) (s i)
    have ha : ContDiff ℝ j (fun y => a (p + y)) :=
      ((cd (hc _) (hne _)).of_le hj).comp (contDiff_const.add contDiff_id)
    change (s i)⁻¹ ^ j • iteratedFDeriv ℝ j (fun y => a (p + s i • y)) 0 =
      iteratedFDeriv ℝ j a p
    rw [congrFun (iteratedFDeriv_comp_const_smul (s i) ha) 0,
      iteratedFDeriv_comp_add_left, smul_zero, add_zero, inv_pow,
      inv_smul_smul₀ (pow_ne_zero _ (hne i))]

end Mollify

@[expose] public section

/-! ## Fine expansion comparisons

The basic comparison with square budget, plus high derivative asymptotics
for the first member (for each fixed launch, as the window deepens).
-/

section

open BaseStation (P)

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

structure Fine [Era] (k : ℕ) (f g : Slot → E → F) (z : E → F) (x : E) : Prop
    extends Near k deep weight f g z x where
  slow (n : ℕ) : SlowCAt (atBot : Filter ℤ) (fun j => j) (fun j => f (n, j)) x

namespace Fine

lemma move_slow {f : Slot → E → F} (n : ℕ) {x : E}
    (h : SlowCAt (atBot : Filter ℤ) (fun j => j) (fun j => f (n,j)) x) (d : ℤ) :
    SlowCAt (atBot : Filter ℤ) (fun j => j) (fun j => f (move d (n,j))) x := by
  refine (h.reindex (tendsto_atBot_add_const_right _ d tendsto_id)).time_le
    (B := |(d : ℝ)|) zero_lt_one ?_
  exact .of_forall fun _ => by simp only [id_eq, Int.cast_add, one_mul]; exact abs_add_le _ _

variable [Era] {k : ℕ} {f g : Slot → E → F} {z : E → F} {x : E}

lemma congr (h : Fine k f g z x) {f' g' : Slot → E → F} {z' : E → F}
    (hf : ∀ᶠ p in deep ×ˢ 𝓝 x, f p.1 p.2 = f' p.1 p.2)
    (hg : ∀ᶠ p in deep ×ˢ 𝓝 x, g p.1 p.2 = g' p.1 p.2)
    (hz : z =ᶠ[𝓝 x] z') :
    Fine k f' g' z' x :=
  ⟨h.toNear.congr hf hg hz,
    fun n => (h.slow n).congr (((tendsto_deeper_mk n).prodMap tendsto_id).eventually hf)⟩

lemma compare (h : Fine k f g z x) {g'} (hc : Near k deep weight g g' z x) :
    Fine k f g' z x :=
  ⟨h.toNear.trans hc, h.slow⟩

lemma moveBy (h : Fine k f g z x) (d : ℤ) :
    Fine k (fun i => f (move d i)) (fun i => g (move d i)) z x :=
  ⟨h.toNear.moveBy d, fun n => move_slow n (h.slow n) d⟩

lemma prodMk (h : Fine k f g z x) {f' g' : Slot → E → G} {z'}
    (h' : Fine k f' g' z' x) :
    Fine k (fun i y => (f i y, f' i y)) (fun i y => (g i y, g' i y)) (fun y => (z y, z' y)) x :=
  ⟨h.toNear.prodMk h'.toNear, fun n => (h.slow n).prodMk (h'.slow n)⟩

lemma fixed (hz : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ z y) :
    Fine k (fun _ => z) (fun _ => z) z x :=
  ⟨.refl (hz.self_of_nhds.of_le (WithTop.coe_le_coe.mpr le_top)).tendsCAt,
    fun _ => slowCAt_fixed hz⟩

lemma post [CompleteSpace G] (h : Fine k f g z x)
    {φ : F → G} (hφ : ∀ᶠ w in 𝓝 (z x), ContDiffAt ℝ ∞ φ w) :
    Fine k (fun i y => φ (f i y)) (fun i y => φ (g i y)) (fun y => φ (z y)) x :=
  ⟨h.toNear.post (hφ.self_of_nhds.of_le (WithTop.coe_le_coe.mpr le_top)),
    fun n => (h.slow n).andThen (h.left.reindex (tendsto_deeper_mk n)).tendsto
      (slowCAt_fixed hφ)⟩

lemma pre {y : G} {φ : G → E} (h : Fine k f g z (φ y))
    (hφ : ∀ᶠ w in 𝓝 y, ContDiffAt ℝ ∞ φ w) :
    Fine k (fun i y => f i (φ y)) (fun i y => g i (φ y)) (fun y => z (φ y)) y :=
  ⟨h.toNear.pre (hφ.self_of_nhds.of_le (WithTop.coe_le_coe.mpr le_top)).tendsCAt,
    fun n => (slowCAt_fixed hφ).andThen (hφ.self_of_nhds.continuousAt.tendsto.comp tendsto_snd)
      (h.slow n)⟩

end Fine

lemma fine_spread [Era] [BaseStation] [BaseOK]
    {k : ℕ} {f b : ℕ → V 4 → F} {z : V 4 → F} (a : ℝ)
    (ref : Function.Periodic z (tx P 0)) (per : ∀ n, Function.Periodic (b n) (tx P 0))
    (h : ∀ p : V 4, p 0 ∈ Ico (a-P) a →
      Fine k (spread f) (fun i => b (page i)) z p)
    (p : V 4) (step : Near k atTop price (fun n => b (n+1)) b z p) :
    Fine k (spread f) (fun i => b (page i)) z p := by
  obtain ⟨d, hd⟩ := exists_phase a p
  refine Fine.compare ?_ (step.pages d)
  refine (((h _ hd).moveBy d).pre (.of_forall fun _ => (cd_wake _).contDiffAt)).congr ?_
    (.of_forall fun _ => periodic_wake (per _) _ _)
    (.of_forall fun _ => periodic_wake ref _ _)
  filter_upwards with ⟨i, y⟩
  simp only [spread, move, wake_before]

end

end

/-! ## Pagewise mollification and blending -/

open BaseStation (P)
open PDE

variable [Era] [BaseStation]

public structure Background (k : ℕ) {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : ℕ → V 4 → F) (z : V 4 → F) (f : ℕ → V 4 → F) : Prop where
  smooth (n) : ContDiff ℝ ∞ (f n)
  per (n) : PerOn univ (f n)
  fine (p) : Fine k (spread f) (fun i => b (page i)) z p

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

section
omit [Era]

def mix (v : ℝ × F × F) : F :=
  v.2.2 + taper P v.1 • (v.2.1 - v.2.2)

lemma cd_mix : ContDiff ℝ ∞ (mix (F := F)) :=
  contDiff_snd.snd.add (((cd_taper P).comp contDiff_fst).smul
    (contDiff_snd.fst.sub contDiff_snd.snd))

def blend (m : ℕ → V 4 → F) (n : ℕ) (p : V 4) : F :=
  let i := (n, cycle P (p 0))
  mix (p 0 - i.2 * P, m (page i) p, m (page (move 1 i)) p)

lemma per_blend {m : ℕ → V 4 → F} (h : ∀ n, PerOn univ (m n)) (n) :
    PerOn univ (blend m n) := by
  refine PerOn.mk fun p hp v => ?_
  simp only [blend, time_add_latt4, (h _).add_latt4 hp]

lemma blend_eq [BaseOK] (m : ℕ → V 4 → F) (i : Slot) {p : V 4}
    (ht : p 0 - i.2 * P ∈ Ioo (-(P/2)) P) :
    blend m i.1 p =
      mix (p 0 - i.2 * P, m (page i) p, m (page (move 1 i)) p) := by
  have hP := BaseOK.P_pos
  simp only [blend]
  rcases le_or_gt 0 (p 0 - i.2 * P) with h|h
  · rw [(cycle_eq_iff hP).mpr ⟨sub_nonneg.mp h, sub_lt_iff_lt_add'.mp ht.2⟩]
  · have e : p 0 - ((i.2 - 1 : ℤ) : ℝ) * P ∈ Ioo (P/2) P := by
      rw [Int.cast_sub, Int.cast_one, sub_mul, one_mul, ← sub_add]
      exact ⟨by linarith only [ht.1], add_lt_of_neg_left _ h⟩
    have cyc : cycle P (p 0) = i.2 - 1 :=
      (cycle_eq_iff hP).mpr
        ⟨sub_nonneg.mp ((half_pos hP).trans e.1).le, sub_lt_iff_lt_add'.mp e.2⟩
    have low := h.le.trans (by positivity : 0 ≤ P/4)
    have mv : move 1 (i.1, i.2 - 1) = i := by simp [move]
    simp only [mix, cyc, mv, taper_zero hP e.1.le, zero_smul, add_zero, taper_one hP low,
      one_smul, add_sub_cancel]

lemma smooth_blend [BaseOK] {m : ℕ → V 4 → F} (h : ∀ n, ContDiff ℝ ∞ (m n)) (n) :
    ContDiff ℝ ∞ (blend m n) := by
  refine contDiff_iff_contDiffAt.mpr fun p => ?_
  let i : Slot := (n, cycle P (p 0))
  let t : V 4 → ℝ := fun q => q 0 - i.2 * P
  have hc : ContDiff ℝ ∞ t := (contDiff_apply ..).sub contDiff_const
  have ht : t p ∈ Ico 0 P := phase_mem BaseOK.P_pos _
  have he := hc.continuous.continuousAt.eventually
    (Ioo_mem_nhds ((neg_lt_zero.mpr (half_pos BaseOK.P_pos)).trans_le ht.1) ht.2)
  exact (cd_mix.comp (hc.prodMk ((h _).prodMk (h _)))).contDiffAt.congr_of_eventuallyEq
    (he.mono fun _ => blend_eq m i)

lemma spread_blend [BaseOK] {m : ℕ → V 4 → F}
    (h : ∀ n, Function.Periodic (m n) (tx P 0)) (i : Slot) {p : V 4}
    (ht : p 0 ∈ Ioo (-(P/2)) P) :
    spread (blend m) i p = mix (p 0, m (page i) p, m (page (move 1 i)) p) := by
  have e : wake i.2 p 0 - i.2 * P = p 0 := add_sub_cancel_left _ _
  rw [spread, blend_eq m i (e.symm ▸ ht), periodic_wake (h _), periodic_wake (h _), e]

end

omit [Era] [BaseStation] in
public lemma page_bound (n : ℕ) (j : ℤ) :
    |(page (n,j) : ℝ)| ≤ 1 * |(j : ℝ)| + n := by
  rw [one_mul, abs_of_nonneg (Nat.cast_nonneg _), add_comm]
  simp only [page, pageIndex, Nat.cast_add]
  gcongr
  exact_mod_cast (show ((-j).toNat : ℤ) ≤ |j| by
    have := neg_le_abs j; have := abs_nonneg j; omega)

omit [BaseStation] in
public lemma Fine.of_pages {m b : ℕ → V 4 → F} {z : V 4 → F} {p} {k : ℕ}
    (h : Near k atTop price m b z p) (hs : SlowCAt (atTop : Filter ℕ) (fun n => n) m p) :
    Fine k (fun i => m (page i)) (fun i => b (page i)) z p :=
  ⟨h.reindex page_tendsto, fun n =>
    (hs.reindex (page_tendsto.comp (tendsto_deeper_mk n))).time_le zero_lt_one
      (.of_forall (page_bound n))⟩

variable [BaseOK] [CompleteSpace F] {b : ℕ → V 4 → F} {z : V 4 → F} {k : ℕ}

lemma background_blend (per : ∀ n, Function.Periodic (b n) (tx P 0))
    (ref : Function.Periodic z (tx P 0))
    (step : ∀ p, Near k atTop price (fun n => b (n+1)) b z p)
    {m : ℕ → V 4 → F}
    (smooth : ∀ n, ContDiff ℝ ∞ (m n))
    (space : ∀ n, PerOn univ (m n)) (time : ∀ n, Function.Periodic (m n) (tx P 0))
    (fine : ∀ p, Fine k (fun i => m (page i)) (fun i => b (page i)) z p) :
    Background k b z (blend m) where
  smooth := smooth_blend smooth
  per := per_blend space
  fine p := by
    refine fine_spread P ref per ?_ p (step p)
    intro q hq
    rw [sub_self] at hq
    have he := ((continuous_apply 0).tendsto q).eventually
      (Ioo_mem_nhds ((neg_lt_zero.mpr (half_pos BaseOK.P_pos)).trans_le hq.1) hq.2)
    have f := fine q
    have next := (f.moveBy 1).compare ((step q).pages 1)
    have ht : ContDiff ℝ ∞ (fun p : V 4 => p 0) := contDiff_apply ..
    refine (((Fine.fixed (.of_forall fun _ => ht.contDiffAt)).prodMk (f.prodMk next)).post
      (.of_forall fun _ => cd_mix.contDiffAt)).congr ?_ ?_ ?_
    · exact (tendsto_snd.eventually he).mono fun _ ht => (spread_blend time _ ht).symm
    · exact .of_forall fun _ => by simp only [mix, sub_self, smul_zero, add_zero]
    · exact .of_forall fun _ => by simp only [mix, sub_self, smul_zero, add_zero]

public theorem exists_background (hc : ∀ n, Continuous (b n))
    (space : ∀ n, PerOn univ (b n)) (time : ∀ n, Function.Periodic (b n) (tx P 0))
    (ref : Function.Periodic z (tx P 0))
    (step : ∀ p, Near k atTop price (fun n => b (n+1)) b z p)
    (lim : ∀ p, TendsCAt (k+1 : ℕ) atTop b z p) :
    ∃ f, Background k b z f := by
  let s n := β n ^ 3
  have hne (n) : s n ≠ 0 := pow_ne_zero _ (β_pos n).ne'
  let m n := Mollify.avg (b n) (s n)
  refine ⟨blend m, background_blend time ref step (fun n => Mollify.cd (hc n) (hne n)) ?_
    (fun n => Mollify.periodic (time n) _) (fun p => Fine.of_pages ?_ ?_)⟩
  · exact fun n => PerOn.mk fun _ _ _ =>
      Mollify.periodic (fun _ => (space n).add_latt4 trivial _) _ _
  · have hs : Tendsto s atTop (𝓝 0) := by simpa using tendsto_β.pow 3
    refine Mollify.near lim hc hs (tendsto_β.congr ?_) p
    intro n
    unfold s
    rw [price, pow_succ _ 2, inv_mul_cancel_left₀ (pow_ne_zero _ (β_pos _).ne')]
  · refine Mollify.slow (fun _ => (lim _).of_le (by simp)) hc (tendsto_β.pow 3) hne ?_ p
    simpa only [s, ← inv_pow] using slow_invβ.pow 3

end

/-!
# The expanding prototype

We make smooth inputs to the expanding problem. They must be
**exact** on a buffer, even with cosmological constant and length
drift. Away from it they still need to be significantly more accurate
than the target tracks. We get this by splicing an exact buffer field
to a smoothed background made from the book, estimating in each
expansion window with the square budget (`price`, `weight`).

The `Fine` estimates include subexponential high derivative control
in the past.
-/

open _root_.Set _root_.Filter World PDE
open BaseStation (P)
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise

local notation "X" => V 4
local notation "M" => Mat 4 4

/-! ### Backgrounds -/

public class Shelf [Target] [Era] [BaseStation] [Issue] where
  bg : ℕ → X → M
  stock : Background order2 Issue.e BaseStation.e bg

section

variable [Target] [Era] [BaseStation] [BaseOK] [Issue]
  [BiSeries] [BiGauge] [ECore] [Interior.Scene] [OnSchedule]

public theorem shelf_exists : Nonempty Shelf := by
  have step (p) : Near order2 atTop price (fun n => Issue.e (n+1)) Issue.e BaseStation.e p := by
    apply Near.of_small tends_price
      ((OnSchedule.book.limit p).of_le (by exact_mod_cast order2_le))
    simpa only [slack_eq] using! OnSchedule.book.step p
  have h : order2 + 1 ≤ reserve Target.r := by unfold order2 reserve; omega
  obtain ⟨f, hf⟩ := exists_background (fun i => (OnSchedule.book.reg i).continuous)
    OnSchedule.book.per OnSchedule.book.time BaseOK.period_e step
    (fun p => (OnSchedule.book.limit p).of_le (by exact_mod_cast h))
  exact ⟨⟨f, hf⟩⟩

@[expose, instance_reducible] public def makeShelf : Shelf :=
  Classical.choice shelf_exists

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Merger.makeShelf

end

/-! ### Overlap margins and masks -/

@[expose] public def hem [BaseStation] [IZone] :=
  min (min (IZone.a/4) (P/4)) (1/4)

namespace Splice

variable [BaseStation] [IZone]

public lemma hem_le_zone : hem ≤ IZone.a/4 := (min_le_left ..).trans (min_le_left ..)
public lemma hem_le : hem ≤ 1/4 := min_le_right ..

public lemma hem_pos [BaseOK] : 0 < hem :=
  lt_min (lt_min (by have := IZone.pos; positivity)
    (by have := BaseOK.P_pos; positivity)) (by norm_num)

public lemma hem_short [BaseOK] : hem < P :=
  ((min_le_left ..).trans (min_le_right ..)).trans_lt (by linarith only [BaseOK.P_pos])

@[expose] public def sash (u : ℝ) := taper hem (-u - hem/4) * taper 1 (u - 1)

public lemma cd_sash : ContDiff ℝ ∞ sash :=
  ((cd_taper _).comp (contDiff_id.neg.sub contDiff_const)).mul
    ((cd_taper _).comp (contDiff_id.sub contDiff_const))

public lemma sash_one [BaseOK] {u} (hu : u ∈ Icc (-hem/2) (1 + 1/4)) : sash u = 1 := by
  rw [sash, taper_one hem_pos (by linarith only [hu.1]),
    taper_one zero_lt_one (by linarith only [hu.2]), one_mul]

end Splice

namespace Splice

@[expose] public def clock (p : X) := radClock (sp p)
@[expose] public def τ (p : X) := switch p 0
@[expose] public def t' (p : X) := -(p 0)

public lemma cd_clock : ContDiff ℝ ∞ clock := contDiff_radClock.comp contDiff_sp
public lemma cd_τ : ContDiff ℝ ∞ τ := (contDiff_apply ..).comp contDiff_switch
public lemma cd_t' : ContDiff ℝ ∞ t' := (contDiff_apply ..).neg

@[expose] public def transfer (w : X × M × ℝ × ℝ) : M :=
  Real.exp (2 * (w.2.2.1 - w.2.2.2)) •
    (Real.exp (-2 * clock w.1) • pull w.2.1 (jacmat switch w.1))

public lemma cd_transfer : ContDiff ℝ ∞ transfer :=
  (contDiff_const.mul (contDiff_snd.snd.fst.sub contDiff_snd.snd.snd)).exp.smul
    ((contDiff_const.mul (cd_clock.comp contDiff_fst)).exp.smul
      (contDiff_snd.fst.pull ((contDiff_iff_contDiffAt.mpr
        fun _ => contDiff_switch.contDiffAt.jacmat (by decide)).comp contDiff_fst)))

@[expose] public def cross (i : X → M) (c : ℝ → ℝ) (p : X) :=
  transfer (p, i (switch p), c (τ p), c (t' p))

public lemma cross_zero (i) (p) : cross i 0 p = overlap i p := by
  simp only [cross, transfer, Pi.zero_apply, sub_zero, mul_zero, Real.exp_zero, one_smul]
  rfl

public lemma cross_phys (i c p) :
    expanding c (cross i c) p = Coord.pullback switch (contracting c i) p := by
  rw [expanding, cross, transfer, Coord.pullback, contracting, smul_pull]
  simp only [smul_smul, ← Real.exp_add, stamp, τ, t', clock, switch_time]
  congr 2
  ring

variable [BaseStation] [IZone]

@[expose] public def trim (p : X) := taper hem (p 0) * sash (clock p)

public lemma cd_trim : ContDiff ℝ ∞ trim :=
  ((cd_taper hem).comp (contDiff_apply ..)).mul (cd_sash.comp cd_clock)

variable [BaseOK]

public lemma sash_off {p} (hp : clock p ∉ Icc (-hem) 2) :
    ∀ᶠ q in 𝓝 p, sash (clock q) = 0 := by
  filter_upwards [cd_clock.continuous.continuousAt.eventually
    (isClosed_Icc.isOpen_compl.mem_nhds hp)] with q h
  rcases not_and_or.mp h with h|h
  · rw [sash, taper_zero hem_pos (by linarith only [h, hem_pos]), zero_mul]
  · rw [sash, taper_zero zero_lt_one (by linarith only [h]), mul_zero]

public lemma trim_off {p : X} (hp : ¬ (p 0 ≤ hem ∧ clock p ∈ Icc (-hem) 2)) :
    ∀ᶠ q in 𝓝 p, trim q = 0 := by
  rcases not_and_or.mp hp with h|h
  · filter_upwards [(continuous_apply 0).continuousAt.eventually
      (lt_mem_nhds (not_le.mp h))] with q hq
    change hem < q 0 at hq
    rw [trim, taper_zero hem_pos (by linarith only [hq, hem_pos]), zero_mul]
  · filter_upwards [sash_off h] with q hq
    rw [trim, hq, mul_zero]

public lemma buffer_ok {p : X} (ht : p 0 ≤ hem)
    (hx : radClock (sp p) ∈ Icc (-hem) 2) :
    -IZone.a < switch p 0 ∧ rad (sp p) ∈ Ioo 0.124 0.1302 := by
  refine ⟨?_, ?_, small_rad hx.2⟩
  · rw [switch_time]
    linarith only [ht, hx.1, hem_le_zone, hem_pos]
  · have hl : -(1/4) ≤ radClock (sp p) := (neg_le_neg hem_le).trans hx.1
    apply lt_of_lt_of_le _ ((le_radClock_iff (by norm_num)).mp hl)
    unfold radiusAt rim
    linarith only [Real.add_one_le_exp (-(1/4)/100)]

end Splice

/-! ### Splicing one request -/

open Splice

/-- Basic smooth backgrounds, without quantitative properties of Shelf. -/
public class ShelfBg where
  bg : ℕ → X → M
  smooth : ∀ n, ContDiff ℝ ∞ (bg n)
  per : ∀ n, PerOn univ (bg n)

public instance (priority := 50) [Target] [Era] [BaseStation] [Issue] [Shelf] :
    ShelfBg := ⟨Shelf.bg, Shelf.stock.smooth, Shelf.stock.per⟩

section

variable [BaseStation] [IZone] [ShelfBg]

private def insert (r : ERequest) (p : X) :=
  trim p • (cross r.i r.c p - ShelfBg.bg r.n p)

public def Fresh (r : ERequest) : Prop := ContDiff ℝ ∞ (insert r)

open Classical in
private def patch (r : ERequest) (p : X) := if Fresh r then insert r p else 0

private lemma good {r} (h : Fresh r) (p : X) :
    patch r p = insert r p := ite_eq_left h

private lemma bad {r} (h : ¬ Fresh r) (p : X) :
    patch r p = 0 := ite_eq_right h

/-- Background with buffer correction. Disable correction in case
of regularity failure (only relevant to bad or early launches). -/
public def proto (r : ERequest) (p : X) : M :=
  symmMat (ShelfBg.bg r.n p + patch r (Cyl.picker p))

public lemma proto_eq {r} (hr : Fresh r) (p : X) :
    proto r p = symmMat (ShelfBg.bg r.n p +
      trim (Cyl.picker p) • (cross r.i r.c (Cyl.picker p) - ShelfBg.bg r.n (Cyl.picker p))) := by
  rw [proto, good hr]
  rfl

public lemma proto_smooth (r) : ContDiff ℝ ∞ (proto r) := by
  have h : ContDiff ℝ ∞ (patch r) := by
    by_cases he : Fresh r
    · rw [funext (good he)]
      exact he
    · rw [funext (bad he)]
      exact contDiff_const
  exact symmMat.contDiff.comp ((ShelfBg.smooth _).add (h.comp Cyl.contDiff_picker))

public lemma proto_symm (r p) : (proto r p).IsSymm := isSymm_symmMat _

public lemma proto_per (r) : PerOn univ (proto r) :=
  ((ShelfBg.per _).prodMk Cyl.picker_per).comp (fun z => symmMat (z.1 + patch r z.2))

variable [BaseOK]

private lemma insert_tends {k : ℕ∞ω} (hk : k ≤ ∞)
    {s : ℕ → ERequest} {r : ERequest}
    (hn : ∀ᶠ j in atTop, (s j).n = r.n)
    (hi : ∀ p : X, -IZone.a < p 0 → rad (sp p) < 0.1302 →
      TendsCAt k atTop (fun j => (s j).i) r.i p)
    (hc : ∀ t, TendsCAt k atTop (fun j => (s j).c) r.c t) (p : X) :
    TendsCAt k atTop (fun j => insert (s j)) (insert r) p := by
  by_cases hp : p 0 ≤ hem ∧ clock p ∈ Icc (-hem) 2
  · obtain ⟨t, -, x⟩ := buffer_ok hp.1 hp.2
    have hi' := (contDiff_switch.of_le hk).contDiffAt.tendsCAt.andThen
      (hi _ t (by rwa [sp_switch]))
    have ht := (cd_τ.of_le hk).contDiffAt.tendsCAt.andThen (hc (τ p))
    have ht' := (cd_t'.of_le hk).contDiffAt.tendsCAt.andThen (hc (t' p))
    have w := (contDiffAt_id.tendsCAt.prodMk (hi'.prodMk (ht.prodMk ht'))).post
      (cd_transfer.of_le hk).contDiffAt
    have b := ((ShelfBg.smooth r.n).of_le hk).contDiffAt (x := p)
    refine ((cd_trim.of_le hk).contDiffAt.tendsCAt.smul (w.sub b.tendsCAt)).congr ?_ (.refl ..)
    filter_upwards [tendsto_fst.eventually hn] with ⟨j, q⟩ e
    rw [insert, e]
    rfl
  · have e : ∀ᶠ q in 𝓝 p, ∀ a, 0 = insert a q :=
      (trim_off hp).mono fun q h a => by rw [insert, h, zero_smul]
    exact tendsCAt_fixed.congr ((tendsto_snd.eventually e).mono fun _ h => h _) (e.mono fun _ h => h _)

public lemma proto_tends [Target] {s r} (hr : Fresh r) (hs : ∀ j, Fresh (s j)) (h : EVary s r)
    (p : X) :
    TendsCAt (reserve Target.r) atTop (fun j => proto (s j)) (proto r) p := by
  have hk : (↑(reserve Target.r) : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have a := (Cyl.contDiff_picker.of_le hk).contDiffAt.tendsCAt.andThen
    (insert_tends hk h.index (fun _ => h.i) h.c (Cyl.picker p))
  refine ((((ShelfBg.smooth r.n).of_le hk).contDiffAt.tendsCAt.add a).clm symmMat).congr ?_ ?_
  · filter_upwards [tendsto_fst.eventually h.index] with ⟨j,q⟩ e
    rw [proto, good (hs j), e]
  · filter_upwards with q
    rw [proto, good hr]

end

open scoped Assembly.Target

section

variable [Run] [BaseStation] [BaseOK] [IZone] [IField] [ShelfBg]
  [IShallow] [IRule]

public lemma fresh_requests : ∀ᶠ n in atTop, Fresh (request n) := by
  filter_upwards [IShallow.drift, IShallow.smooth] with n hc hs
  have hi {p : X} (t : -IZone.a < p 0) (x : rad (sp p) < 0.1302) :
      ContDiffAt ℝ ∞ (IField.i n) p := by
    have cd : ContDiff ℝ ∞ (fun q : X => Real.exp (2 * stamp (IField.c n) (q 0))) :=
      (contDiff_const.mul (((contDiff_apply ..).neg).add (hc.2.comp (contDiff_apply ..)))).exp
    refine ((cd.contDiffAt.inv (Real.exp_pos _).ne').smul
      (hs p (by rwa [IRule.eq]) x).1).congr_of_eventuallyEq ?_
    filter_upwards with q
    exact (inv_smul_smul₀ (Real.exp_pos (2 * stamp (IField.c n) (q 0))).ne' _).symm
  exact contDiff_iff_contDiffAt.mpr fun p => (insert_tends le_rfl
    (s := fun _ => request n) (.of_forall fun _ => rfl)
    (fun _ t x => (hi t x).tendsCAt) (fun _ => hc.2.contDiffAt.tendsCAt) p).contDiffAt

public lemma proto_match :
    ∀ᶠ n in atTop, ∀ p : X, p 0 ≤ hem / 4 →
      radClock (sp p) ∈ Icc (-hem/2) (1 + 1/4) →
      expanding (IField.c n) (proto (request n)) p =
        Coord.pullback switch (IField.phys n) p := by
  filter_upwards [fresh_requests, IShallow.smooth] with n hn hs
  intro p ht hx
  obtain ⟨t, -, x⟩ := buffer_ok (p := p) (by linarith only [hem_pos, ht])
    ⟨by linarith only [hem_pos, hx.1], hx.2.trans (by norm_num)⟩
  have symm := (hs (switch p) (by rwa [IRule.eq]) (by rwa [sp_switch])).2.isSymm
  rw [expanding, proto, Cyl.picker_eq (x.trans (by norm_num)), good hn, insert, trim,
    taper_one hem_pos ht, clock, sash_one hx, one_mul, one_smul, add_sub_cancel, ← map_smul]
  change symmMat (expanding (IField.c n) (cross (IField.i n) (IField.c n)) p) = _
  rw [cross_phys]
  exact symmMat_of_isSymm (symm.pull _)

end

/-! ### Fine splice estimate -/

namespace Fine

variable [Era] {k : ℕ} {f : Slot → X → M} {p : X}

/-- Taper a fine error. The error model only needs to represent the
actual field when tapering within the nonpositive cycles. -/
lemma tapering [BaseStation] [BaseOK] (h : Fine k f 0 0 p)
    {a} (ha : a ∈ Ioo 0 P) (hp : p 0 ∈ Ico (a-P) a)
    (F : Slot → X → M) (he : ∀ i : Slot, i.2 ≤ 0 → ∀ x, f i x = F i x) :
    Fine k (fun i x => taper a (wake i.2 x 0) • F i x) 0 0 p := by
  constructor
  · apply taper_cases ha hp
    · intro l _ off
      refine (Near.refl tendsCAt_fixed).congr ?_ (.of_forall fun _ => rfl) (.refl ..)
      filter_upwards [off] with z e
      rw [e, zero_smul]
      rfl
    · intro l le nonpos χ hc on
      have aux := ((Fine.fixed (.of_forall fun _ => hc.contDiffAt)).prodMk h).post
        (φ := fun z => z.1 • z.2) (.of_forall fun _ => contDiffAt_fst.smul contDiffAt_snd)
      refine (aux.toNear.filter_mono le).congr ?_ (.of_forall fun _ => smul_zero _)
        (.of_forall fun _ => smul_zero _)
      filter_upwards [on, tendsto_fst.eventually nonpos] with z e hi
      rw [e, he _ hi]
  · intro n
    refine (h.slow n).congr ?_
    filter_upwards [tendsto_fst.eventually (eventually_le_atBot (-1)),
      tendsto_snd.eventually ((continuous_apply 0).continuousAt.eventually (gt_mem_nhds hp.2))]
      with ⟨k, x⟩ hk hx
    change k ≤ -1 at hk
    change x 0 < a at hx
    have low : wake k x 0 ≤ a/4 := by
      rw [time_wake]
      have h : (k:ℝ) ≤ -1 := by exact_mod_cast hk
      linarith only [mul_le_mul_of_nonneg_right h BaseOK.P_pos.le, ha.1, ha.2, hx]
    rw [he _ (hk.trans (by decide))]
    dsimp only
    rw [taper_one ha.1 low, one_smul]

lemma disable (h : Fine k f 0 0 p) (enable : ℕ → Prop)
    {F : Slot → X → M} (on : ∀ i : Slot, enable i.1 → f i = F i)
    (off : ∀ i : Slot, ¬ enable i.1 → 0 = F i) :
    Fine k F 0 0 p := by
  constructor
  · apply Near.split (fun i => enable i.1)
    · intro l le e
      exact (h.toNear.filter_mono le).congr ((tendsto_fst.eventually e).mono fun _ he =>
        congrFun (on _ he) _) (.of_forall fun _ => rfl) (.refl ..)
    · intro l _ e
      exact (Near.refl tendsCAt_fixed).congr ((tendsto_fst.eventually e).mono fun _ he =>
        congrFun (off _ he) _) (.of_forall fun _ => rfl) (.refl ..)
  · intro n
    by_cases e : enable n
    · exact (h.slow n).congr (.of_forall fun z => congrFun (on (n, z.1) e) _)
    · exact (slowCAt_fixed (.of_forall fun _ => contDiffAt_const (c := (0 : M)))).congr
        (.of_forall fun z => congrFun (off (n, z.1) e) z.2)

lemma retarget {g g' : Slot → X → M} {z z'} (h : Fine k f g z p)
    (ht : TendsCAt k deep g' z' p)
    (he : TendsCAt k deep (fun i x => weight i • (g i x - g' i x)) 0 p) :
    Fine k f g' z' p := by
  refine ⟨Near.of_small tends_weight ht ?_, h.slow⟩
  simpa only [← smul_add, sub_add_sub_cancel, Pi.zero_apply, add_zero] using! h.small.add he

end Fine

namespace Splice

/-- Imitate the transferred field in an E window. This gives good
estimates even if artificially evaluated after the splice has been
turned off. -/
@[expose] public def pretend [BaseStation] [IField] (i : Slot) :=
  cross (copy (deepen i)) (increment i)

public lemma pretend_eq [BaseStation] [Run] [IField] {i : Slot} (hi : i.2 ≤ 0) (p : X) :
    pretend i p = cross (request i.1).i (request i.1).c (wake i.2 p) := by
  have sw : switch (wake i.2 p) = tx ((deepen i).2 * P) 0 + switch p := by
    rw [wake, add_comm, switch_add (sp_tx ..), add_comm, sub_eq_add_neg]
    congr 1
    have e : ((deepen i).2 : ℤ) = -i.2 := Int.toNat_of_nonneg (neg_nonneg.mpr hi)
    have e' : ((deepen i).2 : ℝ) = - (i.2 : ℝ) := by exact_mod_cast e
    rw [e', neg_mul, ← tx_neg, neg_zero]
  have jc : jacmat switch (wake i.2 p) = jacmat switch p := by
    simp only [jacmat, pd, fderiv_switch_eq (sp_wake i.2 p)]
  have cl : clock (wake i.2 p) = clock p := by simp only [clock, sp_wake]
  have t : τ (wake i.2 p) = -(i.2 * P) + τ p := by
    simp only [τ, switch_time, sp_wake, time_wake]
    abel
  simp only [pretend, cross, transfer, increment, t', time_wake, neg_add, t, jc, sw, cl,
    sub_sub_sub_cancel_right]
  rfl

variable [Run] [IField] [Era] [BaseStation] [BiSeries] [Supply]

lemma fine_drift (j : ℕ) (s) : Fine j increment 0 0 s := by
  refine ⟨Supply.drift .., fun n => ⟨?_, ?_⟩⟩
  · exact .of_forall fun _ =>
      ((Supply.smooth n).contDiffAt.comp _ (contDiffAt_const.add contDiffAt_id)).sub contDiffAt_const
  · intro k
    exact Slow.of_tendsto (((Supply.drift k s).left.reindex (tendsto_deeper_mk n)).tendsto_jet k le_rfl)

lemma fine_copy {p : X} (ht : -IField.margin < p 0) (hx : rad (sp p) < 0.1302) :
    Fine order2 (fun i => copy (deepen i)) (fun i => BiSeries.i (page i)) BaseStation.i p := by
  have hx' := hx.trans (show (0.1302:ℝ) < 0.1304 by norm_num)
  refine ⟨?_, fun n => ?_⟩
  · simpa only [weight, page, pageIndex, deepen] using!
      (((Supply.near ht hx').of_le order2_le).reindex deepen_tendsto)
  simp only [deepen]
  refine ((Supply.slow n ht hx').reindex tendsto_toNat).time_le (B := 0) zero_lt_one ?_
  simpa only [page, pageIndex, zero_add, Nat.cast_zero] using
    (Eventually.of_forall (page_bound 0) (f := atBot))

variable [IZone] [IRule] [BaseOK] [Issue] [BiGauge] [ECore] [Interior.Scene] [OnSchedule]

lemma fine_pretend {p : X} (ht : p 0 ≤ hem) (hx : clock p ∈ Icc (-hem) 2) :
    Fine order2 pretend (fun i => Issue.e (page i)) BaseStation.e p := by
  obtain ⟨t, -, x⟩ := buffer_ok ht hx
  have gi := (fine_copy (p := switch p) (by rwa [IRule.eq]) (by rwa [sp_switch])).pre
    (.of_forall fun _ => contDiff_switch.contDiffAt)
  have d := fine_drift order2
  have c := ((d (τ p)).pre (.of_forall fun _ => cd_τ.contDiffAt)).prodMk
    ((d (t' p)).pre (.of_forall fun _ => cd_t'.contDiffAt))
  have f : Fine order2 pretend
      (fun i => cross (BiSeries.i (page i)) 0) (cross BaseStation.i 0) p :=
    ((Fine.fixed (.of_forall fun _ => contDiffAt_id)).prodMk (gi.prodMk c)).post
      (.of_forall fun _ => cd_transfer.contDiffAt)
  have h := OnSchedule.book
  refine f.retarget (((h.limit p).of_le (by exact_mod_cast order2_le)).reindex page_tendsto) ?_
  simpa only [cross_zero, slack_eq] using!
    (h.matches_cost p ⟨le_trans (by linarith only [hem_le]) hx.1, hx.2⟩).reindex page_tendsto

variable [Shelf]

def strip (i : Slot) (p : X) :=
  sash (clock p) • (pretend i p - spread Shelf.bg i p)

lemma fine_strip {p : X} (ht : p 0 ≤ hem) :
    Fine order2 strip 0 0 p := by
  by_cases hx : clock p ∈ Icc (-hem) 2
  · have χ := cd_sash.comp cd_clock
    have f := ((Fine.fixed (.of_forall fun _ => χ.contDiffAt)).prodMk
      ((fine_pretend ht hx).prodMk (Shelf.stock.fine p))).post
      (φ := fun z => z.1 • (z.2.1 - z.2.2))
      (.of_forall fun _ => contDiffAt_fst.smul (contDiffAt_snd.fst.sub contDiffAt_snd.snd))
    simpa only [sub_self, smul_zero, strip, Function.comp_apply] using! f
  · refine (Fine.fixed (.of_forall fun _ => contDiffAt_const)).congr ?_ (.of_forall fun _ => rfl)
      (.refl ..)
    filter_upwards [tendsto_snd.eventually (sash_off hx)] with z hz
    rw [strip, hz, zero_smul]
    rfl

lemma fine_insert (p : X) :
    Fine order2 (spread fun n => insert (request n)) 0 0 p := by
  refine fine_spread (b := 0) hem (fun _ => rfl) (fun _ _ => rfl) ?_ p (.refl tendsCAt_fixed)
  intro q hq
  let model (i : Slot) (p : X) :=
    sash (clock p) • (cross (request i.1).i (request i.1).c (wake i.2 p) - spread Shelf.bg i p)
  have h : ∀ i : Slot, i.2 ≤ 0 → ∀ p, strip i p = model i p := by
    intro i hi p; rw [strip, pretend_eq hi]
  refine ((fine_strip hq.2.le).tapering ⟨hem_pos, hem_short⟩ hq model h).congr ?_
    (.of_forall fun _ => rfl) (.refl ..)
  filter_upwards with ⟨i, x⟩
  have e : clock (wake i.2 x) = clock x := by rw [clock, sp_wake]; rfl
  rw [spread, insert, trim, e, mul_smul]
  rfl

lemma fine_patch (p : X) :
    Fine order2 (spread fun n => patch (request n)) 0 0 p :=
  (fine_insert p).disable (fun n => Fresh (request n))
    (fun _ h => funext fun _ => (good h _).symm)
    (fun _ h => funext fun _ => (bad h _).symm)

public lemma fine_proto [EBase] (p : X) :
    Fine order2 (spread fun n => proto (request n))
      (fun i => Issue.e (page i)) BaseStation.e p := by
  have h := ((Shelf.stock.fine p).prodMk
    ((fine_patch (Cyl.picker p)).pre (.of_forall fun _ => Cyl.contDiff_picker.contDiffAt))).post
    (φ := fun z => symmMat (z.1 + z.2))
    (.of_forall fun _ => (symmMat (ι := Fin 4)).contDiff.contDiffAt.fun_comp _ (contDiffAt_fst.add contDiffAt_snd))
  refine h.congr ?_ ?_ ?_
  · filter_upwards with ⟨i, x⟩
    have e : Cyl.picker (wake i.2 x) = wake i.2 (Cyl.picker x) := by
      rw [wake, add_comm, Cyl.picker_add_tx, wake, add_comm]
    simp only [spread, proto, e, request]
    rfl
  · filter_upwards with z
    simp only [Pi.zero_apply, add_zero, symmMat_of_isSymm (OnSchedule.book.symm _ _)]
  · filter_upwards with x
    simp only [Pi.zero_apply, add_zero, symmMat_of_isSymm (EBase.sliced _).isSymm]

end Splice

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger
