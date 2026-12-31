module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSettings
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Single-block feedback channels

The basic channel calculus at fixed parameters (cf. V E1, EBoard).
See `Wave.Einstein.Settings` for definitions.

The input field `u` is in general completely arbitrary. Each sensor
reads a single scalar (integral; not expected to be additive on *all*
such inputs). The response field is a sum of these readings times
actuators. If these are smooth then the response is unconditionally
smooth. At any point its germ uses only the readings for actuators with
that point in their closed support. In particular `ChannelsOn` gives
locality and additivity under mere continuity on the corresponding
delayed sampling region.

For settings we give this for the individual lists, and also for the
auxiliary channels: gauge outputs plus **gradient** of scale outputs.
We check that feedback-frozen data use the actual log scale (setting +
feedback), in both auxiliary fields and cosmological term.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Set Filter MeasureTheory Topology

variable {ι E : Type} [Fintype ι]
variable {u v : X 4 → ι → ℝ}

/-- Shared sensor region, delay and regularity.
No compact support needed on actuators (e.g. scale feedback). -/
structure ChannelsOn [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ∞) (W : Set (X 4)) (d : ℝ) (cs : List (Channel ι E)) : Prop where
  sensorCD : ∀ c ∈ cs, ContDiff ℝ k c.sensor
  sensorCompact : ∀ c ∈ cs, HasCompactSupport c.sensor
  sensorSupp : ∀ c ∈ cs, tsupport c.sensor ⊆ W
  actCD : ∀ c ∈ cs, ContDiff ℝ k c.act
  delay : ∀ c ∈ cs, ∀ x ∈ tsupport c.sensor, ∀ y ∈ tsupport c.act, x 0 + d ≤ y 0

namespace Channel

variable (c : Channel ι E)

/-- Sensor integrand. -/
def test (u : X 4 → ι → ℝ) (x : X 4) := ∑ i, c.sensor x i * u x i

theorem read_def (u) : c.read u = ∫ x, c.test u x := rfl

theorem test_of_notMem (u) {x} (h : x ∉ tsupport c.sensor) : c.test u x = 0 := by
  simp [test, image_eq_zero_of_notMem_tsupport h]

theorem read_congr (h : EqOn u v (tsupport c.sensor)) : c.read u = c.read v := by
  have q : c.test u = c.test v := by
    funext x
    by_cases hx : x ∈ tsupport c.sensor
    · unfold test; rw [h hx]
    · rw [test_of_notMem _ _ hx, test_of_notMem _ _ hx]
  rw [read_def, read_def, q]

theorem integrable_test (hc : Continuous c.sensor) (hs : HasCompactSupport c.sensor)
    (hu : ContinuousOn u (tsupport c.sensor)) : Integrable (c.test u) := by
  have h : ContinuousOn (c.test u) (tsupport c.sensor) := by
    unfold test
    fun_prop
  exact (integrableOn_iff_integrable_of_support_subset
    fun _ hx => by_contra fun h => hx (c.test_of_notMem u h)).mp
      (h.integrableOn_compact hs)

@[simp] theorem read_zero : c.read 0 = 0 := by simp [read]

theorem read_add (hu : Integrable (c.test u)) (hv : Integrable (c.test v)) :
    c.read (u + v) = c.read u + c.read v := by
  simp only [read_def, test, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  exact integral_add hu hv

theorem read_sub (hu : Integrable (c.test u)) (hv : Integrable (c.test v)) :
    c.read (u - v) = c.read u - c.read v := by
  simp only [read_def, test, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  exact integral_sub hu hv

theorem read_smul (r : ℝ) (u) : c.read (r • u) = r * c.read u := by
  simp [read, mul_left_comm _ r, ← Finset.mul_sum, integral_const_mul]

/-- A sensor L¹ bound (with harmless dimension factor). -/
def mass : ℝ := (∫ x, ‖c.sensor x‖) * Fintype.card ι

theorem mass_nonneg : 0 ≤ c.mass :=
  mul_nonneg (integral_nonneg fun _ => norm_nonneg _) (Nat.cast_nonneg _)

theorem norm_read_le (hc : Continuous c.sensor) (hs : HasCompactSupport c.sensor)
    {b : ℝ} (hu : ∀ x ∈ tsupport c.sensor, ‖u x‖ ≤ b) : ‖c.read u‖ ≤ c.mass * b := by
  unfold mass
  rw [read_def, mul_assoc, ← integral_mul_const]
  refine norm_integral_le_of_norm_le
    (((hc.integrable_of_hasCompactSupport hs).norm).mul_const _) (Eventually.of_forall fun x => ?_)
  by_cases h : x ∈ tsupport c.sensor
  · calc
      _ ≤ ∑ _i : ι, ‖c.sensor x‖ * b := norm_sum_le_of_le _ fun i _ => by
        rw [norm_mul]
        exact mul_le_mul (norm_le_pi_norm _ _) ((norm_le_pi_norm _ _).trans (hu _ h))
          (norm_nonneg _) (norm_nonneg _)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_left_comm]
  · rw [test_of_notMem _ _ h, image_eq_zero_of_notMem_tsupport h, norm_zero, norm_zero, zero_mul]

end Channel

section

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {cs : List (Channel ι E)} {W : Set (X 4)} {k : ℕ∞} {d : ℝ}

theorem response_nil (u : X 4 → ι → ℝ) :
    response ([] : List (Channel ι E)) u = 0 := rfl

theorem response_cons (c : Channel ι E) (cs u) :
    response (c :: cs) u = c.read u • c.act + response cs u := by
  simp [response]

theorem response_append (cs cs' : List (Channel ι E)) (u) :
    response (cs ++ cs') u = response cs u + response cs' u := by
  simp [response]

theorem response_sum (cs : List (Channel ι E)) (u) :
    response cs u = ∑ i, (cs.get i).read u • (cs.get i).act := by
  unfold response
  conv_lhs => rw [← List.ofFn_get cs, List.map_ofFn, List.sum_ofFn]
  rfl

@[simp] theorem response_zero (cs : List (Channel ι E)) : response cs 0 = 0 := by
  rw [response_sum]
  simp only [Channel.read_zero, zero_smul, Finset.sum_const_zero]

theorem response_smul (cs : List (Channel ι E)) (r : ℝ) (u) :
    response cs (r • u) = r • response cs u := by
  simp only [response_sum, Channel.read_smul, mul_smul, Finset.smul_sum]

/-- Germ at x sees only active actuators. -/
theorem response_germ {x} {f : Channel ι E → ℝ}
    (h : ∀ c ∈ cs, x ∈ tsupport c.act → c.read u = f c) :
    response cs u =ᶠ[𝓝 x] ∑ i, f (cs.get i) • (cs.get i).act := by
  rw [response_sum]
  have : ∀ᶠ y in 𝓝 x, ∀ i,
      (cs.get i).read u • (cs.get i).act y = f (cs.get i) • (cs.get i).act y := by
    refine eventually_all.mpr fun i => ?_
    by_cases hx : x ∈ tsupport (cs.get i).act
    · rw [h _ (cs.get_mem i) hx]; exact Eventually.of_forall fun _ => rfl
    · filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      rw [hy, Pi.zero_apply, smul_zero, smul_zero]
  filter_upwards [this] with y hy
  rw [Finset.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl (fun i _ => hy i)

theorem response_congr {x}
    (h : ∀ c ∈ cs, x ∈ tsupport c.act → EqOn u v (tsupport c.sensor)) :
    response cs u =ᶠ[𝓝 x] response cs v := by
  rw [response_sum cs v]
  exact response_germ (f := fun c => c.read v) fun c hc hx => c.read_congr (h c hc hx)

theorem response_zero_near {x} (u) (h : ∀ c ∈ cs, x ∉ tsupport c.act) :
    response cs u =ᶠ[𝓝 x] 0 := by
  rw [← response_zero cs]
  exact response_congr fun _ hc hx => (h _ hc hx).elim

theorem response_cd (u) (h : ∀ c ∈ cs, ContDiff ℝ k c.act) :
    ContDiff ℝ k (response cs u) := by
  rw [response_sum, Finset.sum_fn]
  exact ContDiff.sum fun i _ => contDiff_const.smul (h _ (cs.get_mem i))

/-- Delayed sensor region for germ at x. -/
def sampleSet (W : Set (X 4)) (d : ℝ) (x : X 4) :=
  {y | y ∈ W ∧ y 0 + d ≤ x 0}

namespace ChannelsOn

variable (h : ChannelsOn k W d cs)
include h

theorem sample {c} (hc : c ∈ cs) {x} (hx : x ∈ tsupport c.act) :
    tsupport c.sensor ⊆ sampleSet W d x :=
  fun _ hy => ⟨h.sensorSupp c hc hy, h.delay c hc _ hy _ hx⟩

theorem germ_congr {x} (hu : EqOn u v (sampleSet W d x)) :
    response cs u =ᶠ[𝓝 x] response cs v :=
  response_congr fun _ hc hx => hu.mono (h.sample hc hx)

theorem congr (hu : EqOn u v W) : response cs u = response cs v :=
  funext fun _ => (h.germ_congr (hu.mono fun _ hy => hy.1)).self_of_nhds

theorem germ_integrable {x} (hu : ContinuousOn u (sampleSet W d x))
    {c} (hc : c ∈ cs) (hx : x ∈ tsupport c.act) :
    Integrable (c.test u) :=
  c.integrable_test (h.sensorCD c hc).continuous (h.sensorCompact c hc)
    (hu.mono (h.sample hc hx))

theorem germ_add {x} (hu : ContinuousOn u (sampleSet W d x))
    (hv : ContinuousOn v (sampleSet W d x)) :
    response cs (u + v) =ᶠ[𝓝 x] response cs u + response cs v := by
  rw [response_sum cs u, response_sum cs v, ← Finset.sum_add_distrib]
  simp_rw [← add_smul]
  exact response_germ (f := fun c => c.read u + c.read v) fun c hc hx =>
    c.read_add (h.germ_integrable hu hc hx) (h.germ_integrable hv hc hx)

theorem germ_sub {x} (hu : ContinuousOn u (sampleSet W d x))
    (hv : ContinuousOn v (sampleSet W d x)) :
    response cs (u - v) =ᶠ[𝓝 x] response cs u - response cs v := by
  have neg : response cs (-v) = -response cs v := by
    simpa only [neg_one_smul] using response_smul cs (-1) v
  simpa only [sub_eq_add_neg, neg] using h.germ_add hu hv.neg

theorem add (hu : ContinuousOn u W) (hv : ContinuousOn v W) :
    response cs (u + v) = response cs u + response cs v :=
  funext fun _ => (h.germ_add (hu.mono fun _ hy => hy.1)
    (hv.mono fun _ hy => hy.1)).self_of_nhds

theorem sub (hu : ContinuousOn u W) (hv : ContinuousOn v W) :
    response cs (u - v) = response cs u - response cs v :=
  funext fun _ => (h.germ_sub (hu.mono fun _ hy => hy.1)
    (hv.mono fun _ hy => hy.1)).self_of_nhds

theorem cd (u) : ContDiff ℝ k (response cs u) := response_cd u h.actCD

omit h in
theorem of_good (hg : ∀ c ∈ cs, c.Good k W d) : ChannelsOn k W d cs :=
  ⟨fun c hc => (hg c hc).sensorCD, fun c hc => (hg c hc).sensorCompact,
   fun c hc => (hg c hc).sensorSupp, fun c hc => (hg c hc).actCD,
   fun c hc => (hg c hc).delay⟩

end ChannelsOn

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem response_onAct (T : (X 4 → E) → X 4 → F) (cs : List (Channel ι E)) (u) :
    response (cs.map (Channel.onAct T)) u = ∑ i, (cs.get i).read u • T (cs.get i).act := by
  unfold response
  conv_lhs => rw [← List.ofFn_get cs, List.map_ofFn, List.map_ofFn, List.sum_ofFn]
  rfl

theorem pd_channel_sum {J : Type} [Fintype J] (j : Fin 4) (x : X 4)
    (a : J → ℝ) (f : J → X 4 → E) (hf : ∀ i, DifferentiableAt ℝ (f i) x) :
    pd j (∑ i, a i • f i) x = ∑ i, a i • pd j (f i) x := by
  rw [Finset.sum_fn, pd_sum _ (fun i _ => (hf i).const_smul (a i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact pd_of j ((hf i).hasFDerivAt.const_smul (a i))

private theorem pds_channel_sum {J : Type} [Fintype J] (a : J → ℝ) (f : J → X 4 → E)
    (hf : ∀ i, ContDiff ℝ k (f i)) (w : List (Fin 4)) (hw : (w.length : ℕ∞) ≤ k) :
    pds w (∑ i, a i • f i) = ∑ i, a i • pds w (f i) := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_comm] at hw
    rw [pds_cons, ih ((le_add_self).trans hw)]
    funext x
    rw [pd_channel_sum _ _ _ _ (fun i =>
      (CAt.pds ((hf i).contDiffAt) w hw).diff1), Finset.sum_apply]
    rfl

theorem pds_response (h : ChannelsOn k W d cs) (u) (w)
    (hw : (w.length : ℕ∞) ≤ k) (x) :
    pds w (response cs u) x = ∑ i, (cs.get i).read u • pds w (cs.get i).act x := by
  rw [response_sum, pds_channel_sum _ _ (fun i => h.actCD _ (cs.get_mem i)) _ hw,
    Finset.sum_apply]
  rfl

end

/-! ## Channels in settings -/

namespace Settings

variable {s : Settings} {k : ℕ∞} {W : Set (X 4)} {d : ℝ}

theorem Channels.gauge_on (h : s.Channels k W d) : ChannelsOn k W d s.gauge :=
  .of_good h.gauge

theorem Channels.constraint_on (h : s.Channels k W d) : ChannelsOn k W d s.constraint :=
  .of_good h.constraint

theorem Channels.cap_on (h : s.Channels k W d) : ChannelsOn k W d s.cap :=
  .of_good h.cap

theorem Channels.scale_on (h : s.Channels k W d) : ChannelsOn k W d s.scale :=
  ⟨fun c hc => (h.scale c hc).sensorCD, fun c hc => (h.scale c hc).sensorCompact,
   fun c hc => (h.scale c hc).sensorSupp,
   fun c hc => (h.scale c hc).actCD.of_le (by exact_mod_cast
     (le_self_add : k ≤ k + 1)), fun c hc => (h.scale c hc).delay⟩

/-- Gauge actuator as auxiliary fields. -/
def gaugeAct (f : VecF) (x : X 4) : Aux ℝ := Raw.aux 0 0 0 (f x)

/-- Scale actuator contributes by its gradient. -/
def scaleAct (f : ScalF) (x : X 4) : Aux ℝ := Raw.aux (grad4 f x) 0 0 0

theorem auxCh_def (s : Settings) :
    s.auxCh = s.gauge.map (Channel.onAct gaugeAct) ++
      s.scale.map (Channel.onAct scaleAct) := rfl

theorem gaugeAct_ts (f) : tsupport (gaugeAct f) ⊆ tsupport f := by
  intro x
  contrapose!
  rw [notMem_tsupport_iff_eventuallyEq, notMem_tsupport_iff_eventuallyEq]
  intro hx
  filter_upwards [hx] with y hy
  unfold gaugeAct
  rw [hy]
  ext i; cases i <;> rfl

theorem scaleAct_zero {f x} {c : ℝ} (hx : f =ᶠ[𝓝 x] fun _ => c) :
    scaleAct f =ᶠ[𝓝 x] 0 := by
  have h : ∀ᶠ y in 𝓝 x, ∀ i, pd i f y = 0 :=
    eventually_all.mpr fun i => (pd_congr_ev i hx).mono fun _ hy => hy.trans (pd_const _ _)
  filter_upwards [h] with y hy
  ext i; cases i with
  | z i => exact hy i
  | _ => rfl

theorem scaleAct_ts (f) : tsupport (scaleAct f) ⊆ tsupport f := by
  intro x
  contrapose!
  rw [notMem_tsupport_iff_eventuallyEq, notMem_tsupport_iff_eventuallyEq]
  exact scaleAct_zero

private theorem gaugeAct_cd {f} (hf : ContDiff ℝ k f) :
    ContDiff ℝ k (gaugeAct f) := by
  refine contDiff_pi.mpr ?_
  intro i
  cases i with
  | b i => exact contDiff_pi.mp hf i
  | _ => exact contDiff_const

private theorem scaleAct_cd {f} (hf : ContDiff ℝ (↑(k+1 : ℕ∞)) f) :
    ContDiff ℝ k (scaleAct f) := by
  refine contDiff_pi.mpr ?_
  intro i
  cases i with
  | z i =>
    refine contDiff_iff_contDiffAt.mpr fun _ => ?_
    exact CAt.pd hf.contDiffAt i le_rfl
  | _ => exact contDiff_const

theorem Channels.auxCh_on (h : s.Channels k W d) : ChannelsOn k W d s.auxCh := by
  rw [auxCh_def]
  constructor <;> simp only [List.forall_mem_append, List.forall_mem_map]
  · exact ⟨fun c hc => (h.gauge c hc).sensorCD, fun c hc => (h.scale c hc).sensorCD⟩
  · exact ⟨fun c hc => (h.gauge c hc).sensorCompact, fun c hc => (h.scale c hc).sensorCompact⟩
  · exact ⟨fun c hc => (h.gauge c hc).sensorSupp, fun c hc => (h.scale c hc).sensorSupp⟩
  · exact ⟨fun c hc => gaugeAct_cd (h.gauge c hc).actCD,
      fun c hc => scaleAct_cd (h.scale c hc).actCD⟩
  · exact ⟨fun c hc _ hx _ hy => (h.gauge c hc).delay _ hx _ (gaugeAct_ts _ hy),
      fun c hc _ hx _ hy => (h.scale c hc).delay _ hx _ (scaleAct_ts _ hy)⟩

theorem Channels.scale_cd (h : s.Channels k W d) (u) :
    ContDiff ℝ (↑(k+1 : ℕ∞)) (response s.scale u) :=
  response_cd _ (fun c hc => (h.scale c hc).actCD)

theorem Channels.auxCh_formula (h : s.Channels k W d) (u x) :
    response s.auxCh u x =
      Raw.aux (grad4 (response s.scale u) x) 0 0 (response s.gauge u x) := by
  rw [auxCh_def, response_append, response_onAct, response_onAct]
  ext i
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, gaugeAct, scaleAct]
  cases i with
  | z i =>
    simp only [Raw.aux, Pi.zero_apply, smul_zero, Finset.sum_const_zero, zero_add,
      grad4, response_sum]
    refine (pd_channel_sum _ _ _ _ fun j => ?_).symm
    exact CAt.diff (h.scale _ (s.scale.get_mem j)).actCD.contDiffAt le_add_self
  | b i =>
    simp only [Raw.aux, response_sum, Finset.sum_apply, Pi.zero_apply, Pi.smul_apply,
      smul_zero, Finset.sum_const_zero, add_zero]
  | _ =>
    simp only [Raw.aux, Pi.zero_apply, smul_zero, Finset.sum_const_zero, add_zero]

theorem actual_add (s : Settings) (u x) :
    s.actual u x = s.ell x + response s.scale u x := rfl

/-- Feedback-frozen fields use the actual log scale. -/
theorem Channels.a_formula (h : s.Channels k W d) (u) {x} (hx : CAt 1 s.ell x) :
    (s.law.freeze u).a x =
      Raw.aux (grad4 (s.actual u) x) (s.conn x) (s.T x)
        (s.b x + response s.gauge u x) := by
  change s.base.a x + response s.auxCh u x = _
  rw [h.auxCh_formula]
  ext i
  cases i with
  | z i =>
    exact (pd_add i hx.diff1 (CAt.diff (h.scale_cd u).contDiffAt le_add_self)).symm
  | b => rfl
  | _ => exact add_zero _

theorem actual_lam (s : Settings) (u x) :
    (s.law.freeze u).lam x = s.Lambda * Real.exp (2 * s.actual u x) := by
  rw [actual_add, mul_add, Real.exp_add, ← mul_assoc]
  rfl

theorem Channels.actual_congr (h : s.Channels k W d) {u v}
    (he : EqOn u v W) : s.actual u = s.actual v := by
  unfold actual
  rw [h.scale_on.congr he]

theorem Channels.actual_cAt (h : s.Channels k W d) (u) {x}
    (hx : CAt (k+1) s.ell x) : CAt (k+1) (s.actual u) x :=
  hx.add (h.scale_cd u).contDiffAt

end Settings

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER
