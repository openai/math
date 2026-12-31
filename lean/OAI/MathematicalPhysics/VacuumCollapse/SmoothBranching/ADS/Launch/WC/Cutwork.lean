module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.Spool.Clamp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear

/-!
# From short slabs to actual solutions

Results of `Matter`. We use the PEC evolution step (`Clamp`) twice.
We work in both cases centered in time on the slice named in the
trial hypothesis (translate it to t = 0).

* If already a solution in the exterior, force to agree with
  trial for short times. For longer times, unforced system; genuine
  solution in the region guaranteed by propagation, reached up
  to macroscopic times.

* If approximate solution in the exterior, cut away the force
  in that region for short times. We have constraints at launch,
  hence genuine solution in sufficient region for short times;
  it can still agree where the trial was already solving.
  We get better estimates in this case, further exploiting the
  small residual in the exterior.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.Cutwork

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Filter Set Ultra Canvas Years Spool
open scoped ContDiff Real Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

-- Internal development over fixed upstream APIs

set_option linter.unusedSectionVars false

open scoped Price

open SmoothBranching.Extensions
open scoped RealLinear

/-! ## Cutoff utilities -/

def ramp (a w x : ℝ) := Real.smoothTransition ((x - a^2) * (w^2)⁻¹)

variable {a w x : ℝ}

lemma ramp_lo (h : |x| ≤ a) : ramp a w (x^2) = 0 :=
  Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (sq_le_sq.mpr (h.trans (le_abs_self _)))) (inv_nonneg.mpr (sq_nonneg _)))

lemma ramp_hi (ha : 0 ≤ a) (hw : 0 < w) (h : a + w ≤ |x|) : ramp a w (x^2) = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hw 2)]
  have hi : (a+w)^2 ≤ x^2 := sq_le_sq.mpr (by rwa [abs_of_nonneg (add_nonneg ha hw.le)])
  linarith only [hi, mul_nonneg ha hw.le]

lemma cd_ramp : ContDiff ℝ ∞ (ramp a w) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).mul contDiff_const)

section

variable {b : Budget}

lemma all_step (y : Hy ℝ) : AllJetAt b 1 Real.smoothTransition y := by
  have h : Ev (y < 0 ∨ 1 < y ∨ y ∈ Icc (0:ℝ) 1) := by
    apply Ev.of_forall
    intro i
    rcases lt_or_ge y 0 with h|h
    · exact .inl h
    rcases lt_or_ge 1 y with k|k
    · exact .inr (.inl k)
    · exact .inr (.inr ⟨h,k⟩)
  rw [ev_or, ev_or] at h
  rcases h with h|h|h
  · exact AllJetAt.zero.congr (h.mono fun h =>
      (gt_mem_nhds h).mono fun _ h => Real.smoothTransition.zero_of_nonpos h.le)
  · exact (AllJetAt.const (c := 1) (.const _)).congr (h.mono fun h =>
      (lt_mem_nhds h).mono fun _ h => Real.smoothTransition.one_of_one_le h.le)
  · exact .of_compact isCompact_Icc
      (fun _ _ => Real.smoothTransition.contDiff.contDiffAt) h

structure Affordable (b : Budget) (a w : Hy ℝ) : Prop where
  lo : ‖a^2‖ ≲[b] 1
  width : ‖(w^2)⁻¹‖ ≲[b] 1

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : Hy (E → ℝ)} {p : Hy E}

lemma all_one : AllJetAt b 1 (fun _ => (1:ℝ)) p := .const (.const _)

lemma all_mul (hf : AllJetAt b 1 f p) (hg : AllJetAt b 1 g p) :
    AllJetAt b 1 (fun y => f y * g y) p := by
  simpa only [mul_one] using hf.mul hg

lemma Affordable.step {a w : Hy ℝ} (h : Affordable b a w) (hf : AllJetAt b 1 f p) :
    AllJetAt b 1 (fun y => ramp a w (f y)) p :=
  (all_mul (hf.sub (.const h.lo)) (.const h.width)).comp_left (all_step _)

end

/-! ## Scheduling over duration T -/

def warp (T t : ℝ) := t * (1 - ramp (0.8*T) (0.1*T) (t^2))

def mask (T : ℝ) (p : V 4) := 1 - ramp (0.6*T) (0.1*T) ((p 0)^2)

def plan (T : ℝ) (m : V 4 → ℝ) : Schedule := ⟨warp T, m⟩

lemma cd_mask (T : ℝ) : ContDiff ℝ ∞ (mask T) :=
  contDiff_const.sub (cd_ramp.comp (Spool.tick.contDiff.pow 2))

section
variable {T t : ℝ} {p : V 4}

lemma mask_one (h : |p 0| ≤ 0.6 * T) : mask T p = 1 := by
  rw [mask, ramp_lo h, sub_zero]

lemma mask_zero (ht : 0 < T) (h : 0.7 * T ≤ |p 0|) : mask T p = 0 := by
  rw [mask, ramp_hi (by linarith) (by linarith) (by linarith), sub_self]

lemma warp_out (ht : 0 < T) (h : T ≤ |t|) : warp T t = 0 := by
  rw [warp, ramp_hi (by linarith) (by linarith) (by linarith), sub_self, mul_zero]

lemma warp_short (ht : 0 < T) : |warp T t| < T := by
  rcases le_or_gt T |t| with h|h
  · rwa [warp_out ht h, abs_zero]
  rw [warp, abs_mul, ramp, abs_of_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _))]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _)
    (sub_le_self _ (Real.smoothTransition.nonneg _))) h

lemma scheduled {m : V 4 → ℝ} (ht : 0 < T) (hm : ContDiff ℝ ∞ m) :
    Scheduled T (plan T m) where
  warp := contDiff_id.mul (contDiff_const.sub (cd_ramp.comp (contDiff_id.pow 2)))
  mix := hm
  short _ := warp_short ht
  same := by
    intro t h
    show warp T t = _
    rw [warp, ramp_lo (by linarith), sub_zero, mul_one]
  zero h := warp_out ht h.le

end

section
variable {b : Budget} {p : Hy (V 4)} {p₀ : V 4} {T : Hy ℝ}

lemma tariff {m : Hy (V 4 → ℝ)}
    (ha : Affordable b (0.8*T) (0.1*T))
    (hn : Near (𝓝 p₀) p) (hm : AllJetAt b 1 m p) : Tariff b (plan T m) p := by
  have h : AllJetAt b 1 (warp T) (p 0) := by
    have ht := hn.map_nhds (continuous_apply 0).continuousAt
    exact all_mul (.of_near contDiffAt_id ht)
      (all_one.sub (ha.step (.of_near (contDiffAt_id.pow 2) ht)))
  have h₀ : AllJetAt b 1 Spool.tick p := .of_near Spool.tick.contDiff.contDiffAt hn
  refine ⟨?_, ?_, hm⟩
  · refine AllJetAt.pi fun i => ?_
    cases i using Fin.cases with
    | zero => exact h₀.comp_left h
    | succ i =>
        have hi : AllJetAt b 1 id p := .of_near contDiffAt_id hn
        exact hi.apply (Fin.succ i)
  · have hd : AllJetAt b 1 (deriv (warp T)) (p 0) :=
      h.fderiv.map (ContinuousLinearMap.apply ℝ ℝ 1)
    exact all_one.sub (h₀.comp_left hd)

lemma all_mask (ha : Affordable b (0.6*T) (0.1*T)) (hn : Near (𝓝 p₀) p) :
    AllJetAt b 1 (mask T) p :=
  all_one.sub (ha.step (.of_near (Spool.tick.contDiff.pow 2).contDiffAt hn))

end

/-! ## Common tools -/

lemma all_shift_pair {b : Budget} {A t : Hy ℝ} {g g' : Hy Tensor} {p : Hy (V 4)}
    (h : AllJetAt b A (g - g') (tick t p)) :
    AllJetAt b A (shift t g - shift t g') p := by
  simpa only [shift_sub] using all_shift h

lemma all_back {b : Budget} {A t : Hy ℝ} {g g' : Hy Tensor} {p : Hy (V 4)}
    (h : AllJetAt b A (g - shift t g') (tick (-t) p)) :
    AllJetAt b A (shift (-t) g - g') p := by
  simpa only [shift_neg] using all_shift_pair h

lemma box_enter {t T : ℝ} {p : V 4} (hp : p ∈ box T) :
    |tick t p 0 - t| ≤ T ∧ χ (tick t p) ≤ π / 2 := by
  rw [tick_time, add_sub_cancel_right, tick_χ]
  exact hp

lemma box_exit {t T : ℝ} {p : V 4} (hp : |p 0 - t| ≤ T ∧ χ p ≤ π / 2) :
    tick (-t) p ∈ box T := by
  show |tick (-t) p 0| ≤ T ∧ χ (tick (-t) p) ≤ π / 2
  rwa [tick_time, tick_χ, ← sub_eq_add_neg]

lemma box_of {T : ℝ} {p : V 4} (hp : InBox T p) : p ∈ box T := ⟨hp.time.le, hp.mem⟩

lemma cχ : Continuous χ := continuous_rad.comp continuous_sp

lemma foot_larger {x : V 3} {r : ℝ} (h : r < χ (tx 0 x)) :
    ∀ᶠ y in 𝓝[drum.base] x, r < χ (tx 0 y) :=
  (cχ.comp (continuous_const.tx continuous_id)).continuousWithinAt.eventually (lt_mem_nhds h)

variable [Request] [Design]

section
variable [Moment]

def spanLong := 6 * r0
def spanShort := 24 * r0
def gap := r0^2 / 2
def coarse := M ^ (0.12 : ℝ)

lemma gap_nn : 0 ≤ gap := div_nonneg (sq_nonneg _) (by norm_num)

lemma beta_pos : 0 < 1 + gap := add_pos_of_pos_of_nonneg one_pos gap_nn

lemma coarse_pos : 0 < coarse := Real.rpow_pos_of_pos M_pos _

end

local macro "width " "[" hs:term,* "]" : tactic =>
  `(tactic| rlinear (expand := [spanLong, spanShort, slab, catchment, rim, Margins]) [$hs,*])

section
variable [Moment]

lemma gap_le (h : Margins) : gap ≤ 1 := by
  have : r0^2 ≤ (1:ℝ)^2 := pow_le_pow_left₀ r0_pos.le (by width [h]) _
  unfold gap
  linarith only [this]

lemma pos_long : 0 < spanLong := by width [r0_pos]
lemma pos_short : 0 < spanShort := by width [r0_pos]

end

section
variable [Scene] [Sparse]

lemma gap_ready : Ev (gap ∈ Icc (0:ℝ) 1) :=
  margins.mono fun h => ⟨gap_nn, gap_le h⟩

lemma gap_beats : coarse ≺[b1] gap := by
  unfold coarse gap
  price []

lemma coarse_small : coarse ≺[b1] 1 := rate_small (by norm_num)

lemma ramp_long80 : Affordable b1 (0.8 * spanLong) (0.1 * spanLong) := by
  unfold spanLong; constructor <;> price []

lemma ramp_long60 : Affordable b1 (0.6 * spanLong) (0.1 * spanLong) := by
  unfold spanLong; constructor <;> price []

lemma ramp_short80 : Affordable b1 (0.8 * spanShort) (0.1 * spanShort) := by
  unfold spanShort; constructor <;> price []

lemma ramp_short60 : Affordable b1 (0.6 * spanShort) (0.1 * spanShort) := by
  unfold spanShort; constructor <;> price []

end

variable [Canvas.API] [EmptyAPI] [CoreAPI] [Sweep.Gauge.SheetAPI] [Sweep.Gauge.LiftAPI]
  [Sweep.Gauge.WallFrameAPI] [CEFE.TransformAPI] [Sweep.StateAPI] [Sweep.Gauge.PlateAPI]
  [Sweep.Gauge.InkAPI] [CEFE.InitialAPI] [Seeley.Theory] [CEFE.BridgeAPI] [Sweep.Propagation]
  [Sweep.WP]

/-! ## Extending exterior solutions

Use the temporal mask as PEC forcing fraction. The PEC solution
agrees with trial through the initial times. For later times, to
have genuine vacuum we need the wedge to lie at radii > r0. This
works because inside those radii's domain (χ > r0), even at times
where the mask is nonzero, trial is vacuum.
-/

namespace Long

section

variable [Moment] {g : Tensor} {p q : V 4}

def preset := plan spanLong (mask spanLong)

def extendMap (g : Tensor) := shift (-epoch) (Spool.target preset (shift epoch g))

def Outside (g : Tensor) : Prop :=
  ∀ p, InBox spanLong p → r0 ≤ χ p → Valid 1 ∞ g p

lemma outside_shift
    (h : ∀ p ∈ era spanLong, r0 ≤ χ p → Valid 1 ∞ g p) :
    Outside (shift epoch g) :=
  fun p hp hx => API.valid_shift (h (tick epoch p)
    (box_enter (box_of hp)) (by rwa [tick_χ]))

lemma around (hg : Outside g) (hp : InBox spanLong p) (hr : r0 < χ p) :
    ∀ᶠ q in 𝓝 p, χ q ≤ π / 2 → Valid 1 ∞ g q := by
  filter_upwards [hood_time hp.time, cχ.continuousAt.eventually (lt_mem_nhds hr)] with q hq hr hm
    using hg q ⟨hq, hm⟩ hr.le

lemma compat (hg : Outside g) (hm : Margins) (hp : InBox spanLong p) :
    Compatible g p :=
  fun hw => Compatible.of_valid (around hg hp (by rw [hw]; width [hm])) hw

lemma clean (hg : Outside g) (hp : InBox spanLong p) (hr : r0 < χ p) : Q g p = 0 :=
  valid_zero hp.mem (around hg hp hr)

lemma no_force (hg : Outside g) (hp : p ∈ Spool.tube) (hr : r0 < χ p) :
    preset.mix =ᶠ[𝓝[Spool.tube] p] 0 ∨
      (|p 0| < 0.78 * spanLong ∧ Q g =ᶠ[𝓝[Spool.tube] p] 0) := by
  rcases lt_or_ge (0.7 * spanLong) |p 0| with h|h
  · left
    filter_upwards [(continuous_apply _).abs.continuousWithinAt.eventually (lt_mem_nhds h)]
      with q hq using mask_zero pos_long hq.le
  · right
    refine ⟨by width [h, pos_long], ?_⟩
    have hi : InBox spanLong p := ⟨by width [h, pos_long], hp⟩
    filter_upwards [hi.hood, cχ.continuousWithinAt.eventually (lt_mem_nhds hr)] with q hq hr
      using clean hg hq hr

lemma foot (hg : Outside g) {x : V 3} (hr : r0 < χ (tx 0 x)) :
    ∀ᶠ y in 𝓝[drum.base] x, OnShell g (tx 0 y) :=
  ((foot_larger hr).and eventually_mem_nhdsWithin).mono fun _ h =>
    OnShell.of_zero (clean hg (in_bottom h.2 pos_long) h.1)

lemma inner (p) (hp : InBox (0.6 * spanLong) p) : preset.mix p = 1 :=
  mask_one hp.time.le

lemma valid (hm : Margins) (hg : Outside g)
    (hr : Delivered spanLong preset g gap)
    (hp : InBox 3 p) (hx : r0 + (1 + r0^2) * |p 0| ≤ χ p) :
    Valid 1 ∞ (Spool.target preset g) p := by
  rcases (abs_nonneg (p 0)).eq_or_lt with h|h
  · -- At t = 0 we can rely on agreement even at the threshold.
    rw [← h, mul_zero, add_zero] at hx
    exact hr.valid_short (by width [hm]) (by width [hm]) inner
      ⟨by width [h, hm], hp.mem⟩ (hg p ⟨by width [h, hm], hp.mem⟩ hx)
  have hs : 1 + gap < 1 + r0^2 := by
    unfold gap; width [pow_pos r0_pos 2]
  have hy : r0 < χ p - (1 + gap) * |p 0| := by
    width [hx, mul_lt_mul_of_pos_right hs h]
  exact hr.valid hp (r0_pos.trans hy)
    (fun _ h => no_force hg h.1 (hy.trans_le (wedge_lower h beta_pos)))
    (fun _ h => foot hg (hy.trans_le (wedge_lower h beta_pos)))

lemma valid_out (hm : Margins) (hg : Outside (shift epoch g))
    (hr : Delivered spanLong preset (shift epoch g) gap)
    (hp : p ∈ era 2) (hx : r0 + (1 + r0^2) * |p 0 - epoch| ≤ χ p) :
    Valid 1 ∞ (extendMap g) p :=
  API.valid_shift (valid (p := tick (-epoch) p) hm hg hr (box_sub (box_exit hp) (by norm_num))
    (by rwa [tick_time, tick_χ, ← sub_eq_add_neg]))

lemma agree_out (hm : Margins) (hr : Delivered spanLong preset (shift epoch g) gap)
    (hp : p ∈ era (3 * r0)) : extendMap g p = g p := by
  rw [extendMap, shift_apply, hr.agree_short (by width [hm]) (by width [hm]) inner
    (box_sub (box_exit hp) (by width [hm])), shift_apply, tick_neg']

end

variable [Scene] [Sparse] {g g' : Hy Tensor} {p : Hy (V 4)}

lemma basis (h : LongTrial g) : Spool.Basis b1 coarse spanLong preset (shift epoch g) where
  sched := .of_forall (scheduled pos_long (cd_mask _))
  short := margins.mono fun hm => by width [hm]
  tariff _ hn := tariff ramp_long80 hn.of_within (all_mask ramp_long60 hn.of_within)
  reg := by
    filter_upwards [h.regular, h.valid, margins] with i hr hv hm q hq
    have he := hr (tick epoch q) (box_enter (box_of hq))
    exact ⟨basic_shift he.1, normalized_shift he.2, compat (outside_shift hv) hm hq⟩
  pos := .of_forall coarse_pos
  small := coarse_small
  close hp :=
    all_shift_sub_empty ((h.close (hp.mono fun h => box_enter (box_of h))).mono_budget
      (Budget.base_le _))

lemma answer (h : LongTrial g) : LongAnswer g (extendMap g) := by
  have b := basis h
  have d := b.delivered gap_ready gap_beats
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [d] with i d p hp
    have hx := box_sub (box_exit hp) (show (2:ℝ) < 3 by norm_num)
    exact ⟨basic_shift (d.basic hx), normalized_shift (d.normal hx)⟩
  · filter_upwards [d, margins, h.valid] with i d hm hv p hp
      using valid_out hm (outside_shift hv) d hp
  · filter_upwards [d, margins] with i d hm p hp using agree_out hm d hp
  · intro p hp
    have hx : Ev (tick (-epoch) p ∈ box 3) := hp.mono fun h =>
      box_of (box_sub (box_exit h) (by norm_num))
    exact all_shift_sub_empty (absorb (b.cost_empty hx) (rate_step (by norm_num)))

lemma twin (h : LongTrial g) (h' : LongTrial g')
    (he : ∀ p : Hy (V 4), Ev (p ∈ era spanLong) → AllJetAt bM m (g - g') p)
    (hp : Ev (p ∈ era 2)) :
    AllJetAt bM m (extendMap g - extendMap g') p :=
  all_shift_pair ((basis h).twin (basis h') b1_le_bM (.of_forall m_pos) (by price [])
    (fun _ hx => all_shift_pair (he _ (hx.mono fun h => box_enter (box_of h))))
    (hp.mono fun h => box_exit h))

end Long

/-! ## Short launches

Always force, except where the temporal mask cuts away forcing.
Restrict that cut to the region outside a slightly smaller
radius than required. We keep the trial only where a radial box
is already vacuum; for this we also use the wedge uniqueness.
-/

namespace Short

section
variable [Moment]

def low := rim - 0.004 * r1
def gate (p : V 4) := ramp low (0.001 * r1) ((χ p)^2)
def mix := 1 - gate * mask spanShort
def preset := plan spanShort mix

omit [Moment] in
lemma cd_sq : ContDiff ℝ ∞ (fun p => (χ p)^2) := by
  simp only [χ, rad_sq]
  exact contDiff_sp.dotProduct contDiff_sp

lemma sched : Scheduled spanShort preset :=
  scheduled pos_short
    (contDiff_const.sub ((cd_ramp.comp cd_sq).mul (cd_mask spanShort)))

variable {p q : V 4} {g : Tensor}

lemma gate_lo (hx : χ p ≤ rim - 0.004 * r1) : gate p = 0 :=
  ramp_lo ((abs_of_nonneg (rad_nonneg _)).trans_le hx)

lemma gate_hi (hm : Margins) (hx : rim - 0.003 * r1 ≤ χ p) : gate p = 1 := by
  unfold gate low
  exact ramp_hi (by width [hm]) (by width [hm]) ((by width [hx] : _ ≤ χ p).trans (le_abs_self _))

lemma cut (hm : Margins) (hx : rim - 0.003 * r1 < χ p) (ht : |p 0| < 0.6 * spanShort) :
    preset.mix =ᶠ[𝓝 p] 0 := by
  filter_upwards [hood_time ht, cχ.continuousAt.eventually (lt_mem_nhds hx)] with q ht hx
  show 1 - gate q * mask spanShort q = 0
  rw [mask_one ht.le, gate_hi hm hx.le, mul_one, sub_self]

lemma cut_or (hm : Margins) (p : V 4) :
    preset.mix =ᶠ[𝓝 p] 1 ∨ (|p 0| < 0.78 * spanShort ∧ rim - 0.005 * r1 ≤ χ p) := by
  rcases lt_or_ge (0.7 * spanShort) |p 0| with h|h
  · left
    filter_upwards [(continuous_apply _).abs.continuousAt.eventually (lt_mem_nhds h)] with q ht
    show 1 - gate q * mask spanShort q = 1
    rw [mask_zero pos_short ht.le, mul_zero, sub_zero]
  rcases lt_or_ge (χ p) (rim - 0.004 * r1) with hx|hx
  · left
    filter_upwards [cχ.continuousAt.eventually (gt_mem_nhds hx)] with q hx
    show 1 - gate q * mask spanShort q = 1
    rw [gate_lo hx.le, zero_mul, sub_zero]
  · right
    width [hm, h, hx]

def out (g : Tensor) := shift (-r0) (Spool.target preset (shift r0 g))

def constraints (g : Tensor) : Prop :=
  ∀ p ∈ slab 0, rim - 0.004 * r1 ≤ χ p → OnShell g p

lemma foot (hg : constraints g) {x : V 3} (hr : rim - 0.004 * r1 < χ (tx 0 x)) :
    ∀ᶠ y in 𝓝[drum.base] x, OnShell (shift r0 g) (tx 0 y) := by
  filter_upwards [foot_larger hr, eventually_mem_nhdsWithin] with y hr hy
  refine onShell_shift (hg _ (box_enter ?_) (by rw [tick_χ]; exact hr.le))
  exact ⟨by rw [tx_zero, abs_zero], Sweep.Drum.tx_mem_tube.mpr hy⟩

section
variable (hm : Margins) (hp : p ∈ catchment)
include hm hp

lemma base : InBox (0.6 * spanShort) (tick (-r0) p) :=
  box_sub (box_exit hp.1) (by width [hm])

lemma slab3 : InBox 3 (tick (-r0) p) :=
  (base hm hp).mono (by width [hm])

lemma inner : InBox (0.78 * spanShort) (tick (-r0) p) :=
  (base hm hp).mono (by width [hm])

lemma back :
    rim - 0.003 * r1 < χ (tick (-r0) p) - (1 + gap) * |tick (-r0) p 0| := by
  rw [tick_χ, tick_time, ← sub_eq_add_neg]
  width [hm, hp, mul_le_mul_of_nonneg_right
    (show 1 + gap ≤ 2 by width [gap_le hm]) (abs_nonneg (p 0 - r0))]

lemma stand : 0 < χ (tick (-r0) p) - (1 + gap) * |tick (-r0) p 0| :=
  lt_trans (by width [hm]) (back hm hp)

lemma valid (hg : constraints g) (hd : Delivered spanShort preset (shift r0 g) gap) :
    Valid 1 ∞ (out g) p ∧ Normalized (out g) p := by
  have hi := slab3 hm hp
  refine ⟨API.valid_shift (hd.valid hi (stand hm hp) ?_ ?_), normalized_shift (hd.normal hi)⟩
  · exact fun q hq => Or.inl
      ((cut hm ((back hm hp).trans_le (wedge_lower hq beta_pos))
        (wedge_in hq (base hm hp) beta_pos).time).filter_mono nhdsWithin_le_nhds)
  · exact fun x hx => foot hg (lt_trans (by width [hm])
      ((back hm hp).trans_le (wedge_lower hx beta_pos)))

lemma quiet (he : Aired g p) (hq : q ∈ wedge (1 + gap) (tick (-r0) p)) :
    Q (shift r0 g) =ᶠ[𝓝[Spool.tube] q] 0 := by
  obtain ⟨t, ht, he⟩ := he
  have hi : InBox t (tick (-r0) p) :=
    ⟨by rwa [tick_time, ← sub_eq_add_neg], (base hm hp).mem⟩
  have hx : |χ q - χ p| < 2 * t := by
    have hr := wedge_radius hq beta_pos
    rw [tick_χ, tick_time, ← sub_eq_add_neg] at hr
    exact hr.trans_lt ((mul_le_mul_of_nonneg_right
      (show 1 + gap ≤ 2 by width [gap_le hm]) (abs_nonneg _)).trans_lt (by width [ht]))
  rw [Q_shift]
  filter_upwards [(wedge_in hq hi beta_pos).hood,
    (cχ.sub continuous_const).abs.continuousWithinAt.eventually (gt_mem_nhds hx)] with r hr hx
  rw [shift_apply, Pi.zero_apply]
  exact he _ (box_enter (box_of hr)) (by rw [tick_χ]; exact hx.le)

lemma agree (he : Aired g p) (hd : Delivered spanShort preset (shift r0 g) gap) :
    out g p = g p := by
  rw [out, shift_apply, hd.agree_vac (slab3 hm hp) (inner hm hp).time (stand hm hp)
    (fun _ => quiet hm hp he), shift_apply, tick_neg']

end

variable [Dial]

def answerMap (f : Batch) : Batch := fun a => out (f a)

lemma varies (hm : Margins) {f : Batch}
    (hd : ∀ a ∈ controlSet, Delivered spanShort preset (shift r0 (f a)) gap)
    (hf : Varies (slab spanShort) f) :
    Varies catchment (answerMap f) :=
  fun a ha _ hp => tends_shift ((hd a ha).tends (eventually_mem_nhdsWithin.mono hd)
    (fun _ hq => tends_shift (hf a ha _ (box_enter hq))) (slab3 hm hp))

end

variable [Scene] [Sparse]

lemma affordable : Affordable b1 low (0.001 * r1) := by
  unfold low rim
  constructor <;> price []

lemma all_mix {p : Hy (V 4)} {p₀} (hn : Near (𝓝 p₀) p) :
    AllJetAt b1 1 mix p :=
  all_one.sub (all_mul (affordable.step (.of_near cd_sq.contDiffAt hn))
    (all_mask ramp_short60 hn))

variable [Dial] {f : Hy Batch} {a : Hy Control}

lemma basis (h : ShortTrial f) (ha : Ev (a ∈ controlSet)) :
    Spool.Basis b1 coarse spanShort preset (shift r0 (f a)) where
  sched := .of_forall sched
  short := margins.mono fun hm => by width [hm]
  tariff _ hn := tariff ramp_short80 hn.of_within (all_mix hn.of_within)
  reg := by
    filter_upwards [h.regular, ha] with i hr ha p hp
    have ht := hr a ha _ (box_enter (box_of hp))
    exact ⟨basic_shift ht.1, normalized_shift ht.2.1, compatible_shift ht.2.2⟩
  pos := .of_forall coarse_pos
  small := coarse_small
  close hp := all_shift_sub_empty ((h.close (ha.and
    (hp.mono fun h => box_enter (box_of h)))).mono_budget (Budget.base_le _))

lemma error (h : ShortTrial f) (ha : Ev (a ∈ controlSet)) {p : Hy (V 4)}
    (hp : Ev (InBox spanShort p)) (hx : Ev (rim - 0.005 * r1 ≤ χ p)) :
    AllJetAt b1 (slack a) (Q (shift r0 (f a))) p := by
  simp only [Q_shift]
  exact all_shift (h.error (ha.and
    ((hp.mono fun h => box_enter (box_of h)).and (by simp only [tick_χ]; exact hx))))

lemma saving (h : ShortTrial f) (ha : Ev (a ∈ controlSet)) :
    Spool.Basis.Saving b1 (slack a) spanShort preset (shift r0 (f a)) where
  pos := .of_forall (slack_pos _)
  small := by price [slack_small ha]
  cut p hp := by
    rcases ev_or.mp (margins.mono fun hm => cut_or hm p) with e|e
    · exact .inl e
    · refine .inr ⟨e.left, error h ha ?_ e.right⟩
      filter_upwards [hp, e.left] with i hp ht using ⟨by width [ht, pos_short], hp⟩
  large p hp hx := by
    refine error h ha hp ?_
    filter_upwards [margins, hx] with i hm hx
    width [hm, hx]

lemma answer (h : ShortTrial f) : ShortAnswer f (answerMap f) := by
  have hd : Ev (∀ a ∈ controlSet, Delivered spanShort preset (shift r0 (f a)) gap) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun ha =>
      (basis h ha).delivered gap_ready gap_beats
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [margins, hd, h.constraint] with i hm hd hc a ha p hp
      using valid hm hp (hc a ha) (hd a ha)
  · filter_upwards [margins, hd] with i hm hd a ha p hp he
      using agree hm hp he (hd a ha)
  · filter_upwards [margins, hd, h.varies] with i hm hd hv using varies hm hd hv
  · intro a p hp
    exact all_back ((basis h hp.left).save_metric (saving h hp.left)
      ((margins.and hp.right).mono fun t => inner t.1 t.2))

end Short

variable [Scene] [Sparse]

@[instance_reducible] def makeExtend : MatterExtend where
  extend := Long.extendMap
  answer := Long.answer
  twin hg hg' he _ hp := Long.twin hg hg' he hp

theorem makeShort [Dial] : MatterShort :=
  ⟨fun h => ⟨_, Short.answer h⟩⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Launch.WC.Cutwork.makeExtend
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Launch.WC.Cutwork.makeShort

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.Cutwork
