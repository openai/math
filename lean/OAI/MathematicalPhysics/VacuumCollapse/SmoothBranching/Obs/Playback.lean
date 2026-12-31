module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.CalendarScales
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.AngularDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Calendar playback

The year-rule, checkpoint and cluster prescriptions. Both the Jacobi
exponent and the ordinary arrival exponent are governed by a running
integral. When in year `y`, we average after previous year's send.
Until the start of this year the integrand is already exactly the mark
for year `y`. Prior history comes with a fraction at most `1/y` by
`Years.send_gap`.

Two uses of the running integral:
* Jacobi index: mark is a fixed affine function of the tangential
  parameter. `makeJacClockAPI`.
* Ordinary arrival: mark is proportional to b divided by square root
  of year. `typicalLaw` for anything within coarse error of our continuous
  proxy `Z ∘ A`. Also `baselineLaw`. Seam comparison: `gain_proxy`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.Playback

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped RealArith

open Set Filter Real MeasureTheory Asymptotics
open Readings Years
open scoped Topology

local notation "soon" => 𝓝[>] (0 : ℝ)

variable {f : Firmware} {c : Calendar} {scr : Script}

/-! ## Running integrals -/

def run (c : Calendar) (r : ℤ → ℝ) (b : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..b, r (c.cycle t)

/-- A bound for both years relevant at this depth (at a checkpoint,
only a single year). -/
def Covers (c : Calendar) (p : ℕ → ℝ) (b lo hi : ℝ) : Prop :=
  ∀ n, (n = c.year b ∨ (n = c.year b + 1 ∧ b ≠ c.startTime (c.year b))) →
    p n ∈ Icc lo hi

def cut (c : Calendar) (y : ℕ) := c.time (c.send (y-1))

lemma cut_nonneg (c : Calendar) (y : ℕ) : 0 ≤ cut c y :=
  c.time_zero ▸ c.time_strictMono.monotone
    ((c.start_nonneg _).trans (c.start_lt_send _).le)

lemma cut_lt [c.Runs] {b : ℝ} (hy : 0 < c.year b) : cut c (c.year b) < b := by
  have h := (c.send_lt_land (c.year b-1)).trans (c.land_lt_start _)
  rw [Nat.sub_add_cancel hy] at h
  exact (c.time_strictMono h).trans_le (c.startTime_le hy)

lemma track_cover [c.Runs] {p : ℕ → ℝ} {g : ℝ → ℝ} (hg : Monotone g)
    {b lo hi t : ℝ} (hy : 0 < c.year b) (h : Covers c (g ∘ p) b lo hi)
    (ht : t ∈ Ioo (cut c (c.year b)) b) :
    g (c.track p (c.cycle t)) ∈ Icc lo hi := by
  by_cases hlt : t < c.startTime (c.year b)
  · have low := c.label_monotone (c.le_cycle_iff.mpr ht.1.le)
    rw [c.label_send] at low
    have high : c.yearOfCycle (c.cycle t) < c.year b := (c.year_lt_iff hy).mpr hlt
    have eq := le_antisymm ((c.valid_label _).le_last_iff.mpr (Nat.le_sub_one_of_lt high)) low
    rw [Calendar.track, eq, c.interp_last, Nat.sub_add_cancel hy]
    exact h _ (.inl rfl)
  · have hs := le_of_not_gt hlt
    have yr : c.yearOfCycle (c.cycle t) = c.year b :=
      le_antisymm (c.year_monotone ht.2.le) ((c.le_year_iff hy).mpr hs)
    have ne := (hs.trans_lt ht.2).ne'
    apply uIcc_subset_Icc (h _ (.inl yr)) (h _ (.inr ⟨congrArg (· + 1) yr, ne⟩))
    have u : c.track p (c.cycle t) ∈ uIcc _ _ :=
      track_between left_mem_uIcc right_mem_uIcc
    rcases mem_uIcc.mp u with a | a
    · exact mem_uIcc_of_le (hg a.1) (hg a.2)
    · exact mem_uIcc_of_ge (hg a.1) (hg a.2)

/-- The late average at b. -/
def late (c : Calendar) (r : ℤ → ℝ) (b : ℝ) : ℝ :=
  (run c r b - run c r (cut c (c.year b))) / (b - cut c (c.year b))

/-- Properties of an integrand and its year marks. -/
structure Running (c : Calendar) (p : ℕ → ℝ) (r : ℤ → ℝ) : Prop where
  bound : ∃ C > 0, ∀ i, |r i| ≤ C
  step (k : ℕ) : (fun n => r (n + k : ℕ) - r n) =O[atTop] rr
  marks {b lo hi t} : 0 < c.year b → Covers c p b lo hi →
    t ∈ Ioo (cut c (c.year b)) b → r (c.cycle t) ∈ Icc lo hi

namespace Running

variable {p : ℕ → ℝ} {r : ℤ → ℝ} (h : Running c p r)
include h

lemma integ (a b : ℝ) : IntervalIntegrable (fun t => r (c.cycle t)) volume a b := by
  obtain ⟨C, hC, hb⟩ := h.bound
  exact (intervalIntegrable_const (c := C)).mono_fun
    ((measurable_of_countable r).comp c.cycle_monotone.measurable).aestronglyMeasurable
    (.of_forall fun t => (hb _).trans (le_abs_self _))

lemma change (a b) : run c r b - run c r a = ∫ t in a..b, r (c.cycle t) :=
  intervalIntegral.integral_interval_sub_left (h.integ ..) (h.integ ..)

lemma lip : ∃ C > 0, ∀ x y, |run c r x - run c r y| ≤ C * |x - y| := by
  obtain ⟨C, hC, hb⟩ := h.bound
  refine ⟨C, hC, fun x y => ?_⟩
  rw [h.change, ← Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun _ _ => hb _

lemma continuous : Continuous (run c r) := by
  obtain ⟨C, hC, hb⟩ := h.lip
  exact (LipschitzWith.of_dist_le_mul (K := ⟨C, hC.le⟩) hb).continuous

lemma lip_O (a b : ℝ → ℝ) :
    (fun s => run c r (a s) - run c r (b s)) =O[soon] (a - b) := by
  obtain ⟨C, _, hb⟩ := h.lip
  exact .of_bound C (.of_forall fun s => hb _ _)

lemma sandwich {a b lo hi : ℝ} (hab : a ≤ b)
    (bounds : ∀ t ∈ Ioo a b, r (c.cycle t) ∈ Icc lo hi) :
    run c r b - run c r a ∈ Icc ((b-a) * lo) ((b-a) * hi) := by
  rw [h.change, ← smul_eq_mul, ← smul_eq_mul (b-a) hi, ← intervalIntegral.integral_const,
    ← intervalIntegral.integral_const]
  exact ⟨intervalIntegral.integral_mono_on_of_le_Ioo hab intervalIntegrable_const (h.integ ..)
      (fun t ht => (bounds t ht).1),
    intervalIntegral.integral_mono_on_of_le_Ioo hab (h.integ ..) intervalIntegrable_const
      (fun t ht => (bounds t ht).2)⟩

lemma late_mem [c.Runs] {b lo hi} (hy : 0 < c.year b) (hc : Covers c p b lo hi) :
    late c r b ∈ Icc lo hi := by
  have hab := sub_pos.mpr (cut_lt hy)
  rw [late, mem_Icc, le_div_iff₀' hab, div_le_iff₀' hab]
  exact h.sandwich (cut_lt hy).le fun _ ht => h.marks hy hc ht

lemma late_scaled [c.Runs] {b lo hi K} (hy : 0 < c.year b) (hk : 0 < K)
    (hc : Covers c (fun n => p n * K) b lo hi) :
    late c r b * K ∈ Icc lo hi := by
  rw [mem_Icc, ← div_le_iff₀ hk, ← le_div_iff₀ hk]
  exact h.late_mem hy fun n hn =>
    ⟨(div_le_iff₀ hk).mpr (hc n hn).1, (le_div_iff₀ hk).mpr (hc n hn).2⟩

omit h in
lemma cut_error (hf : f.Valid) (hc : f.Timed c) {b} (hb : Tracks soon b speed) :
    (fun s => cut c (c.year (b s))) =O[soon] coarse := by
  have := hc.runs
  have hy := years hc hf hb
  change _ =O[soon] (fun s => speed s / ell s)
  refine IsBigO.trans ?_ (hb.theta.div hy.theta).1
  apply O_of_le
  filter_upwards [hy.nat.eventually (send_gap hc), hy.pos] with s hg hp
  rw [abs_of_nonneg (cut_nonneg ..), le_div_iff₀' hp]
  exact hg.trans (c.startTime_le (Nat.cast_pos.mp hp))

/-- Average in just the late interval suffices. -/
lemma use_late (hf : f.Valid) (hc : f.Timed c) {b}
    (hb : (b - A f.d) =O[soon] coarse) :
    (fun s => run c r (A f.d s) - late c r (b s) * A f.d s) =O[soon] coarse := by
  have := hc.runs
  let a s := cut c (c.year (b s))
  have ht := tracks_of_sharp hf.d_pos hb
  have ha := cut_error hf hc ht
  have hlt : ∀ᶠ s in soon, 0 < b s - a s :=
    ((c.tendsto_year.comp ht.left).eventually (eventually_gt_atTop 0)).mono
      fun _ hp => sub_pos.mpr (cut_lt hp)
  have start : (fun s => run c r (a s)) =O[soon] coarse := by
    have k := h.lip_O a 0
    simp only [Pi.zero_apply, show run c r 0 = 0 from intervalIntegral.integral_same,
      sub_zero] at k
    exact k.trans ha
  have shift := (h.lip_O _ _).trans hb
  have bound : (fun s => late c r (b s)) =O[soon] (fun _ => (1 : ℝ)) := by
    obtain ⟨C, _, hC⟩ := h.lip
    apply O_one C
    filter_upwards [hlt] with s hs
    rw [late, abs_div, div_le_iff₀ (abs_pos.mpr hs.ne')]
    exact hC _ _
  have err : (fun s => late c r (b s) * (b s - A f.d s - a s)) =O[soon] coarse :=
    (bound.mul (hb.sub ha)).congr_right fun _ => one_mul _
  refine (((start.sub shift).add err).congr' ?_ .rfl)
  filter_upwards [hlt] with s hs
  have eq : late c r (b s) * (b s - a s) = run c r (b s) - run c r (a s) :=
    div_mul_cancel₀ _ hs.ne'
  rarith [eq]

/-! ## Seam error -/

lemma one (i) : run c r (c.time (i + 1)) - run c r (c.time i) = c.P * r i := by
  have a : c.time i ≤ c.time (i+1) := c.time_strictMono.monotone (Int.le_add_one le_rfl)
  have w := h.sandwich (lo := r i) (hi := r i) a fun t ht => by
    rw [c.cycle_eq_iff.mpr ⟨ht.1.le, ht.2⟩]
    exact ⟨le_rfl, le_rfl⟩
  rw [show c.time (i+1) - c.time i = c.P from by rw [c.time_add_one, add_sub_cancel_left]] at w
  exact le_antisymm w.2 w.1

lemma block (k : ℕ) :
    (fun n : ℕ => run c r (c.time (n + k : ℕ)) - run c r (c.time n) - k * c.P * r n)
    =O[atTop] rr := by
  induction k with
  | zero =>
    simp only [add_zero, sub_self, Nat.cast_zero, zero_mul]
    exact isBigO_zero _ _
  | succ k ih =>
    refine (ih.add ((h.step k).const_mul_left c.P)).congr_left fun n => ?_
    rw [← Nat.add_assoc, Int.natCast_add (n+k), Int.natCast_one,
      Nat.cast_add k, Nat.cast_one]
    rarith [h.one (n+k : ℕ)]

lemma seams {u : ℕ → ℝ} {T : ℝ} {k : ℕ} (ht : 0 < T) (he : T = k * c.P)
    (step : (fun n : ℕ => u (n+1) - u n - T * r ((n : ℤ) * k)) =O[atTop] rr) :
    (fun n : ℕ => u n - run c r (n * T)) =O[atTop] totErr := by
  subst T
  have hk : 0 < k := Nat.cast_pos.mp ((mul_pos_iff_of_pos_right c.P_pos).mp ht)
  have hn : Tendsto (· * k) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_right _ hk) tendsto_id
  have b := ((h.block k).comp_tendsto hn).trans (rr_block k hk).isBigO
  refine accumulate ((step.sub b).congr_left fun n => ?_)
  have eq (i : ℕ) : c.time (i * k : ℕ) = i * ((k : ℝ) * c.P) := by
    rw [Calendar.time, Int.cast_natCast, Nat.cast_mul, mul_assoc]
  rw [Function.comp_apply, ← Nat.succ_mul, eq, eq, Int.natCast_mul]
  rarith

end Running

/-! ## Normalization -/

lemma root_error {y : ℝ → ℕ} (hy : Tracks soon (fun s => (y s : ℝ)) ell) :
    coarse =O[soon] (fun s => typical s / √(y s)) := by
  have h := hy.theta
  have hs := h.sqrt (.of_forall fun _ => Nat.cast_nonneg _) (ell_pos.mono fun _ h => h.le)
  have he : coarse =ᶠ[soon] (fun s => typical s / √(ell s)) := by
    filter_upwards [ell_pos] with s hp
    rw [typical, div_div, mul_self_sqrt hp.le, coarse]
  exact he.isBigO.trans (((isTheta_refl typical soon).div hs.symm).1)

lemma divide_error {y : ℝ → ℕ} (hy : Tracks soon (fun s => (y s : ℝ)) ell)
    {x z d : ℝ → ℝ} (hd : ∀ᶠ s in soon, typical s ≤ d s)
    (h : (fun s => x s * d s - z s) =O[soon] coarse) :
    ∃ C > 0, ∀ᶠ s in soon, |x s - z s / d s| ≤ C / √(y s) := by
  obtain ⟨C, hc, hb⟩ := unO (h.trans (root_error hy)) (by
    filter_upwards [typical_pos, hy.pos] with s hs hp
    exact div_pos hs (sqrt_pos.mpr hp))
  refine ⟨C, hc, ?_⟩
  filter_upwards [hb, hd, typical_pos] with s hs hh hp
  have hw := hp.trans_le hh
  rw [← mul_le_mul_iff_left₀ hw]
  nth_rw 2 [← abs_of_pos hw]
  rw [← abs_mul, sub_mul, div_mul_cancel₀ _ hw.ne']
  refine hs.trans ?_
  rw [← mul_div_assoc, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh hc.le) (sqrt_nonneg _)

lemma perturb {x y a b e : ℝ} (h : y ∈ Icc a b) (he : |x - y| ≤ e) :
    x ∈ Icc (a-e) (b+e) := by
  rw [abs_le] at he
  exact ⟨by rarith [he.1, h.1], by rarith [he.2, h.2]⟩

lemma cover_pair (c : Calendar) (p : ℕ → ℝ) (b : ℝ) :
    Covers c p b (min (p (c.year b)) (p (c.year b+1))) (max (p (c.year b)) (p (c.year b+1))) := by
  intro n h
  rcases h with rfl | ⟨rfl, _⟩
  · exact ⟨min_le_left .., le_max_left ..⟩
  · exact ⟨min_le_right .., le_max_right ..⟩

lemma cover_checkpoint (p : ℕ → ℝ) {b : ℝ} (hb : b = c.startTime (c.year b)) :
    Covers c p b (p (c.year b)) (p (c.year b)) := by
  intro n h
  rcases h with rfl | ⟨_, h⟩
  · exact ⟨le_rfl, le_rfl⟩
  · exact False.elim (h hb)

/-! ## Jacobi index -/

def tang (f : Firmware) (x : ℝ) : ℝ := 1 - (1 - x) * f.κ

def jSlope (f : Firmware) (scr : Script) (c : Calendar) : ℤ → ℝ :=
  tang f ∘ c.alpha scr

def jMark (f : Firmware) (scr : Script) (y : ℕ) := f.j (scr.a y)

section

variable (hf : f.Valid) (ha : f.Allows scr) (hc : f.Timed c)

include ha in
lemma jMark_lim : Tendsto (jMark f scr) atTop (𝓝 (f.J scr)) :=
  (tendsto_const_nhds.sub ((tendsto_const_nhds.sub ha.lim_a).mul_const _)).div_const _

include hf ha hc

lemma jRunning : Running c (fun y => tang f (scr.a y)) (jSlope f scr c) := by
  have := hc.runs
  have mono : Monotone (tang f) := fun x y h =>
    sub_le_sub_left (mul_le_mul_of_nonneg_right (sub_le_sub_left h _)
      (Rat.cast_nonneg.mpr hf.κ_pos.le)) _
  constructor
  · let C := max (-(tang f f.lo)) (tang f f.hi)
    refine ⟨max C 1, one_pos.trans_le (le_max_right ..), fun i => le_max_of_le_left ?_⟩
    have w := alpha_range ha c i
    exact abs_le.mpr ⟨(neg_le.mp (le_max_left ..)).trans (mono w.1),
      (mono w.2).trans (le_max_right ..)⟩
  · intro k
    have w := (bounds hc ha hf).alpha_step k 1
    simp_rw [pow_one] at w
    refine (w.isBigO.const_mul_left (f.κ : ℝ)).congr_left fun n => ?_
    simp only [jSlope, Function.comp_apply, tang]
    rarith
  · exact fun hy h ht => track_cover (p := fun y => scr.a y) mono hy h ht

lemma jacRead {x : ℝ → ℝ}
    (hx : (fun s => x s * speed s - run c (jSlope f scr c) (A f.d s)) =O[soon] coarse) :
    JReading f scr x := by
  have := hc.runs
  have h := jRunning hf ha hc
  have late₀ := h.use_late hf hc (self_sharp _)
  have e : (fun s => x s * speed s - late c (jSlope f scr c) (A f.d s) * A f.d s) =O[soon] coarse :=
    (hx.add late₀).congr_left fun _ => sub_add_sub_cancel ..
  let y s := c.year (A f.d s)
  have hy : Tracks soon (fun s => (y s : ℝ)) ell := years hc hf (tracks_A hf.d_pos)
  obtain ⟨C, _, hC⟩ := divide_error (x := x) hy (o_le typical_speed speed_pos) e
  let p := jMark f scr
  have strip : ∀ᶠ s in soon, x s ∈
      Icc (min (p (y s)) (p (y s+1)) - C / √(y s))
          (max (p (y s)) (p (y s+1)) + C / √(y s)) := by
    filter_upwards [hC, hy.pos, speed_pos] with s hs hp hv
    rw [mul_div_assoc, A, div_right_comm, div_self hv.ne', one_div] at hs
    apply perturb _ hs
    apply h.late_scaled (Nat.cast_pos.mp hp) (inv_pos.mpr hf.d_pos)
    intro n hn
    beta_reduce
    rw [← div_eq_mul_inv]
    exact cover_pair c p _ n hn
  refine ⟨?_, fun D hD => hD.slow.transfer hy hD.equiv strip⟩
  have here := (jMark_lim ha).comp hy.nat
  have there := (jMark_lim ha).comp ((tendsto_add_atTop_nat 1).comp hy.nat)
  have err : Tendsto (fun s => C / √(y s)) soon (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp hy.left)
  have lo := (here.min there).sub err
  have hi := (here.max there).add err
  rw [min_self, sub_zero] at lo
  rw [max_self, add_zero] at hi
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
    (strip.mono fun _ h => h.1) (strip.mono fun _ h => h.2)

end

theorem makeJacClockAPI : JacClockAPI where
  reading {f c scr T k τ x} hf hc ha ht he clock hx := by
    let n s := ⌊τ s / T⌋₊
    let u (m : ℕ) := -∑ i ∈ Finset.range m,
      (-1 + (1 - c.alpha scr ((i : ℤ) * k)) * f.κ) * T
    have h := jRunning hf ha hc
    have seams := h.seams (u := u) ht he (by
      refine (isBigO_zero rr atTop).congr_left fun i => ?_
      simp only [u, Finset.sum_range_succ, jSlope, Function.comp_apply, tang]
      rarith)
    have hn : Tracks soon (fun s => (n s : ℝ)) speed :=
      ((tracks_of_sharp hf.d_pos clock.sharp).div ht).floor
    have start : (fun s => x s * speed s - u (n s)) =O[soon] coarse := by
      refine (hx.neg_left.trans (totErr_coarse hn)).congr_left fun s => ?_
      rw [speed, mul_neg]
      rw [neg_sub]
      exact (neg_sub_neg _ _).symm
    have there := (seams.comp_tendsto hn.nat).trans (totErr_coarse hn)
    have gap := (h.lip_O (fun s => n s * T) (A f.d)).trans (snap hf.d_pos ht clock.sharp)
    refine jacRead hf ha hc (((start.add there).add gap).congr_left fun s => ?_)
    rw [Function.comp_apply, sub_add_sub_cancel, sub_add_sub_cancel]

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Obs.Playback.makeJacClockAPI

/-! ## Ordinary arrival -/

def rMark (c : Calendar) (scr : Script) (y : ℕ) := (2 / c.P) * √(squareMark scr y)

def rSlope (c : Calendar) (scr : Script) (i : ℤ) := (2 / c.P) * √(c.detune scr i)

def mark (f : Firmware) (scr : Script) (y : ℕ) : ℝ := f.C * scr.b y

lemma rRunning (hf : f.Valid) (ha : f.Allows scr) (hc : f.Timed c) :
    Running c (rMark c scr) (rSlope c scr) := by
  have := hc.runs
  have pos := div_pos zero_lt_two c.P_pos
  have mono : Monotone (fun x => (2 / c.P) * √x) := fun x y h =>
    mul_le_mul_of_nonneg_left (sqrt_le_sqrt h) pos.le
  constructor
  · refine ⟨_, mul_pos pos (sqrt_pos.mpr (show (0 : ℝ) < 18 by norm_num)), fun i => ?_⟩
    rw [rSlope, abs_of_nonneg (mul_nonneg pos.le (sqrt_nonneg _))]
    exact mono (detune_le ha c i)
  · intro k
    have w := (bounds hc ha hf).sqrt_detune_step k 1
    simp_rw [pow_one] at w
    exact (w.isBigO.const_mul_left (2 / c.P)).congr_left fun _ => mul_sub _ _ _
  · exact fun hy h ht => track_cover (p := squareMark scr) mono hy h ht

variable {w : Dials}

lemma gain_proxy (hf : f.Valid) (ha : f.Allows scr) (hw : w.Valid f)
    {U W} (gains : w.Gains scr U W) :
    (fun n : ℕ => U n - Z w.cal scr (n * w.T)) =O[atTop] totErr := by
  obtain ⟨k, he, step⟩ := gains.u
  refine (rRunning hf ha hw.timed).seams hw.T_pos he (step.congr_left fun n => ?_)
  rw [he, rSlope, ← mul_assoc, mul_assoc (k : ℝ) w.cal.P,
    mul_div_cancel₀ _ w.cal.P_pos.ne', mul_comm (k : ℝ)]

lemma Z_lip (hf : f.Valid) (ha : f.Allows scr) (hc : f.Timed c) :
    ∃ C > 0, ∀ x y, |Z c scr x - Z c scr y| ≤ C * |x - y| :=
  (rRunning hf ha hc).lip

lemma normalize (hf : f.Valid) (ha : f.Allows scr) (hc : f.Timed c)
    {b} (hb : Tracks soon b speed) :
    ∃ D > 0, ∀ᶠ s in soon, ∀ n : ℕ, n ∈ Icc (c.year (b s)) (c.year (b s) + 1) →
      |rMark c scr n * (√(ell s) / f.d) - mark f scr n| ≤ D / √(c.year (b s)) := by
  obtain ⟨C, hC, h⟩ := O_bound (length_along hc hb)
  let K := 2 / c.P / f.d
  have hk : 0 < K := div_pos (div_pos zero_lt_two c.P_pos) hf.d_pos
  have g := hf.gamma_pos
  refine ⟨K * 3 * √(C + f.gamma), by positivity, ?_⟩
  filter_upwards [h, ell_pos, (years hc hf hb).pos] with s hs hp hy n hn
  have lo := Nat.cast_le (α := ℝ) |>.mpr hn.1
  have hi : (n : ℝ) ≤ c.year (b s) + (1 : ℝ) := by exact_mod_cast hn.2
  have np := hy.trans_le lo
  have n1 : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.cast_pos.mp np
  have gap : |ell s - f.gamma * n| ≤ C + f.gamma := by
    change |ell s - _| ≤ _ at hs
    rw [abs_le] at hs ⊢
    exact ⟨by rarith [hs.1, g * hi], by rarith [hs.2, g * lo, g]⟩
  have bp := b_pos ha n
  have eq : rMark c scr n * (√(ell s) / f.d) - mark f scr n =
      K * scr.b n * (√(ell s) - √(f.gamma * n)) / √n := by
    rw [rMark, squareMark, max_eq_left n1, sqrt_div' _ np.le, sqrt_sq bp.le,
      mark, Firmware.C, ← hc.period, sqrt_mul g.le]
    unfold K
    have np' := sqrt_pos.mpr np
    field_simp
  rw [eq, abs_div, abs_of_pos (sqrt_pos.mpr np), abs_mul, abs_of_pos (mul_pos hk bp)]
  apply div_le_div₀ (by positivity) _ (sqrt_pos.mpr hy) (sqrt_le_sqrt lo)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (b_range ha n).2 hk.le)
    ((root_sub hp.le (mul_nonneg g.le np.le)).trans (sqrt_le_sqrt gap))
    (abs_nonneg _) (by positivity)

/-- Strengthened form of the year rule. -/
structure Shows (c : Calendar) (p : ℕ → ℝ) (b x : ℝ → ℝ) : Prop where
  band : ∃ C > 0, ∀ᶠ s in soon, ∀ lo hi : ℝ, Covers c p (b s) lo hi →
    x s ∈ Icc (lo - C / √(c.year (b s))) (hi + C / √(c.year (b s)))

lemma shows (hf : f.Valid) (ha : f.Allows scr) (hw : w.Valid f) {y b}
    (hy : (y - baseline f scr w) =O[soon] coarse) (hb : (b - A f.d) =O[soon] coarse) :
    Shows w.cal (mark f scr) b (fine y) := by
  have := hw.timed.runs
  let v s := late w.cal (rSlope w.cal scr) (b s)
  have h := rRunning hf ha hw.timed
  have err : (fun s => fine y s * typical s - v s * A f.d s) =O[soon] coarse := by
    refine (hy.add (h.use_late hf hw.timed hb)).congr' ?_ .rfl
    filter_upwards [typical_pos] with s hs
    rw [fine, div_mul_cancel₀ _ hs.ne']
    exact sub_add_sub_cancel (y s) (baseline f scr w s) (v s * A f.d s)
  have ht := tracks_of_sharp hf.d_pos hb
  have hyt := years hw.timed hf ht
  obtain ⟨C, hc, hC⟩ := divide_error (x := fine y) hyt (.of_forall fun _ => le_rfl) err
  obtain ⟨D, hd, hD⟩ := normalize hf ha hw.timed ht
  refine ⟨C + D, add_pos hc hd, ?_⟩
  filter_upwards [hyt.pos, ell_pos, speed_pos, hC, hD] with s hs hp hv h1 h2 lo hi hcov
  have eq : A f.d s / typical s = √(ell s) / f.d := by
    rw [A, typical]
    field_simp
  rw [mul_div_assoc, eq] at h1
  rw [add_comm C D, add_div, ← sub_sub, ← add_assoc]
  apply perturb _ h1
  apply h.late_scaled (Nat.cast_pos.mp hs) (div_pos (sqrt_pos.mpr hp) hf.d_pos)
  intro n hn
  refine perturb (hcov n hn) (h2 n ?_)
  rcases hn with rfl | ⟨rfl, _⟩
  · exact ⟨le_rfl, Nat.le_succ _⟩
  · exact ⟨Nat.le_succ _, le_rfl⟩

lemma abs_close {x a e : ℝ} (h : x ∈ Icc (a-e) (a+e)) : |x - a| ≤ e := by
  rw [abs_le]
  exact ⟨by rarith [h.1], by rarith [h.2]⟩

lemma rule (hf : f.Valid) (ha : f.Allows scr) (hw : w.Valid f) {y}
    (hy : (y - baseline f scr w) =O[soon] coarse) : YearRule f scr w (fine y) := by
  intro b hb
  obtain ⟨C, _, hC⟩ := (shows hf ha hw hy hb).band
  refine ⟨C, ?_⟩
  filter_upwards [hC] with s hs
  exact ⟨hs _ _ (cover_pair _ _ _), fun h => abs_close (hs _ _ (cover_checkpoint _ h))⟩

/-! ## Cluster intervals -/

structure Envelope {α : Type} (x : α → ℝ) (l : Filter α) (a b : ℝ) : Prop where
  low : MapClusterPt a l x
  high : MapClusterPt b l x
  box {u v} : u < a → b < v → ∀ᶠ s in l, x s ∈ Icc u v

namespace Envelope

variable {α : Type} {l : Filter α} {x : α → ℝ} {a b : ℝ}

lemma natural [l.NeBot] (h : ∀ᶠ s in l, x s ∈ Icc a b) :
    Envelope x l (liminf x l) (limsup x l) := by
  have lo : l.IsBoundedUnder (· ≥ ·) x := ⟨a, h.mono fun _ h => h.1⟩
  have hi : l.IsBoundedUnder (· ≤ ·) x := ⟨b, h.mono fun _ h => h.2⟩
  refine ⟨.liminf hi.isCoboundedUnder_ge lo, .limsup lo.isCoboundedUnder_le hi, ?_⟩
  intro u v hu hv
  filter_upwards [eventually_lt_of_lt_liminf hu lo, eventually_lt_of_limsup_lt hv hi] with s hs ht
  exact ⟨hs.le, ht.le⟩

variable (h : Envelope x l a b)
include h

lemma lower : l.IsBoundedUnder (· ≥ ·) x :=
  ⟨_, (h.box (sub_one_lt a) (lt_add_one b)).mono fun _ h => h.1⟩

lemma upper : l.IsBoundedUnder (· ≤ ·) x :=
  ⟨_, (h.box (sub_one_lt a) (lt_add_one b)).mono fun _ h => h.2⟩

lemma inf_eq [l.NeBot] : liminf x l = a := by
  apply le_antisymm (h.low.liminf_le h.lower)
  refine le_of_forall_lt_imp_le_of_dense fun _ hu => ?_
  exact le_liminf_of_le h.upper.isCoboundedUnder_ge
    ((h.box hu (lt_add_one b)).mono fun _ h => h.1)

lemma sup_eq [l.NeBot] : limsup x l = b := by
  refine le_antisymm ?_ (h.high.le_limsup h.upper)
  refine le_of_forall_gt_imp_ge_of_dense fun _ hv => ?_
  exact limsup_le_of_le h.lower.isCoboundedUnder_le
    ((h.box (sub_one_lt a) hv).mono fun _ h => h.2)

lemma encloses [l.NeBot] {t} (ht : MapClusterPt t l x) : t ∈ Icc a b := by
  rw [← h.inf_eq, ← h.sup_eq]
  exact ⟨ht.liminf_le h.lower, ht.le_limsup h.upper⟩

lemma bounds [l.NeBot] {u v} (hw : ∀ᶠ s in l, x s ∈ Icc u v) :
    u ≤ a ∧ a ≤ b ∧ b ≤ v := by
  refine ⟨?_, (h.encloses h.low).2, ?_⟩
  · rw [← h.inf_eq]
    exact le_liminf_of_le h.upper.isCoboundedUnder_ge (hw.mono fun _ h => h.1)
  · rw [← h.sup_eq]
    exact limsup_le_of_le h.lower.isCoboundedUnder_le (hw.mono fun _ h => h.2)

lemma scale {K} (hk : 0 < K) : Envelope (fun s => K * x s) l (K * a) (K * b) := by
  have k : Continuous (fun y => K * y) := continuous_const.mul continuous_id'
  refine ⟨h.low.tendsto_comp (k.tendsto _), h.high.tendsto_comp (k.tendsto _), ?_⟩
  intro u v hu hv
  filter_upwards [h.box ((div_lt_iff₀' hk).mpr hu) ((lt_div_iff₀' hk).mpr hv)] with s hs
  exact ⟨(div_le_iff₀' hk).mp hs.1, (le_div_iff₀' hk).mp hs.2⟩

end Envelope

lemma Envelope.fills {x : ℝ → ℝ} {a b} (h : Envelope x soon a b)
    (hc : ∀ᶠ s in soon, ContinuousAt x s) {t} (ht : t ∈ Icc a b) :
    MapClusterPt t soon x := by
  rcases ht.1.eq_or_lt with rfl|ha
  · exact h.low
  rcases ht.2.eq_or_lt with rfl|hb
  · exact h.high
  refine mapClusterPt_iff_frequently.mpr fun A hA hno => ?_
  obtain ⟨u, hu, hw⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (hc.and hno)
  have near : ∀ᶠ s in soon, s ∈ Ioc 0 u := Ioc_mem_nhdsGT hu
  obtain ⟨i, hi, hip⟩ := ((h.low.frequently (gt_mem_nhds ha)).and_eventually near).exists
  obtain ⟨j, hj, hjp⟩ := ((h.high.frequently (lt_mem_nhds hb)).and_eventually near).exists
  have sub : uIcc i j ⊆ Ioc 0 u := ordConnected_Ioc.uIcc_subset hip hjp
  obtain ⟨k, hk, he⟩ := intermediate_value_uIcc
    (fun _ hs => (hw (sub hs)).1.continuousWithinAt)
    (mem_uIcc_of_le (le_of_lt hi) (le_of_lt hj))
  exact (hw (sub hk)).2 (show x k ∈ A from he.symm ▸ mem_of_mem_nhds hA)

/-! ## Checkpoints -/

def check (c : Calendar) (d : ℝ) (n : ℕ) := exp (-(c.startTime n * d))

lemma hits {d} (hd : 0 < d) (n) : A d (check c d n) = c.startTime n := by
  rw [check, A, speed_back, mul_div_cancel_right₀ _ hd.ne']

lemma checks (c : Calendar) [c.Runs] {d} (hd : 0 < d) : Tendsto (check c d) atTop soon := by
  have h : Tendsto c.startTime atTop atTop := tendsto_atTop.2 fun t =>
    (eventually_ge_atTop (c.year t + 1)).mono fun _ hn =>
      (c.lt_startTime_succ t).le.trans (c.startTime_strictMono.monotone hn)
  exact exp_back.comp (h.atTop_mul_const hd)

namespace Shows

variable [c.Runs]

variable {p : ℕ → ℝ} {d : ℝ} {x : ℝ → ℝ}
    (hd : 0 < d) (h : Shows c p (A d) x)
include hd h

lemma checkpoints : ∃ C > 0, ∀ᶠ n in atTop, |x (check c d n) - p n| ≤ C / √n := by
  obtain ⟨C, hc, hC⟩ := h.band
  refine ⟨C, hc, ?_⟩
  filter_upwards [(checks c hd).eventually hC] with n hn
  rw [hits hd] at hn
  have w := abs_close (hn _ _ (cover_checkpoint _ (congrArg c.startTime
    (c.year_startTime n).symm)))
  rwa [c.year_startTime] at w

lemma lifts {v} (hv : MapClusterPt v atTop p) : MapClusterPt v soon x := by
  obtain ⟨C, _, hC⟩ := h.checkpoints hd
  have gap : Tendsto (fun n => dist (p n) (x (check c d n))) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
      ((tendsto_const_nhds (x := C)).div_atTop
        (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
    filter_upwards [hC] with n hn
    rw [dist_comm]
    exact hn
  obtain ⟨u, hu, ht⟩ := hv.exists_seq_tendsto
  have w : Tendsto (x ∘ check c d ∘ u) atTop (𝓝 v) := hu.congr_dist (gap.comp ht)
  exact .of_comp ((checks c hd).comp ht) w.mapClusterPt

lemma envelope {a b} (hp : Envelope p atTop a b) : Envelope x soon a b := by
  refine ⟨h.lifts hd hp.low, h.lifts hd hp.high, ?_⟩
  intro u v hu hv
  obtain ⟨j, hj, hj'⟩ := exists_between hu
  obtain ⟨k, hk', hk⟩ := exists_between hv
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hp.box hj' hk')
  obtain ⟨C, _, hC⟩ := h.band
  have hy := c.tendsto_year.comp (tracks_A hd).left
  have gap : Tendsto (fun s => C / √(c.year (A d s))) soon (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hy))
  filter_upwards [hC, hy.eventually (eventually_ge_atTop N), gap.eventually
    (ge_mem_nhds (sub_pos.mpr hj)), gap.eventually (ge_mem_nhds (sub_pos.mpr hk))]
    with s hs hn h1 h2
  apply Icc_subset_Icc (le_sub_comm.mp h1) (le_sub_iff_add_le'.mp h2)
  exact hs _ _ fun i hi => hN i (hn.trans (by
    rcases hi with rfl | ⟨rfl, _⟩
    · exact le_rfl
    · exact Nat.le_succ _))

end Shows

/-! ## Running minimum -/

lemma eventually_sooner {P : ℝ → Prop} (h : ∀ᶠ r in soon, P r) :
    ∀ᶠ s in soon, ∀ r ∈ Ioc 0 s, P r := by
  obtain ⟨u, hu, hw⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp h
  filter_upwards [Ioc_mem_nhdsGT hu] with s hs r hr
  exact hw ⟨hr.1, hr.2.trans hs.2⟩

lemma error_decay {n k : ℕ} (hn : 0 < n) (hk : n ≤ k)
    {C D : ℝ} (hc : 0 < C) (h : C ≤ D) :
    C / √k ≤ D / √n :=
  div_le_div₀ (hc.le.trans h) h (sqrt_pos.mpr (Nat.cast_pos.mpr hn))
    (sqrt_le_sqrt (Nat.cast_le.mpr hk))

lemma checkpoint_earlier [c.Runs] {d s : ℝ} (hd : 0 < d) (hs : 0 < s) {n}
    (hn : c.year (A d s) + 1 ≤ n) : check c d n ∈ Ioc 0 s := by
  have h := (div_le_iff₀ hd).mp ((c.lt_startTime_succ (A d s)).le.trans
    (c.startTime_strictMono.monotone hn))
  exact ⟨exp_pos _, (exp_le_exp.mpr (neg_le_neg h)).trans (back_speed hs).le⟩

lemma Shows.running_minimum [c.Runs] {p q : ℕ → ℝ} {d : ℝ} {x : ℝ → ℝ}
    (hd : 0 < d) (h : Shows c p (A d) x)
    (tails : ∀ n u, u ≤ q n ↔ ∀ i ≥ n, u ≤ p i) :
    ∃ C, ∀ᶠ s in soon,
      let y := c.year (A d s)
      (⨅ r : Ioc 0 s, x r) ∈
        Icc (min (q y) (q (y+1)) - C / √y) (max (q y) (q (y+1)) + C / √y) := by
  obtain ⟨B, hb, hB⟩ := h.band
  obtain ⟨D, hd', hD⟩ := h.checkpoints hd
  obtain ⟨N, hN⟩ := eventually_atTop.mp hD
  have hy := c.tendsto_year.comp (tracks_A hd).left
  let C := max B D
  refine ⟨C, ?_⟩
  filter_upwards [soon_pos, eventually_sooner hB, hy.eventually (eventually_gt_atTop N)]
    with s hs hok hys
  intro y
  have yp : 0 < y := (Nat.zero_le _).trans_lt hys
  apply Icc_subset_Icc (sub_le_sub (min_le_left ..) le_rfl) (add_le_add (le_max_right ..) le_rfl)
  have lo (r : Ioc 0 s) : q y - C / √y ≤ x r := by
    have late : y ≤ c.year (A d r) := c.year_monotone
      (div_le_div_of_nonneg_right (neg_le_neg (log_le_log r.prop.1 r.prop.2)) hd.le)
    have hv := (hok _ r.prop _ _ (cover_pair _ _ _)).1
    have low := (tails y (q y)).mp le_rfl
    exact (sub_le_sub (le_min (low _ late) (low _ (late.trans (Nat.le_succ _))))
      (error_decay yp late hb (le_max_left ..))).trans hv
  have : Nonempty (Ioc 0 s) := ⟨s, hs, le_rfl⟩
  refine ⟨le_ciInf lo, ?_⟩
  rw [← sub_le_iff_le_add, tails]
  intro i hi
  rw [sub_le_iff_le_add]
  have here := ciInf_le (f := fun r : Ioc 0 s => x r)
    ⟨_, forall_mem_range.mpr lo⟩ ⟨_, checkpoint_earlier hd hs hi⟩
  refine here.trans ?_
  have yi := (Nat.le_succ y).trans hi
  have est := (abs_le.mp (hN i (hys.le.trans yi))).2.trans
    (error_decay yp yi hd' (le_max_right B D))
  exact sub_le_iff_le_add'.mp est

lemma tails (hf : f.Valid) (ha : f.Allows scr) (n : ℕ) (u : ℝ) :
    u ≤ f.vTail scr n ↔ ∀ i ≥ n, u ≤ mark f scr i := by
  rw [Firmware.vTail, ← div_le_iff₀' hf.C_pos, le_ciInf_iff]
  · exact ⟨fun h i hi => (div_le_iff₀' hf.C_pos).mp (h ⟨i, hi⟩),
      fun h i => (div_le_iff₀' hf.C_pos).mpr (h i i.prop)⟩
  · exact ⟨1, forall_mem_range.mpr fun i => (b_range ha _).1⟩

/-! ## Conclusion -/

lemma self_error (f : Firmware) (scr : Script) (w : Dials) :
    (baseline f scr w - baseline f scr w) =O[soon] coarse := by
  rw [sub_self]
  exact isBigO_zero _ _

lemma sync {y} (hy : (y - baseline f scr w) =O[soon] coarse)
    (u : ℕ → ℝ) (hu : Tendsto u atTop soon) (v : ℝ) :
    Tendsto (fine y ∘ u) atTop (𝓝 v) ↔ Tendsto (fine (baseline f scr w) ∘ u) atTop (𝓝 v) := by
  have h := (hy.trans_isLittleO coarse_typical).tendsto_div_nhds_zero
  simp only [Pi.sub_apply, sub_div] at h
  have gap := h.abs
  rw [abs_zero] at gap
  refine ⟨fun m => m.congr_dist (gap.comp hu), fun m => m.congr_dist ?_⟩
  simp_rw [dist_comm ((fine (baseline f scr w) ∘ u) _)]
  exact gap.comp hu

variable (hf : f.Valid) (ha : f.Allows scr)
include hf ha

lemma mark_envelope : Envelope (mark f scr) atTop (f.vLo scr) (f.vHi scr) :=
  (Envelope.natural (x := fun n => (scr.b n : ℝ)) (l := atTop)
    (.of_forall (b_range ha))).scale hf.C_pos

lemma endpoints : f.C ≤ f.vLo scr ∧ f.vLo scr ≤ f.vHi scr ∧ f.vHi scr ≤ 3 * f.C := by
  apply (mark_envelope hf ha).bounds
  filter_upwards with n
  exact ⟨le_mul_of_one_le_right hf.C_pos.le (b_range ha n).1,
    (mul_le_mul_of_nonneg_left (b_range ha n).2 hf.C_pos.le).trans (mul_comm _ _).le⟩

variable (hw : w.Valid f)
include hw

lemma proxy_envelope :
    Envelope (fine (baseline f scr w)) soon (f.vLo scr) (f.vHi scr) :=
  have := hw.timed.runs
  (shows hf ha hw (self_error ..) (self_sharp _)).envelope hf.d_pos (mark_envelope hf ha)

lemma proxy_cont : ∀ᶠ s in soon, ContinuousAt (fine (baseline f scr w)) s := by
  filter_upwards [soon_pos, speed_pos, high_pos (tendsto_log_atTop.comp tendsto_speed),
    high_pos sqrt_ell_top, typical_pos] with s hp hv hl he ht
  have cs : ContinuousAt speed s := (continuousAt_id.log hp.ne').neg
  have ce : ContinuousAt ell s := (cs.log hv.ne').log hl.ne'
  have cz : Continuous (Z w.cal scr) := (rRunning hf ha hw.timed).continuous
  have cb : ContinuousAt (baseline f scr w) s := cz.continuousAt.comp (cs.div_const f.d)
  exact cb.div (cs.div ce.sqrt he.ne') ht.ne'

theorem typicalLaw {y} (hy : (y - baseline f scr w) =O[soon] coarse) :
    TypicalLaw f scr w y := by
  have := hw.timed.runs
  have sh := shows hf ha hw hy (self_sharp _)
  have env := sh.envelope hf.d_pos (mark_envelope hf ha)
  refine ⟨hy, rule hf ha hw hy, env.inf_eq, env.sup_eq, ?_, sync hy, ?_⟩
  · intro v
    constructor
    · rintro ⟨u, hu, hv⟩
      exact env.encloses (.of_comp hu hv.mapClusterPt)
    · intro h
      obtain ⟨u, hv, hu⟩ := ((proxy_envelope hf ha hw).fills (proxy_cont hf ha hw) h).exists_seq_tendsto
      exact ⟨u, hu, (sync hy u hu v).mpr hv⟩
  · intro D hD
    obtain ⟨C, hC⟩ := sh.running_minimum hf.d_pos (tails hf ha)
    exact hD.slow.transfer (years hw.timed hf (tracks_A hf.d_pos)) hD.equiv hC

theorem baselineLaw : BaselineLaw f scr w := by
  have hlo := hf.C_pos.trans_le (endpoints hf ha).1
  obtain ⟨u, hu, hu'⟩ := exists_between hlo
  obtain ⟨v, hv⟩ := exists_gt (f.vHi scr)
  have pos : ∀ᶠ s in soon, baseline f scr w s ∈ Icc (u * typical s) (v * typical s) := by
    filter_upwards [(proxy_envelope hf ha hw).box hu' hv, typical_pos] with s hs hp
    exact ⟨(le_div_iff₀ hp).mp hs.1, (div_le_iff₀ hp).mp hs.2⟩
  refine ⟨theta_of_between hu typical_pos pos, ?_, endpoints hf ha,
    (typicalLaw hf ha hw (self_error ..)).normalized⟩
  filter_upwards [pos, typical_pos] with s hs hp
  exact (mul_pos hu hp).trans_le hs.1

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.Playback
