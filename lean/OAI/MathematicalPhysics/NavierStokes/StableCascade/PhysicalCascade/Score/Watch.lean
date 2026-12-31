module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Forecast
import OAI.Analysis.AsymptoticField.SeparatedParameters.Separated

/-!
# Through a part of a year

Walk safety, gains, origin areas (IV GV). We use actual observed
drifts as in the walk test, with noise budget through stopping.
Security will be phrased at the *start* of such a walk; to check
security inside, consider suffixes.

* Quiet arrival ignores yet-to-open chambers; avoids live chamber
  interiors. Bootstrap wind comparison through all suffixes.
* Hot arrival in a chamber: show the level stays high as far back as
  needed (inclusive through the first chamber knot). Use quiet
  control up to first entrance.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.IncompressibleFlow OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.PhysicalCascade.Score

open Analysis.AsymptoticField Set Calendar
open scoped FastVector

variable [Scale] [P : Params] {i a b c j s : ℕ} {x y : R3} {r : Chamber} {v : ℝ}

abbrev margin (i : ℕ) := (big 286 i)⁻¹

lemma self_near : ‖x - x‖ ≤ margin i := by
  rw [sub_self, norm_zero]; exact inv_nonneg.mpr (scalePower_pos ..).le

variable [Calendar]

/-! ### Time charges -/

/-- Rough matrix cost through arc. -/
abbrev toll (i : ℕ) := Real.exp (vpow 0.001 i)

abbrev span (i a b c : ℕ) : ℝ := time i a c - time i a b

lemma span_nonneg (h : b ≤ c) : 0 ≤ span i a b c :=
  sub_nonneg.mpr (time_mono _ _ h)

lemma span_two : span i a b c ≤ 2 :=
  (sub_le_self _ (time_nonneg ..)).trans
    ((time_lt_last ..).trans (Age.R.good i).last_lt_two).le

lemma span_step : span i a j c = delta i a j + span i a (j + 1) c := by
  rw [delta, span, span]
  ring

section Time
variable [Separated P]

lemma span_late (ha : active < a) : span i a b c ≤ (big 1104 i)⁻¹ := by
  rw [span, time_span]
  have hf : big 1104 i ≤ Age.R.factor i a := by
    refine le_trans (b := ratio i ^ active) ?_ ?_
    · rw [ratio, ← Pi.pow_apply, ← scalePower_mul_natCast]
      exact scalePower_mono (by separate) i
    · change _ ≤ (ratio i ^ 2) ^ a
      have hr : 1 ≤ ratio i := one_le_two.trans (Age.R.good i).two_le
      exact (pow_le_pow_right₀ hr ha.le).trans
        (pow_le_pow_left₀ (zero_le_one.trans hr) (le_self_pow₀ hr (by decide)) _)
  refine (mul_le_of_le_one_right (inv_nonneg.mpr ((Age.R.good i).factor_pos a).le) ?_).trans ?_
  · exact (sub_le_self _ (epoch_nonneg ..)).trans (epoch_le_one ..)
  · exact inv_anti₀ (scalePower_pos ..) hf

variable [Funded i]

lemma clock_bound {dt : ℝ}
    (h : |dt - delta i a j| ≤ delta i a j / vpow 0.1 i) :
    dt ∈ Icc 0 (2 * delta i a j) := by
  have b := duration_cost h (by bank [])
  exact ⟨(div_nonneg (delta_nonneg ..) zero_le_two).trans b.1, b.2⟩

lemma tiny_step : delta i a j ≤ (big 1104 i)⁻¹ :=
  (delta_le ..).trans (by bank [])

lemma span_toll : Real.exp (2 * span i a b c * rate i) ≤ toll i :=
  Real.exp_le_exp.mpr (by bank [span_two (i := i) (a := a) (b := b) (c := c)])

omit [Funded i] in
lemma time_near (h : b ≤ c) (d : span i a b c ≤ (big 1104 i)⁻¹) :
    |time i a b - time i a c| ≤ margin i := by
  rw [abs_sub_comm, abs_of_nonneg (span_nonneg h)]
  exact d.trans (inv_anti₀ (scalePower_pos ..) (scalePower_mono (by separate) i))

lemma time_step_near : |time i a j - time i a (j + 1)| ≤ margin i :=
  time_near (Nat.le_succ _) tiny_step

end Time

/-! ### Stamp accounting -/

lemma Chamber.Awake.later (h : r.Awake i a b) (bc : b ≤ c) : r.Awake i a c :=
  h.imp_right (fun le => le.trans bc)

lemma Chamber.Part.sub {b' c'} (p : r.Part i a b c) (hb : b ≤ b') (hc : c' ≤ c) :
    r.Part i a b' c' := by
  cases r with
  | minus => exact ⟨p.1, hc.trans p.2⟩
  | main => exact fun ha => (p ha).trans hb

variable [Almanac]

lemma BayPad.pull {u w : ℝ} (p : BayPad i a b c y x)
    (spare : u + pad ≤ w) (hx : x ∈ bay i a c w) : y ∈ bay i a b u := by
  constructor
  · linarith only [(abs_le.mp p.room).1, spare, hx.1]
  · intro ha
    linarith only [(abs_le.mp (p.pocket ha)).2, spare, hx.2 ha]

lemma bay_near [Stamped i] (time : |time i a b - time i a c| ≤ margin i)
    (dist : ‖y - x‖ ≤ margin i) : BayPad i a b c y x :=
  ⟨Stamped.q.near (time_season ..) (time_season ..) time dist,
    fun ha => Stamped.e.near (time_pockets ha) (time_pockets ha) time dist⟩

section Stamp
variable [Separated P]

lemma BayPad.bay (p : BayPad i a b c y x)
    (hx : x ∈ bay i a c 0.06) : y ∈ bay i a b 0.05 :=
  p.pull (by separate) hx

lemma width_bay {d : Plan} (hx : x ∈ bay i a c (width d s)) : x ∈ bay i a c 0.06 :=
  bay_mono (le_trans (by norm_num) (width_lo d)) hx

lemma Chamber.Part.level_bay [Stamped i] (p : r.Part i a b c) (on : r.Awake i a j)
    (hit : 0.001 ≤ r.level i a j x) : x ∈ bay i a j 0.2 := by
  cases r with
  | minus =>
    obtain ⟨rfl, _⟩ := p
    exact bay_of_s (t := time i 0 j) hit
  | main => exact bay_of_d on hit

variable [Funded i] [Stamped i]

lemma bay_before (h : x ∈ bay i a (j + 1) 0.05) : x ∈ bay i a j 0.04 :=
  (bay_near time_step_near self_near).pull (by separate) h

lemma Chamber.Awake.step (on : r.Awake i a j) (dist : ‖y - x‖ ≤ margin i) :
    |r.level i a j y - r.level i a (j + 1) x| ≤ pad := by
  cases r with
  | minus => exact Stamped.s.near trivial trivial (time_step_near (j := j) (a := a)) dist
  | main =>
    exact Stamped.d.near (time_wakes on) (time_wakes (on.later (Nat.le_succ _)))
      time_step_near dist

end Stamp

/-! ### Watches on walks -/

structure Quiet (i a b c : ℕ) (r : Chamber) (x : R3) : Prop where
  part : r.Part i a b c
  bay : x ∈ bay i a c 0.06
  cool : r.Cool i a c x

structure Hot (i a b c : ℕ) (r : Chamber) (x : R3) (v : ℝ) : Prop where
  part : r.Part i a b c
  on : r.Awake i a b
  lo : 0.65 ≤ v
  hi : v ≤ 0.69
  hit : v ≤ r.level i a c x

lemma Quiet.tail (q : Quiet i a b c r x) (hj : b ≤ j) :
    Quiet i a j c r x :=
  { q with part := q.part.sub hj le_rfl }

lemma Hot.tail (h : Hot i a b c r x v) (hj : b ≤ j) :
    Hot i a j c r x v :=
  { h with part := h.part.sub hj le_rfl, on := h.on.later hj }

variable [Propellant]

namespace Route
variable (g : Route)

structure Run (i a b c : ℕ) : Prop extends g.Walk i a b c where
  control {j : ℕ} : j ∈ Ico b c → Control i a j (g.u j)

structure Trip (i a b c : ℕ) (x : R3) : Prop extends g.Run i a b c where
  target : g.y c = x
  one : g.m c = 1

end Route

/-- Through any suffix [j,c] of the knots from b to c: for any
controlled trip to x (not necessarily restricted from a single
longer walk), the start point is safe. -/
def Watch (i a b c : ℕ) (x : R3) : Prop :=
  ∀ ⦃j : ℕ⦄ ⦃g : Route⦄, b ≤ j → g.Trip i a j c x →
    g.y j ∈ bay i a j 0.05

variable {g : Route}

namespace Route

lemma Run.sub {b' c'} (w : g.Run i a b c) (hb : b ≤ b') (hc : c' ≤ c) (h : b' ≤ c') :
    g.Run i a b' c' :=
  have steps := Ico_subset_Ico hb hc
  {
    order := h
    timing hj := w.timing (steps hj)
    step hj := w.step (steps hj)
    noise hj := w.noise (Icc_subset_Icc hb hc hj)
    control hj := w.control (steps hj)
  }

lemma Run.next (w : g.Run i a b c) (h : b + 1 ≤ c) : g.Run i a (b + 1) c :=
  w.sub (Nat.le_succ _) le_rfl h

end Route

/-! ### Crude gain and speed, through short spans -/

variable [Separated P] [Funded i] [Stamped i]

lemma Route.Run.near (w : g.Run i a b (b + 1))
    (safe : g.y (b + 1) ∈ bay i a (b + 1) 0.05) :
    ‖g.y b - g.y (b + 1)‖ ≤ margin i := by
  have hb : b ∈ Ico b (b + 1) := ⟨le_rfl, Nat.lt_succ_self _⟩
  have dt := clock_bound (w.timing hb)
  have speed := (w.control hb (bay_before safe)).1
  have eq : g.y (b + 1) - g.y b = g.pos (b + 1) - g.pos b + (g.z (b + 1) - g.z b) := by
    unfold Route.pos
    abel
  rw [norm_sub_rev, eq, (w.step hb).1]
  bank [speed, dt.1, dt.2, tiny_step (i := i) (a := a) (j := b),
    w.noise ⟨le_rfl, w.order⟩, w.noise ⟨w.order, le_rfl⟩]

lemma Route.Run.amp_cost (w : g.Run i a b c) (h : b + 1 ≤ c)
    (safe : g.y (b + 1) ∈ bay i a (b + 1) 0.05) :
    ‖Cubature.amp (g.dt b) (g.u b) (g.y (b + 1))‖ ≤ Real.exp (2 * delta i a b * rate i) := by
  have dt := clock_bound (w.timing ⟨le_rfl, h⟩)
  apply le_trans (norm_add_le ..)
  apply le_trans _ (Real.add_one_le_exp _)
  rw [norm_one, add_comm]
  refine add_le_add_left ?_ _
  apply (norm_smul_of_nonneg dt.1 (fderiv ℝ (g.u b) (g.y (b + 1)))).le.trans
  by_cases hp : Positive i b
  · exact mul_le_mul dt.2 ((w.control ⟨le_rfl, h⟩ (bay_before safe)).2 hp).1
      (norm_nonneg _) (dt.1.trans dt.2)
  · rw [delta_zero hp, mul_zero] at dt
    rw [dt.2.antisymm dt.1, delta_zero hp, mul_zero, zero_mul, zero_mul]

lemma Watch.gain (safe : Watch i a b c x) (hj : b ≤ j) (t : g.Trip i a j c x) :
    ‖g.m j‖ ≤ Real.exp (2 * span i a j c * rate i) := by
  induction t.order using Nat.decreasingInduction with
  | self =>
      simp [t.one, span]
  | of_succ j h ih =>
      have tail : g.Trip i a (j + 1) c x := ⟨t.next h, t.target, t.one⟩
      rw [(t.step ⟨le_rfl, h⟩).2]
      apply le_trans (norm_mul_le ..)
      rw [span_step, add_comm (delta ..), mul_add, add_mul, Real.exp_add]
      have hnext := Nat.le_succ_of_le hj
      exact mul_le_mul (ih hnext tail) (t.amp_cost h (safe hnext tail))
        (norm_nonneg _) (Real.exp_pos _).le

lemma Watch.cost (w : Watch i a b c x) (hj : b ≤ j) (t : g.Trip i a j c x) :
    ‖g.m j‖ ≤ toll i :=
  (w.gain hj t).trans span_toll

lemma Watch.short (w : Watch i a b c x) (hj : b ≤ j) (t : g.Trip i a j c x)
    (short : span i a j c ≤ (vpow 1 i)⁻¹) :
    ‖g.m j‖ ≤ inkGain i := by
  apply (w.gain hj t).trans
  exact Real.exp_le_exp.mpr (by bank [short])

/-! ### Quiet arrivals -/

/-- One more step of exterior agreement, given the drift conclusions for
the shorter suffix. -/
lemma Route.Run.extend (w : g.Run i a b c) (h : b + 1 ≤ c)
    (q : Quiet i a b c r (g.y c)) (d : g.Return i a (b + 1) c) : g.Like i a b := by
  have safe := bay_before (d.bay.bay q.bay)
  refine ⟨safe, fun pos => ((w.control ⟨le_rfl, h⟩ safe).2 pos).2 ?_⟩
  intro hon
  cases r with
  | minus =>
    obtain ⟨ha, end_⟩ := q.part
    have := leave_lt i
    change a ≠ 0 ∨ land i ≤ b at hon
    omega
  | main =>
    have step := hon.step (self_near (x := g.y (b + 1)))
    have drift := d.level (q.part.sub (Nat.le_succ _) le_rfl) (hon.later (Nat.le_succ _))
    have low := q.cool (hon.imp_right (fun le => le.trans_lt h))
    linarith only [(abs_le.mp step).2, (abs_le.mp drift).2, low, Eyelet.pad_le]

variable [Sound i]

lemma Route.Run.script (w : g.Run i a b c) (q : Quiet i a b c r (g.y c)) :
    g.Script i a b c := by
  induction w.order using Nat.decreasingInduction with
  | self =>
      exact ⟨w.toWalk, q.bay, fun hj => (hj.2.not_ge hj.1).elim⟩
  | of_succ b h ih =>
      have short := ih (w.next h) (q.tail (Nat.le_succ b))
      refine ⟨w.toWalk, q.bay, ?_⟩
      intro j hj
      rcases hj.1.eq_or_lt with rfl | lt
      · exact w.extend h q (Sound.script short)
      · exact short.like ⟨lt, hj.2⟩

lemma Quiet.report (q : Quiet i a b c r x) (t : g.Trip i a b c x) :
    g.Return i a b c := by
  obtain rfl := t.target
  exact Sound.script (t.script q)

lemma Quiet.gain (q : Quiet i a b c r x) (t : g.Trip i a b c x) :
    ‖g.m b‖ ≤ inkGain i := by
  obtain rfl := t.target
  exact (q.report t).toll q.part q.cool t.one

lemma Quiet.watch (q : Quiet i a b c r x) : Watch i a b c x := by
  intro j g hj t
  obtain rfl := t.target
  have v := q.tail hj
  exact (v.report t).bay.bay q.bay

/-! ### Hot arrivals -/

/-- The high level persists (up to pad). If it did not, we show by
induction that the forward walk never hits the requested level. At a
first hit, the bay bounds there permit a one-step speed estimate, so
it is still a quiet arrival. -/
lemma Hot.level (h : Hot i a b c r x v) (t : g.Trip i a b c x) :
    v - pad ≤ r.level i a b (g.y b) := by
  by_contra! bad
  apply h.hit.not_gt
  rw [← t.target]
  suffices ∀ j, b ≤ j → j ≤ c → r.level i a j (g.y j) < v from this c t.order le_rfl
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact fun _ => bad.trans (sub_lt_self _ pad_pos)
  | succ j hj ih =>
      intro hc
      by_contra! hit
      have on := h.on.later hj
      have bay := h.part.level_bay (on.later (Nat.le_succ _))
        (le_trans (by norm_num) (h.lo.trans hit))
      have step := t.sub hj hc (Nat.le_succ _)
      have slow := on.step (step.near (bay_mono (by norm_num) bay))
      have cool : r.level i a (j + 1) (g.y (j + 1)) ≤ 0.70 := by
        linarith only [(abs_le.mp slow).1, Eyelet.pad_le, ih (Nat.le_of_lt hc), h.hi]
      have w := t.sub le_rfl hc (Nat.le_succ_of_le hj)
      have q : Quiet i a b (j + 1) r (g.y (j + 1)) :=
        ⟨h.part.sub le_rfl hc, bay_mono (by norm_num) bay, fun _ => cool⟩
      have drift := (Sound.script (w.script q)).level q.part h.on
      linarith only [(abs_le.mp drift).1, bad, hit]

lemma Hot.lower (h : Hot i a b c r x v) (t : g.Trip i a b c x) :
    0.6 ≤ r.level i a b (g.y b) :=
  le_trans (by linarith only [h.lo, Eyelet.pad_le]) (h.level t)

lemma Hot.before (h : Hot i a b c r x v) (hj : b ≤ j) (t : g.Trip i a (j + 1) c x) :
    v - 0.005 ≤ r.level i a j (g.y (j + 1)) := by
  have start := (h.tail (Nat.le_succ_of_le hj)).level t
  have d := (h.on.later hj).step (self_near (x := g.y (j + 1)))
  linarith only [(abs_le.mp d).1, Eyelet.pad_le, start]

lemma Hot.watch (h : Hot i a b c r x v) : Watch i a b c x := by
  intro j g hj t
  have bay := h.part.level_bay (h.on.later hj)
    (le_trans (by norm_num) ((h.tail hj).lower t))
  exact bay_mono (by norm_num) bay

end StableCascade.PhysicalCascade.Score

end

end OAI.MathematicalPhysics.NavierStokes
