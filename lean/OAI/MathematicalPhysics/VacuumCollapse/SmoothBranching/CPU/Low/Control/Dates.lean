module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Low.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Local
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar

/-!
# The low calendar

Timing for writing, sensing, and serving pages. Up through limited
errors the stack clock is affine in each window; short fringes
bracket each edge for use in overlapping the programs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Low.Control

set_option autoImplicit false

public section
noncomputable section

open scoped FilterAll RealArith Ultra.Grow Ultra.UPar

open Ultra Ultra.Budget Param Cal

/-! ## Units in the window -/

lemma same_left {x : Hy ℝ} (s : Std YY x) (p : Ev (0 < x)) (y : Hy ℝ) :
    x * y ≐[level YY] y := by
  refine ⟨s.level_bound.mul_left .rfl, ?_⟩
  refine Budget.Bound.trans (.of_ev_eq ?_) ((s.map Inv.inv).level_bound.mul_left .rfl)
  exact p.mono fun p => (inv_mul_cancel_left₀ p.ne' _).symm

lemma slack {x y : Hy ℝ} (h : x ≺[level YY] y) (p : Ev (0 < y)) (ε : Hy ℝ)
    (s : Std YY ε := by upar) (hp : Ev (0 < ε) := by upar) :
    Ev (-(ε * y) < x ∧ x < ε * y) := by
  filter_upwards [strict_level_iff.mp h ε s hp, p] with i h p
  rwa [abs_of_pos p, abs_lt] at h

lemma span_unit_pos : Ev (0 < w * Splan) := by upar

section

variable [Scale]

lemma span_same : stackSpan ≐[level YY] L :=
  same_left (by upar) span_unit_pos L

lemma span_pos (ok : Scale.Ok) : Ev (0 < stackSpan) :=
  filter_all _ => mul_pos ¡span_unit_pos ¡ok.L_pos

lemma tiny_span (ok : Scale.Ok) {x : Hy ℝ} (h : Lim x) : x ≺[level YY] stackSpan :=
  fun g => ok.one_strict_L (span_same.2.trans (g.trans h))

lemma sqrt_tiny_span (ok : Scale.Ok) : √L ≺[level YY] stackSpan := by
  ugrow [span_same, ok.one_strict_L]

end

/-! ## Stack edges -/
section

variable [Device]

lemma edge_strictMono [UIdx] : StrictMono edge :=
  cal.time_strictMono.comp cal.stackCycle_strictMono

variable [DeviceOK] [Scale]

variable {i j k p : Hy ℤ} {l : Hy Lane} {u : Hy ℝ}

lemma time_alive : Alive (cal.time p) ↔ AliveCycle p := by
  rw [← aliveYear_iff_alive]
  simp only [Calendar.year_time, AliveCycle]

lemma edge_alive_iff : Alive (edge i) ↔ AliveStack i := by
  simp only [edge, time_alive, AliveCycle, AliveStack, Calendar.yearOfCycle_stackCycle]

lemma edge_alive (h : AliveStack i) : Alive (edge i) := edge_alive_iff.mpr h

lemma shift_alive (h : AliveStack i) (d : Lim ((j : ℝ) - i)) :
    AliveStack j := h.shift (d.mono level_le_powb)

lemma shift_gap (h : AliveStack i) (d : Lim ((j : ℝ) - i)) :
    Lim (edge j - edge i - ((j : ℝ) - i) * stackSpan) :=
  (h.time_chord (d.mono level_le_powb) (by upar)).trans d

lemma shift_near (h : AliveStack i) (d : Lim ((j : ℝ) - i)) :
    NearTime (edge i) (edge j) := by
  simpa only [NearTime, sub_add_cancel] using
    ((shift_gap h d).trans h.ok.one_strict_L.bound).add (d.mul_left span_same.1)

omit [Device] [DeviceOK] [Scale] in
lemma succ_limited (i : Hy ℤ) : Lim ((↑(i + 1) : ℝ) - i) := by
  simp only [Int.cast_add, Int.cast_one, add_sub_cancel_left]
  exact .rfl

omit [Device] [DeviceOK] [Scale] in
lemma prev_limited (i : Hy ℤ) : Lim ((↑(i - 1) : ℝ) - i) := by
  simp only [Int.cast_sub, Int.cast_one, sub_sub_cancel_left]
  exact (Std.const _).level_bound

lemma succ_alive (h : AliveStack i) : AliveStack (i+1) :=
  shift_alive h (succ_limited i)

lemma prev_alive (h : AliveStack i) : AliveStack (i-1) :=
  shift_alive h (prev_limited i)

lemma succ_gap (h : AliveStack i) : Lim (edge (i+1) - edge i - stackSpan) := by
  simpa only [Int.cast_add, Int.cast_one, add_sub_cancel_left, one_mul] using
    shift_gap h (succ_limited i)

omit [Device] [DeviceOK] [Scale] in
lemma dest_limited (i : Hy ℤ) : Lim ((dest i : ℝ) - i) := by
  simp only [dest, Int.cast_add, add_sub_cancel_left, Int.cast_natCast]
  exact (show Std YY (m : Hy ℝ) by upar).level_bound

lemma src_alive (h : AliveStack i) : AliveStack (src i) := by
  apply shift_alive h
  simp only [src, Int.cast_sub, Int.cast_natCast, sub_sub_cancel_left]
  exact (show Std YY (-(m : ℝ)) by upar).level_bound

lemma dest_alive (h : AliveStack i) : AliveStack (dest i) :=
  shift_alive h (dest_limited i)

/-! ## Write, check and ear times -/

lemma write_gap (h : AliveStack i) : Lim (start i - edge i - stackSpan / 3) := by
  refine Budget.Bound.trans (.of_ev_eq (.of_forall ?_))
    ((Std.const (3:ℝ)⁻¹).level_bound.mul_left (h.stack_time (by upar)))
  intro
  simp only [start, edge, Calendar.time, Calendar.write, stackSpan, Calendar.stackCycles,
    Calendar.stackAtoms]
  push_cast
  rarith

lemma check_gap (h : AliveStack i) : Lim (stop i - edge i - stackSpan / 2) := by
  refine Budget.Bound.trans (.of_ev_eq (.of_forall ?_))
    ((Std.const (2:ℝ)⁻¹).level_bound.mul_left (h.stack_time (by upar)))
  intro
  simp only [stop, edge, Calendar.time, Calendar.check, stackSpan, Calendar.stackCycles,
    Calendar.stackAtoms]
  push_cast
  rarith

lemma write_window (h : AliveStack i) :
    Ev (0.32 * stackSpan ≤ start i - edge i ∧ start i - edge i ≤ 0.34 * stackSpan) := by
  upar [slack (tiny_span h.ok (write_gap h)) (span_pos h.ok) 0.001]

lemma check_window (h : AliveStack i) :
    Ev (0.49 * stackSpan ≤ stop i - edge i ∧ stop i - edge i ≤ 0.51 * stackSpan) := by
  upar [slack (tiny_span h.ok (check_gap h)) (span_pos h.ok) 0.01]

lemma flight_gap (h : AliveStack i) :
    Lim (origin i - start i - (1 - δ) * Splan * L) := by
  refine Budget.Bound.trans (.of_ev_eq ?_)
    ((shift_gap h (dest_limited i)).sub (write_gap h))
  simp only [origin, dest, Int.cast_add, Int.cast_natCast, add_sub_cancel_left, stackSpan]
  upar

lemma long_check (h : AliveStack i) :
    Ev (100000 * (A : ℝ) * L ≤ stop i - start i) := by
  have e : Ev (100000 * (A : ℝ) * L ≤ 0.1 * stackSpan) := by
    unfold stackSpan
    upar [h.ok.L_pos]
  upar [e, write_window h, check_window h]

omit [Device] [DeviceOK] in
lemma near_of_span {s t : Hy ℝ} (e : Ev (-stackSpan ≤ t-s ∧ t-s ≤ stackSpan)) :
    NearTime s t :=
  Budget.Bound.trans
    (.of_abs_le (e.mono fun e => (abs_le.mpr e).trans (le_abs_self _))) span_same.1

lemma start_near (h : AliveStack i) : NearTime (edge i) (start i) := by
  apply near_of_span
  upar [write_window h]

lemma stop_near (h : AliveStack i) : NearTime (start i) (stop i) := by
  apply near_of_span
  upar [write_window h, check_window h]

lemma origin_near (h : AliveStack i) : NearTime (start i) (origin i) :=
  (start_near h).symm.trans (shift_near h (dest_limited i))

lemma start_alive (h : AliveStack i) : Alive (start i) := time_alive.mpr h.write
lemma stop_alive (h : AliveStack i) : Alive (stop i) := time_alive.mpr h.check

omit [Device] [DeviceOK] [Scale] in
lemma offset_limited (i : Hy ℤ) (hl : Ev (l ∈ active)) :
    Lim ((↑(i - l.offset) : ℝ) - i) := by
  simp only [Int.cast_sub, Int.cast_natCast, sub_sub_cancel_left]
  exact ((std_lane hl).map fun l => -(l.offset : ℝ)).level_bound

lemma sense_gap (h : AliveStack i) (hl : Ev (l ∈ active)) :
    Lim (cal.time (cal.sense i l) - edge (i - l.offset)) := by
  have h₀ := offset_limited i hl
  refine Budget.Bound.trans (.of_ev_eq (.of_forall ?_))
    ((h₀.mul_left (h.stack_time (by upar))).sub (shift_gap h h₀))
  intro
  simp only [edge, Calendar.time, Calendar.sense, Calendar.write, Lane.delay, stackSpan,
    Calendar.stackCycles, Calendar.stackAtoms]
  push_cast
  rarith

lemma ear_gap (h : AliveStack i) (hl : Ev (l ∈ active)) :
    Lim (edge (i - l.offset) - ear i l - D0 * (m : ℝ) * stackSpan) := by
  have sd : Std YY (D0 * (m : ℝ)) := by upar
  refine Budget.Bound.trans (.of_ev_eq (.of_forall ?_))
    (((sd.level_bound.mul_left (h.stack_time (by upar)))).sub (sense_gap h hl))
  intro
  simp only [ear, Calendar.time, readBeg, stackSpan]
  push_cast
  rarith

lemma ear_near (h : AliveStack i) (hl : Ev (l ∈ active)) :
    NearTime (start i) (ear i l) := by
  apply NearTime.symm
  refine Budget.Bound.trans (.of_ev_eq (.of_forall ?_))
    ((Job.duration (k := i) (l := l) ⟨h, hl⟩).1.mul_right
      std_cal_P.level_bound)
  intro
  exact (sub_mul ..).symm

omit [Device] [DeviceOK] [Scale] in
lemma sandwich {B : Budget} {x y z d : Hy ℝ} (hx : x ≲[B] d) (hz : z ≲[B] d)
    (e : Ev (x ≤ y ∧ y ≤ z)) : y ≲[B] d := by
  ugrow [hx, hz, e]

omit [Device] [DeviceOK] in
lemma band_near (ok : Scale.Ok) {s v t : Hy ℝ} (hx : NearTime u s)
    (hz : NearTime u v) (e : Ev (t ∈ Set.Icc (s - 10 * √L) (v + 10 * √L))) :
    NearTime u t := by
  have hm : 10 * √L ≲[level YY] L := by ugrow [ok.one_strict_L]
  unfold NearTime at *
  refine sandwich (hx.sub hm) (hz.add hm) ?_
  exact e.mono fun ⟨a,b⟩ => ⟨by rarith [a], by rarith [b]⟩

lemma dates (h : AliveStack i) : Dates i where
  src_alive := src_alive h
  dest_alive := dest_alive h
  start_alive := start_alive h
  stop_alive := stop_alive h
  edge_alive := edge_alive h
  start_near := start_near h
  origin_near := origin_near h
  stop_near := stop_near h
  write_lag := write_gap h
  check_lag := check_gap h
  flight := flight_gap h
  long := long_check h
  short _ := band_near h.ok (.refl _) (stop_near h)
  ear_near := ear_near h
  wide hl _ := band_near h.ok (ear_near h hl) (stop_near h)
  sense := sense_gap h

/-! ## Fringes -/

omit [Device] [DeviceOK] [Scale] in
private lemma round_sqrt (n : ℕ) :
    (↑(n.sqrt / 2) : ℝ)^2 ≤ n ∧ (n : ℝ) < (2 * ↑(n.sqrt / 2) + 2 : ℝ)^2 := by
  constructor
  · exact_mod_cast (Nat.pow_le_pow_left (Nat.div_le_self _ _) 2).trans (Nat.sqrt_le' n)
  · exact_mod_cast (Nat.lt_succ_sqrt' n).trans_le
      (Nat.pow_le_pow_left (show n.sqrt.succ ≤ 2 * (n.sqrt / 2) + 2 by omega) _)

lemma fringes_same (h : AliveStack i) :
    ↑(fringes i) ≐[level YY] √L := by
  have e : Ev ((↑(fringes i) : ℝ)^2 ≤ cal.stackCycles (cal.yearOfStack i) ∧
      ↑(cal.stackCycles (cal.yearOfStack i)) < (2 * ↑(fringes i) + 2 : ℝ)^2) :=
    .of_forall (round_sqrt _)
  ugrow [h.same_stackCycles, h.ok.one_strict_L, h.ok.L_pos, e]

lemma left_same (h : AliveStack i) :
    edge i - cal.time (lo i) ≐[level YY] √L := by
  simp only [edge, lo, Calendar.time, Int.cast_sub, Int.cast_natCast,
    sub_mul, sub_sub_cancel]
  ugrow [fringes_same (prev_alive h),
    same_left std_cal_P (.of_forall cal.P_pos) 1]

lemma right_same (h : AliveStack i) :
    cal.time (hi i) - edge i ≐[level YY] √L := by
  simp only [edge, hi, Calendar.time, Int.cast_add, Int.cast_natCast,
    add_mul, add_sub_cancel_left]
  ugrow [fringes_same h, same_left std_cal_P (.of_forall cal.P_pos) 1]

lemma left_tiny (h : AliveStack i) :
    edge i - cal.time (lo i) ≺[level YY] stackSpan :=
  fun g => sqrt_tiny_span h.ok (g.trans (left_same h).1)

lemma right_tiny (h : AliveStack i) :
    cal.time (hi i) - edge i ≺[level YY] stackSpan :=
  fun g => sqrt_tiny_span h.ok (g.trans (right_same h).1)

omit [Device] [DeviceOK] in
private lemma plunge (ok : Scale.Ok) {x y : Hy ℝ}
    (hx : Lim x) (hy : y ≐[level YY] √L) (py : Ev (0 ≤ y)) :
    Ev (x < y) := by
  unfold Lim at *
  ugrow [ok.one_strict_L, ok.L_pos, hx, hy, py]

lemma in_overlap (h : AliveStack i) (e : Lim (cal.time p - edge i)) :
    Ev (lo i ≤ p ∧ p < hi i) := by
  have hr := plunge h.ok e (right_same h)
    (.of_forall (sub_nonneg.mpr (cal.time_strictMono.monotone (le_hi i))))
  have hl := plunge h.ok e.neg (left_same h)
    (.of_forall (sub_nonneg.mpr (cal.time_strictMono.monotone (lo_le i))))
  filter_upwards [hr, hl] with _ hr hl
  rw [neg_sub, sub_lt_sub_iff_left] at hl
  rw [sub_lt_sub_iff_right] at hr
  exact ⟨(cal.time_strictMono.lt_iff_lt.mp hl).le, cal.time_strictMono.lt_iff_lt.mp hr⟩

lemma of_overlap (h : AliveStack i) (e : Ev (lo i ≤ p ∧ p < hi i)) :
    cal.time p - edge i ≲[level YY] √L := by
  refine sandwich (left_same h).1.neg (right_same h).1 ?_
  filter_upwards [e] with _ ⟨a,b⟩
  simpa using And.intro (cal.time_strictMono.monotone a) (cal.time_strictMono b).le

lemma pages_bounds (h : AliveStack i) :
    Ev (edge i - cal.time (lo i) ≤ 2 * stackSpan ∧
      cal.time (hi (i+1)) - edge i ≤ 2 * stackSpan) := by
  have p := span_pos h.ok
  upar [slack (left_tiny h) p 1, slack (right_tiny (succ_alive h)) p 0.5,
    slack (tiny_span h.ok (succ_gap h)) p 0.5]

lemma pages_lag (h : AliveStack i) (e : Ev (p ∈ pages i)) :
    Ev (|cal.time p - edge i| ≤ 2 * stackSpan) := by
  filter_upwards [pages_bounds h, e] with _ ⟨a,b⟩ e
  obtain ⟨l,r⟩ := mem_pages.mp e
  exact abs_sub_le_iff.mpr
    ⟨(sub_le_sub_right (cal.time_strictMono r).le _).trans b,
      (sub_le_sub_left (cal.time_strictMono.monotone l) _).trans a⟩

lemma pages_near (h : AliveStack i) (e : Ev (p ∈ pages i)) :
    NearTime (edge i) (cal.time p) :=
  Budget.Bound.trans (.of_abs_le ((pages_lag h e).mono fun a => a.trans (le_abs_self _)))
    ((Std.const _).level_bound.mul_left span_same.1)

lemma pages_alive (h : AliveStack i) (e : Ev (p ∈ pages i)) :
    AliveCycle p :=
  time_alive.mp ((pages_near h e).alive (edge_alive h))

omit [DeviceOK] [Scale] in
lemma card_pages_time [UIdx] (i : ℤ) :
    cal.P * (pages i).card = cal.time (hi (i+1)) - cal.time (lo i) := by
  have e : 0 ≤ hi (i+1) - lo i :=
    sub_nonneg.mpr ((lo_hi _).trans ((hi_lo i).trans (lo_hi _)))
  rw [pages, Int.card_Ico, ← Int.cast_natCast, Int.toNat_of_nonneg e,
    Int.cast_sub, mul_comm, sub_mul]
  rfl

lemma pages_card (h : AliveStack i) : ↑(pages i).card ≲[sub] 1 := by
  have ht : cal.P * (pages i).card ≲[level YY] 4 * stackSpan := by
    refine .of_le (.of_forall (mul_nonneg cal.P_pos.le (Nat.cast_nonneg _))) ?_
    filter_upwards [pages_bounds h] with _ ⟨a,b⟩
    rw [card_pages_time]
    rarith [a,b]
  have hs := same_left std_cal_P (.of_forall cal.P_pos) ↑(pages i).card
  exact ((hs.2.trans (ht.trans ((Std.const _).level_bound.mul_left span_same.1))).mono
    level_le_sub).trans h.ok.L_sub.1

lemma span (h : AliveStack i) : Span i where
  pages_alive := pages_alive h
  pages_near := pages_near h
  pages_lag := pages_lag h
  card := pages_card h

lemma host_near (h : AliveCycle p) :
    NearTime (cal.time p) (edge (cal.stackOfCycle p)) := by
  apply NearTime.symm
  simp only [NearTime, edge, Calendar.time, ← sub_mul]
  exact h.stack_lag.mul_right std_cal_P.level_bound

omit [DeviceOK] [Scale] in
lemma trio_lim (e : Ev (i ∈ trio p)) :
    Lim ((i : ℝ) - cal.stackOfCycle p) := by
  refine .of_abs_le ?_
  filter_upwards [e] with _ e
  rw [abs_one]
  have := Finset.mem_Icc.mp e
  have h : |i - cal.stackOfCycle p| ≤ 1 := by rw [abs_le]; omega
  exact_mod_cast h

lemma trio_alive (h : AliveCycle p) (e : Ev (i ∈ trio p)) :
    AliveStack i :=
  shift_alive h.stack (trio_lim e)

lemma trio_near (h : AliveCycle p) (e : Ev (i ∈ trio p)) :
    NearTime (cal.time p) (edge i) :=
  (host_near h).trans (shift_near h.stack (trio_lim e))

/-! ## Plates -/

omit [DeviceOK] [Scale] in
lemma start_label [UIdx] (i : ℤ) :
    focus (start i) = cal.labelStack i := by
  simp only [focus, start, Calendar.cycle_time, Calendar.label,
    Calendar.macroOfCycle, Calendar.stackOfCycle_write]
  rfl

lemma focus_alive (h : Alive u) : AlivePlate (focus u) :=
  AliveCycle.plate h.year

lemma focus_adj {t : Hy ℝ} (h : Alive u) (e : NearTime u t) :
    Ev (cal.Adj (focus u) (focus t)) :=
  h.year.adj_time (e.moderate h.ok)

omit [Scale] in
theorem makeDatesOk : DatesOk where
  dates := dates
  span := span
  trio h _ e := ⟨trio_alive h e, trio_near h e⟩
  start_label := .of_forall start_label
  focus_alive := focus_alive
  focus_adj := focus_adj

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Low.Control.makeDatesOk

end

/-! ## Cost stamps

Express durations in longitudinal units at plate `z`, divided by
log inverse wavelength. Exponential costs can now work directly
with these stamps, even for a schedule using absolute (and
possibly extremely large) dates.
-/

variable [Scale]

section

variable (ok : Scale.Ok) {x y : Hy ℝ}
include ok

lemma rpow_subpow (h : y - x ≺[level YY] 1) :
    hh ^ x ≲[sub] hh ^ y := by
  rw [ok.bound_iff]
  intro ε s p
  filter_upwards [strict_level_iff.mp h ε s p, ok.pos, ok.lt_one] with _ e p ht
  rw [abs_of_pos (Real.rpow_pos_of_pos p x)]
  refine Real.rpow_le_rpow_of_exponent_ge p ht.le ?_
  rw [abs_one, mul_one, abs_lt] at e
  exact sub_le_comm.mp e.2.le

lemma rpow_unit (h : x ≺[level YY] 1) : hh ^ x ≐[sub] 1 := by
  have e : hh ^ x ≐[sub] hh ^ (0:ℝ) :=
    ⟨rpow_subpow ok (by ugrow [h]), rpow_subpow ok (by ugrow [h])⟩
  simpa only [Real.rpow_zero] using e

lemma rpow_mod_iff : hh ^ x ≲[powb] 1 ↔ ∃ a : Hy ℝ, Std YY a ∧ Ev (a ≤ x) := by
  rw [ok.powb_iff]
  refine exists_congr fun a => and_congr_right fun _ => ev_iff.mp ?_
  filter_upwards [ok.pos, ok.lt_one] with _ p q
  rw [abs_of_pos (Real.rpow_pos_of_pos p x)]
  exact ⟨fun h => le_of_not_gt (fun n =>
    h.not_gt (Real.rpow_lt_rpow_of_exponent_gt p q n)),
    Real.rpow_le_rpow_of_exponent_ge p q.le⟩

lemma rpow_same_iff : hh ^ x ≐[powb] 1 ↔ Lim x := by
  constructor
  · rintro ⟨h,g⟩
    obtain ⟨a, sa, ha⟩ := (rpow_mod_iff ok).mp h
    have e : hh ^ (-x) ≲[powb] 1 := by ugrow [g, ok.pos]
    obtain ⟨b, sb, hb⟩ := (rpow_mod_iff ok).mp e
    exact sandwich sa.level_bound sb.level_bound.neg (ev_and.mpr ⟨ha, by upar [hb]⟩)
  · rintro h
    obtain ⟨a,s,-,ha⟩ := bound_level_iff.mp h
    simp only [abs_one, mul_one, abs_le] at ha
    exact ⟨(rpow_mod_iff ok).mpr ⟨-a, s.map _, ha.mono And.left⟩,
      (ok.powb_rpow s).2.trans ((ok.rpow_le (ha.mono And.right)).mono sub_le_powb)⟩

end

variable [Playback] {z : Hy Plate} {s u d : Hy ℝ}

/-- Longitudinal cost stamp. -/
@[expose] def stamp : Hy (Plate → ℝ → ℝ) :=
  fun z t => t * ((rates z).κ / L)

lemma stamp_sub [UIdx] (z : Plate) (s t : ℝ) :
    stamp z (s - t) = stamp z s - stamp z t :=
  sub_mul ..

lemma stamp_mul [UIdx] (z : Plate) (a t : ℝ) :
    stamp z (a*t) = a * stamp z t :=
  mul_assoc ..

lemma stamp_L (ok : Scale.Ok) (z : Hy Plate) : Ev (stamp z L = (rates z).κ) := by
  filter_upwards [ok.L_pos] with _ p
  exact mul_div_cancel₀ _ p.ne'

lemma stamp_scale (ok : Scale.Ok) (z : Hy Plate) (r d : Hy ℝ) :
    Ev (Real.exp (r * (rates z).κ * d) = hh ^ (-(r * stamp z d))) := by
  filter_upwards [ok.L_pos, ok.pos] with _ p h
  rw [Real.rpow_def_of_pos h, mul_neg, ← neg_mul, ← Real.log_inv]
  change _ = Real.exp (L * (r * (d * _)))
  rw [mul_left_comm L, mul_left_comm L, mul_div_cancel₀ _ p.ne',
    mul_comm d, ← mul_assoc]

lemma stamp_exp (ok : Scale.Ok) (z : Hy Plate) (d : Hy ℝ) :
    Ev (Real.exp (d * (rates z).κ) = hh ^ (-stamp z d)) := by
  filter_upwards [stamp_scale ok z 1 d] with _ e
  rw [one_mul, one_mul] at e
  rwa [mul_comm]

lemma pitch_of_stamp (ok : Scale.Ok) {a b : Hy ℝ}
    (e : Ev (a ≤ stamp z d ∧ stamp z d ≤ b))
    (sa : Std YY a := by upar) (sb : Std YY b := by upar) :
    PitchWindow a b z d := by
  have hl := sandwich sa.level_bound sb.level_bound e
  obtain ⟨r, sr, hr⟩ := ok.exists_exponent ((rpow_same_iff ok).mpr hl.neg)
  have ha := (ok.rpow_le_rpow (sa.map (-·)) sr).mp
    ((ok.rpow_le (e.mono fun e => neg_le_neg e.1)).trans hr.1)
  have hb := (ok.rpow_le_rpow sr (sb.map (-·))).mp
    (hr.2.trans (ok.rpow_le (e.mono fun e => neg_le_neg e.2)))
  refine ⟨-r, sr.map _, ?_, ?_⟩
  · change Ev (_ ≤ _ ∧ _ ≤ _)
    upar [ha,hb]
  · simp only [neg_neg]
    ugrow [stamp_exp ok z d, hr]

variable [Device] [RatesOk] (hz : AlivePlate z)

section
include hz

lemma pace_pos : Ev (0 < (rates z).κ) :=
  (RatesOk.valid hz).mono (·.κ_pos)

lemma stamp_strictMono : Ev (StrictMono (stamp z)) :=
  filter_all _ => fun _ _ h => mul_lt_mul_of_pos_right h (div_pos ¡(pace_pos hz) ¡hz.ok.L_pos)

lemma stamp_le (e : Ev (s ≤ u)) : Ev (stamp z s ≤ stamp z u) :=
  filter_all _ => (¡(stamp_strictMono hz)).monotone ¡e

lemma pace_window : Ev (
    ((S : ℝ) + 10)⁻¹ ≤ (rates z).κ ∧ (rates z).κ ≤ ((S : ℝ) - 10)⁻¹) := by
  have q : Ev (0 < (S : ℝ) - 10) := by upar
  filter_upwards [pace_pos hz, RatesOk.speed hz, q] with _ p g q
  rw [abs_le] at g
  exact ⟨(inv_le_comm₀ (by rarith [q]) p).mpr (by rarith [g.2]),
    (le_inv_comm₀ p q).mpr (by rarith [g.1])⟩

lemma pace_same : (rates z).κ ≐[level YY] 1 := by
  have ha := same_left (x := ((S : ℝ) + 10)⁻¹) (by upar) (by upar) 1
  have hb : Lim (((S : ℝ) - 10)⁻¹) := Std.level_bound (by upar)
  unfold Lim at *
  ugrow [ha,hb, pace_window hz, show Ev (0 < ((S : ℝ)+10)⁻¹) by upar]

lemma stamp_lim : Lim (stamp z d) ↔ d ≲[level YY] L := by
  unfold Lim stamp
  constructor <;> intro h <;> ugrow [h, pace_same hz, hz.ok.L_pos]

lemma stamp_near : NearTime s u ↔ Lim (stamp z u - stamp z s) := by
  simp only [NearTime, ← stamp_sub, stamp_lim hz]

lemma stamp_tiny (h : d ≺[level YY] stackSpan) :
    stamp z d ≺[level YY] 1 := by
  unfold stamp
  ugrow [h, span_same, pace_same hz, hz.ok.L_pos]

lemma flight_limited (h : Lim d) :
    Real.exp (d * (rates z).κ) ≐[sub] 1 := by
  have h := stamp_tiny hz (tiny_span hz.ok h)
  have g := rpow_unit hz.ok (x := -stamp z d) (by ugrow [h])
  ugrow [stamp_exp hz.ok z d, g]

lemma flight_near :
    Real.exp ((u-s) * (rates z).κ) ≐[powb] 1 ↔ NearTime s u := by
  rw [show NearTime s u ↔ Lim (-(stamp z (u-s))) by
        simp only [stamp_near hz, stamp_sub]
        unfold Lim
        constructor <;> intro h <;> ugrow [h],
      ← rpow_same_iff hz.ok]
  constructor <;> intro h <;> ugrow [h, stamp_exp hz.ok z (u-s)]

end

/-! ## Coarse schedule in stamps

One stack tick is approximately `stackUnit`, and `smudge` is
a much smaller allowance for limited errors, fringes and other
short times.
-/

@[expose, upar_def] def stackUnit : Hy ℝ := (m : ℝ)⁻¹
@[expose, upar_def] def smudge : Hy ℝ := (giant 1400 : ℝ)⁻¹

section
include hz

lemma stamp_span : Ev (0.999 * stackUnit ≤ stamp z stackSpan ∧
    stamp z stackSpan ≤ 1.001 * stackUnit) := by
  have e : Ev (stamp z stackSpan = w * Splan * (rates z).κ) :=
    filter_all _ => (stamp_mul ..).trans (congrArg _ ¡(stamp_L hz.ok z))
  upar [e, pace_window hz]

lemma stamp_smudge (h : d ≺[level YY] stackSpan) :
    Ev (-smudge ≤ stamp z d ∧ stamp z d ≤ smudge) := by
  upar [slack (stamp_tiny hz h) (.of_forall one_pos) smudge]

lemma stamp_small (h : Lim d) :
    Ev (-smudge ≤ stamp z d ∧ stamp z d ≤ smudge) :=
  stamp_smudge hz (tiny_span hz.ok h)

lemma stamp_short (h : Ev (|d| ≤ 3 * stackSpan)) :
    Ev (-3.1 * stackUnit ≤ stamp z d ∧ stamp z d ≤ 3.1 * stackUnit) := by
  have e : Ev (-3 * stackSpan ≤ d ∧ d ≤ 3 * stackSpan) := by
    simpa only [abs_le, neg_mul] using h
  have l := stamp_le hz (e.mono And.left)
  have r := stamp_le hz (e.mono And.right)
  simp only [stamp_mul] at l r
  upar [l, r, stamp_span hz]

lemma pitch_short (h : Ev (|d| ≤ 3 * stackSpan)) :
    PitchWindow (-(4*w)) (4*w) z d := by
  apply pitch_of_stamp hz.ok
  upar [stamp_short hz h]

lemma stamp_band {v : Hy ℝ} (e : Ev (v ∈ Set.Icc (s - 10 * √L) (u + 10 * √L))) :
    Ev (stamp z s - smudge ≤ stamp z v ∧ stamp z v ≤ stamp z u + smudge) := by
  have h := sqrt_tiny_span hz.ok
  have e₁ : Ev (s - v ≤ 10 * √L) := e.mono fun h => sub_le_comm.mp h.1
  have e₂ : Ev (v - u ≤ 10 * √L) := e.mono fun h => sub_le_iff_le_add'.mpr h.2
  have l := stamp_le hz e₁
  have r := stamp_le hz e₂
  simp only [stamp_sub] at l r
  upar [l, r, stamp_smudge hz (d := 10 * √L) (by ugrow [h])]

variable {i j p : Hy ℤ} {l : Hy Lane}

lemma stamp_edge_le (e : Ev (i ≤ j)) :
    Ev (stamp z (edge i) ≤ stamp z (edge j)) :=
  stamp_le hz (e.mono fun h => edge_strictMono.monotone h)

variable [DeviceOK]

lemma stamp_succ (h : AliveStack i) :
    Ev (0.99 * stackUnit ≤ stamp z (edge (i+1)) - stamp z (edge i) ∧
      stamp z (edge (i+1)) - stamp z (edge i) ≤ 1.01 * stackUnit) := by
  have e := stamp_small hz (succ_gap h)
  simp only [stamp_sub] at e
  upar [e, stamp_span hz]

lemma stamp_gap (h : AliveStack i) (e : Ev (i < j)) :
    Ev (0.99 * stackUnit ≤ stamp z (edge j) - stamp z (edge i)) := by
  upar [stamp_succ hz h, stamp_edge_le hz (e.mono fun h => Int.add_one_le_iff.mpr h)]

lemma stamp_write (h : AliveStack i) :
    Ev (0.32 * stackUnit ≤ stamp z (start i) - stamp z (edge i) ∧
      stamp z (start i) - stamp z (edge i) ≤ 0.34 * stackUnit) := by
  have e := stamp_small hz (write_gap h)
  simp only [div_eq_inv_mul, stamp_sub, stamp_mul] at e
  upar [e, stamp_span hz]

lemma stamp_check (h : AliveStack i) :
    Ev (0.49 * stackUnit ≤ stamp z (stop i) - stamp z (edge i) ∧
      stamp z (stop i) - stamp z (edge i) ≤ 0.51 * stackUnit) := by
  have e := stamp_small hz (check_gap h)
  simp only [div_eq_inv_mul, stamp_sub, stamp_mul] at e
  upar [e, stamp_span hz]

lemma stamp_ear (h : AliveStack i) (hl : Ev (l ∈ active)) :
    Ev (stamp z (edge (i - l.offset)) - stamp z (ear i l) ≤ 2 * (D0 : ℝ)) := by
  have e := stamp_small hz (ear_gap h hl)
  simp only [stamp_sub, stamp_mul] at e
  upar [e, stamp_span hz]

lemma stamp_flight (h : AliveStack i) :
    Ev (1 - 1.01 * δ ≤ stamp z (origin i) - stamp z (start i) ∧
      stamp z (origin i) - stamp z (start i) ≤ 1 - 0.99 * δ) := by
  have e := stamp_small hz (flight_gap h)
  have g : Ev (stamp z ((1 - δ) * Splan * L) = (1 - δ) * Splan * (rates z).κ) :=
    filter_all _ => (stamp_mul ..).trans (congrArg _ ¡(stamp_L hz.ok z))
  simp only [stamp_sub] at e
  upar [e, g, pace_window hz]

lemma stamp_dwell (h : AliveStack i) (e : Ev (u ∈ shortBand i)) :
    Ev (stamp z (edge i) ≤ stamp z u ∧
      stamp z u ≤ stamp z (edge i) + 0.52 * stackUnit) := by
  upar [stamp_band hz e, stamp_write hz h, stamp_check hz h]

lemma stamp_read (h : AliveStack i) (hl : Ev (l ∈ active)) (e : Ev (u ∈ earBand i l)) :
    Ev (stamp z (edge (i - l.offset)) - 3 * (D0 : ℝ) ≤ stamp z u ∧
      stamp z u ≤ stamp z (edge i) + 0.52 * stackUnit) := by
  upar [stamp_band hz e, stamp_ear hz h hl, stamp_check hz h]

lemma stamp_after_lo (h : AliveStack i) (e : Ev (lo i ≤ p)) :
    Ev (stamp z (edge i) - smudge ≤ stamp z (cal.time p)) := by
  have g := stamp_smudge hz (left_tiny h)
  simp only [stamp_sub] at g
  upar [g, stamp_le hz (e.mono fun h => cal.time_strictMono.monotone h)]

lemma stamp_before_hi (h : AliveStack i) (e : Ev (p < hi i)) :
    Ev (stamp z (cal.time p) ≤ stamp z (edge i) + smudge) := by
  have g := stamp_smudge hz (right_tiny h)
  simp only [stamp_sub] at g
  upar [g, stamp_le hz (e.mono fun h => (cal.time_strictMono h).le)]

omit [DeviceOK] in
lemma stamp_after_hi (e : Ev (hi i ≤ p)) :
    Ev (stamp z (edge i) ≤ stamp z (cal.time p)) :=
  stamp_le hz (e.mono fun h => cal.time_strictMono.monotone ((le_hi i).trans h))

lemma stamp_pages (h : AliveStack i) (e : Ev (p ∈ pages i)) :
    Ev (stamp z (edge i) - smudge ≤ stamp z (cal.time p) ∧
      stamp z (cal.time p) ≤ stamp z (edge (i+1)) + smudge) :=
  ev_and.mpr ⟨stamp_after_lo hz h (e.mono fun h => (mem_pages.mp h).1),
    stamp_before_hi hz (succ_alive h) (e.mono fun h => (mem_pages.mp h).2)⟩

lemma stamp_dwell_pitch (h : AliveStack i) (e : Ev (u ∈ shortBand i)) :
    Ev (1 - 1.02 * δ ≤ stamp z (origin i) - stamp z u ∧
      stamp z (origin i) - stamp z u ≤ 1 - 0.98 * δ) := by
  upar [stamp_dwell hz h e, stamp_write hz h, stamp_flight hz h]

lemma pitch_dwell (h : AliveStack i) (e : Ev (u ∈ shortBand i)) :
    PitchWindow (1 - 1.03 * δ) (1 - 0.97 * δ) z (origin i - u) := by
  apply pitch_of_stamp hz.ok
  simp only [stamp_sub]
  upar [stamp_dwell_pitch hz h e]

lemma pitch_page (h : AliveStack i) (ep : Ev (p ∈ pages (dest i))) (e : Ev (u ∈ shortBand i)) :
    PitchWindow (1 - 1.03 * δ) (1 - 0.97 * δ) z (cal.time p - u) := by
  apply pitch_of_stamp hz.ok
  have g := stamp_dwell_pitch hz h e
  simp only [origin] at g
  simp only [stamp_sub]
  upar [g, stamp_pages hz (dest_alive h) ep, stamp_succ hz (dest_alive h)]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Low.Control
