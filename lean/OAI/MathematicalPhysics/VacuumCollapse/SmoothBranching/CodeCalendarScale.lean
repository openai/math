module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CodeCalendarParam
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPUScale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetPow

/-!
# Scale estimates on the calendar

`AliveYear` links the local scale to a year. Lifetimes include:

* any run of standardly many years (at level YY);
* time windows of polynomial size in inverse wavelength; more
  precisely they can visit only a plate or two adjacent plates.

See Vb2, Vc.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra Filter
open Ultra.Budget
open Param Cal

/-! ## Late year growth -/

namespace Param.LateYear

variable {y : Hy ℕ} (h : LateYear y)
include h

lemma near_ticket : NearAt TicketLvl atTop y := by
  intro p hp he
  have hs : Std TicketLvl (fun n => ∀ m ≥ n, p m) := by ustd [hp]
  obtain ⟨n, hn, en⟩ := hs.ev_exists.mp (he.mono eventually_atTop.mp)
  filter_upwards [en, h.gt hn] with i e gt using e y gt.le

lemma near : NearAt YY atTop y :=
  fun p hp => h.near_ticket p (hp.mono YY_le_TicketLvl)

lemma huge_of_tendsto {f : Hy (ℕ → ℝ)} (hf : Std YY f)
    (ht : Ev (Tendsto f atTop atTop)) : Huge TicketLvl (f y) := by
  intro x hx
  exact h.near_ticket (fun n => x < f n) (by ustd [hx, hf.mono YY_le_TicketLvl])
    (ht.mono fun ht => ht.eventually (eventually_gt_atTop x))

variable [Device] [DeviceOK]

lemma huge_base : Huge TicketLvl ↑(cal.base y) :=
  h.huge_of_tendsto (f := fun n => ↑(cal.base n))
    (by ustd [std_cal_base]) (.of_forall (by intro; exact cal.tendsto_cast_base))

lemma huge_level : Huge TicketLvl ↑(cal.level y) :=
  h.huge_of_tendsto (f := fun n => ↑(cal.level n)) (by ustd [std_cal_level])
    (.of_forall (by intro; exact tendsto_natCast_atTop_atTop.comp cal.tendsto_level))

lemma huge_H : Huge TicketLvl (cal.H y) :=
  h.huge_of_tendsto std_cal_H (.of_forall (by intro; exact cal.tendsto_H))

lemma tiny_h : Huge TicketLvl (cal.h y)⁻¹ := by
  simpa only [Calendar.h, inv_inv] using h.huge_H

lemma huge_L : Huge TicketLvl (cal.L y) := h.huge_H.log

end Param.LateYear

/-! ## Model at a year -/

namespace CPU

variable [Device]

def AliveYear [Scale] (y : Hy ℕ) : Prop :=
  Scale.Ok ∧ LateYear y ∧ hh ≐[level YY] cal.h y

variable {y : Hy ℕ}

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.LateYear.alive [DeviceOK] (h : LateYear y) :
    @AliveYear _ ⟨cal.h y⟩ y :=
  ⟨h.tiny_h.of_level YY_le_TicketLvl, h, .rfl, .rfl⟩

namespace AliveYear

variable [Scale] (h : AliveYear y)

include h

lemma ok : Scale.Ok := h.1

lemma late : LateYear y := h.2.1

lemma pos : Ev (0 < y) := h.late.pos

lemma same : cal.h y ≐[level YY] hh := ⟨h.2.2.2, h.2.2.1⟩

lemma same_rpow {a : Hy ℝ} (ha : Std YY a) :
    cal.h y ^ a ≐[level YY] hh ^ a :=
  h.same.rpow (Budget.level_powers _) ha (.of_forall (cal.h_pos y)) h.ok.pos

lemma same_H : cal.H y ≐[level YY] hh⁻¹ := by
  simpa only [Real.rpow_neg_one, Calendar.h, inv_inv] using h.same_rpow (.const (-1))

lemma powb_eq : powb = Budget.poly YY (cal.H y) :=
  (h.ok.huge.scale_eq_of_same (.of_forall (cal.H_pos y))
    ⟨h.same_H.1.mono level_le_sub, h.same_H.2.mono level_le_sub⟩).2.1.symm

lemma sub_eq : CPU.sub = Budget.subpow YY (cal.H y) :=
  (h.ok.huge.scale_eq_of_same (.of_forall (cal.H_pos y))
    ⟨h.same_H.1.mono level_le_sub, h.same_H.2.mono level_le_sub⟩).2.2.symm

lemma huge_ticket [DeviceOK] : Huge TicketLvl hh⁻¹ :=
  h.late.huge_H.of_le_level (h.same_H.1.mono (level_mono YY_le_TicketLvl)) h.ok.huge.pos

lemma ticket_le_sub [DeviceOK] : level TicketLvl ≤ CPU.sub :=
  (level_le_subpow _ _).trans (h.huge_ticket.subpow_anti YY_le_TicketLvl)

/-! ## Year shifts -/

variable {z : Hy ℕ}

lemma congr (e : Ev (y = z)) : AliveYear z :=
  ⟨h.ok, h.late.mono (e.mono le_of_eq),
    h.same.2.trans (.of_ev_eq (e.mono (congrArg cal.h))),
    (Budget.Bound.of_ev_eq (e.mono fun e => congrArg cal.h e.symm)).trans h.same.1⟩

variable [DeviceOK] {n : Hy ℕ}

omit h [Scale] in
lemma h_bound (hn : Std YY n) (e : Ev (y ≤ z+n)) :
    cal.h z ≲[level YY] cal.h y := by
  refine bound_level_iff.mpr ⟨(cal.h n)⁻¹, by ustd [std_cal_h, hn],
    .of_forall (inv_pos.mpr (cal.h_pos _)), ?_⟩
  filter_upwards [e] with i hi
  rw [abs_of_pos (cal.h_pos _), abs_of_pos (cal.h_pos _), le_inv_mul_iff₀ (cal.h_pos _),
    mul_comm, ← Calendar.h_add]
  exact cal.h_strictAnti.antitone hi

lemma year_close (hn : Std YY n) (e : Ev (y ≤ z+n ∧ z ≤ y+n)) : AliveYear z :=
  ⟨h.ok, h.late.shift hn (e.mono And.left),
    h.same.2.trans (h_bound hn (e.mono And.right)),
    (h_bound hn (e.mono And.left)).trans h.same.1⟩

lemma year_adj (e : Ev (y ≤ z+1 ∧ z ≤ y+1)) : AliveYear z :=
  h.year_close (.const 1) e

lemma add (hn : Std YY n) : AliveYear (y+n) :=
  h.year_close hn (.of_forall (by omega))

lemma sub (hn : Std YY n) : AliveYear (y-n) :=
  h.year_close hn (.of_forall (by omega))

lemma «next» : AliveYear (y+1) := h.add (.const 1)

lemma prev : AliveYear (y-1) := h.sub (.const 1)

end AliveYear

/-! ## Flat factors -/

namespace AliveYear

variable [DeviceOK] [Scale] (h : AliveYear y)
include h

lemma one_strict_divisions : 1 ≺[powb] ↑(cal.divisions y) := by
  rw [h.powb_eq, Budget.StrictBound, Budget.bound_one,
    (h.late.huge_H.of_level YY_le_TicketLvl).poly_ok_iff]
  rintro ⟨a, ha, e⟩
  have he := h.late.near (fun z => 1 < (cal.divisions z : ℝ) * cal.h z ^ a)
    (by ustd [std_cal_divisions, std_cal_h, ha])
    (.of_forall ((cal.tendsto_divisions_mul_h_rpow a).eventually (eventually_gt_atTop 1)))
  refine ev_not.mp ?_ e
  filter_upwards [he] with i hi
  change 1 < (cal.divisions y : ℝ) * cal.h y ^ a at hi
  rw [Calendar.h, Real.inv_rpow (cal.H_pos _).le, lt_mul_inv_iff₀
    (Real.rpow_pos_of_pos (cal.H_pos _) _), one_mul] at hi
  exact not_le_of_gt (hi.trans_le (le_abs_self _))

lemma one_strict_M : 1 ≺[powb] ↑(cal.M y) := by
  intro e
  refine h.one_strict_divisions (Budget.Bound.trans ?_ e)
  refine .of_le (.of_forall (Nat.cast_nonneg _)) ?_
  have he := h.late.near (fun z => cal.divisions z ≤ cal.M z)
    (by ustd [std_cal_divisions, std_cal_M]) (.of_forall cal.eventually_divisions_le_M)
  exact he.mono Nat.cast_le.mpr

omit h [DeviceOK] [Device] in
private lemma strict_inv {x : Hy ℝ} (hx : 1 ≺[powb] x) : x⁻¹ ≺[powb] 1 := by
  intro e
  refine hx ?_
  have hb : x * 1 ≲[powb] x * x⁻¹ := Budget.Bound.mul .rfl e
  simp only [mul_one] at hb
  exact hb.trans (.of_ev_eq (hx.nz.mono mul_inv_cancel₀))

lemma inv_M : (cal.M y : ℝ)⁻¹ ≺[powb] 1 := strict_inv h.one_strict_M

lemma inv_divisions : (cal.divisions y : ℝ)⁻¹ ≺[powb] 1 :=
  strict_inv h.one_strict_divisions

lemma one_strict_start : 1 ≺[powb] ↑(cal.start y) := by
  intro e
  refine h.one_strict_M (Budget.Bound.trans ?_ e)
  refine .of_le (.of_forall (Nat.cast_nonneg _)) ?_
  filter_upwards [h.pos] with i hi
  exact_mod_cast cal.M_le_start hi

end AliveYear

/-! ## Cycle windows -/

namespace AliveYear

variable [DeviceOK] [Scale] {i j : Hy ℤ} (h : AliveYear (cal.yearOfCycle i))
include h

lemma one_strict_cycle [Running] : 1 ≺[powb] ↑i := by
  intro e
  refine h.one_strict_start (Budget.Bound.trans ?_ e)
  exact .of_le (.of_forall (Int.cast_nonneg (cal.start_nonneg _)))
    (h.pos.mono (fun hp => Int.cast_le.mpr (cal.start_le hp)))

lemma adj (e : (j : ℝ) - i ≲[powb] 1) :
    Ev (cal.Adj (cal.label i) (cal.label j)) := by
  have hs : (j : ℝ) - i ≺[powb] ↑(cal.M (cal.yearOfCycle i - 1)) :=
    fun h' => h.prev.one_strict_M (h'.trans e)
  filter_upwards [hs.strict.lt] with _ h
  apply cal.adj_label
  rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (cal.M _))] at h
  exact_mod_cast h.le

lemma cycle_shift (e : (j : ℝ) - i ≲[powb] 1) :
    AliveYear (cal.yearOfCycle j) :=
  h.year_adj ((h.adj e).mono fun ha => ⟨ha.yr_le, ha.symm.yr_le⟩)

end AliveYear

section Time

variable [DeviceOK] [Scale]

omit [Scale] in
lemma cycle_delay (t : Hy ℝ) :
    t - cal.time (cal.cycle t) ≲[level YY] 1 := by
  refine Budget.Bound.trans ?_ std_cal_P.level_bound
  exact .of_le (.of_forall (sub_nonneg.mpr (cal.time_le _))) (.of_forall (by
    intro
    rw [sub_le_iff_le_add', ← Calendar.time_add_one]
    exact (cal.lt_time_add_one _).le))

lemma cycle_sub_moderate {u t : Hy ℝ} (e : u-t ≲[powb] 1) :
    (cal.cycle u : ℝ) - cal.cycle t ≲[powb] 1 := by
  have hb : cal.time (cal.cycle u) - cal.time (cal.cycle t) ≲[powb] 1 :=
    Budget.Bound.trans (.of_ev_eq (.of_forall (by intro; abel)))
      ((e.add ((cycle_delay t).mono level_le_powb)).sub ((cycle_delay u).mono level_le_powb))
  have hi := (std_cal_P.map Inv.inv).level_bound.mono level_le_powb
  refine Budget.Bound.trans (.of_ev_eq ?_) (hb.mul_right hi)
  filter_upwards with _
  rw [Calendar.time, Calendar.time, ← sub_mul, mul_inv_cancel_right₀ cal.P_pos.ne']

namespace AliveYear

variable {t u : Hy ℝ} (h : AliveYear (cal.year t))
include h

lemma adj_time (e : u-t ≲[powb] 1) :
    Ev (cal.Adj (cal.label (cal.cycle t)) (cal.label (cal.cycle u))) :=
  adj h (cycle_sub_moderate e)

lemma time_shift (e : u-t ≲[powb] 1) : AliveYear (cal.year u) :=
  cycle_shift h (cycle_sub_moderate e)

end AliveYear
end Time

end CPU

/-! ## Durations -/

namespace CPU.AliveYear

section
variable {x y z c : Hy ℝ}
local notation "B" => Budget.level YY

private lemma chain (h : x ≐[B] y) (h' : y ≐[B] z) : x ≐[B] z :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

private lemma flip (h : x ≐[B] y) : y ≐[B] x := ⟨h.2, h.1⟩

private lemma of_eq (e : Ev (x = y)) : x ≐[B] y :=
  ⟨.of_ev_eq e, .of_ev_eq (e.mono Eq.symm)⟩

private lemma add_back (e : x-y ≲[B] z) (h : y ≲[B] z) : x ≲[B] z := by
  simpa only [sub_add_cancel] using e.add h

private lemma same_diff (e : x-y ≲[B] 1) (h : 1 ≺[B] y) : x ≐[B] y := by
  have e' : y-x ≲[B] 1 := by simpa only [neg_sub] using e.neg
  have hx : 1 ≺[B] x := fun g => h (add_back e' g)
  exact ⟨add_back (e.trans h.bound) .rfl, add_back (e'.trans hx.bound) .rfl⟩

private lemma times (hc : Std YY c) (hp : Ev (0 < c)) : c*x ≐[B] x :=
  ⟨hc.level_bound.mul_left .rfl,
    Budget.Bound.trans (.of_ev_eq (hp.mono (fun hp => (inv_mul_cancel_left₀ hp.ne' _).symm)))
      ((hc.map Inv.inv).level_bound.mul_left .rfl)⟩

private lemma log_diff (h : x ≐[B] y) (hx : Ev (0 < x)) (hy : Ev (0 < y)) :
    Real.log x - Real.log y ≲[B] 1 := by
  obtain ⟨a, ha, ha', ea⟩ := bound_level_iff.mp h.1
  obtain ⟨b, hb, hb', eb⟩ := bound_level_iff.mp h.2
  have hs : Std YY (max (Real.log a) (Real.log b)) := by ustd [ha, hb]
  refine Budget.Bound.trans (.of_abs_le ?_) hs.level_bound
  filter_upwards [hx, hy, ha', hb', ea, eb] with i px py pa pb ea eb
  rw [abs_of_pos px, abs_of_pos py] at ea eb
  refine le_trans ?_ (le_abs_self _)
  rw [abs_le', neg_sub]
  constructor
  · refine le_trans ?_ (le_max_left _ _)
    rw [sub_le_iff_le_add, ← Real.log_mul pa.ne' py.ne']
    exact Real.log_le_log px ea
  · refine le_trans ?_ (le_max_right _ _)
    rw [sub_le_iff_le_add, ← Real.log_mul pb.ne' px.ne']
    exact Real.log_le_log py eb

end

variable [Device] [Scale] {y : Hy ℕ} (h : AliveYear y)
include h

lemma L_diff : cal.L y - L ≲[level YY] 1 :=
  log_diff h.same_H (.of_forall (cal.H_pos y)) h.ok.huge.pos

lemma same_L : cal.L y ≐[level YY] L :=
  same_diff h.L_diff h.ok.one_strict_L

variable [DeviceOK]

lemma same_year : ↑y ≐[level YY] L := by
  refine chain ?_ h.same_L
  apply flip
  refine chain (of_eq (.of_forall (cal.L_eq y))) ?_
  exact times (by ustd [std_cal_b]) (.of_forall
    (mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr cal.b_pos)) (Real.log_pos one_lt_two)))

lemma same_slip : ↑(cal.slip y) ≐[level YY] L := by
  have s : slipSlope * y ≐[level YY] L :=
    chain (times std_slipSlope (.of_forall slipSlope_pos)) h.same_year
  refine chain (same_diff ?_ (fun e => h.ok.one_strict_L (s.2.trans e))) s
  refine .of_abs_le (.of_forall (by
    intro
    have m := Calendar.slipRound_mem slipSlope_pos.le zero_lt_one y
    rw [mul_one, mul_one] at m
    dsimp only [cal]
    rw [abs_of_nonneg (sub_nonneg.mpr m.1.le), abs_one]
    exact sub_le_iff_le_add'.mpr m.2))

lemma same_stackCycles : ↑(cal.stackCycles y) ≐[level YY] L := by
  simp only [Calendar.stackCycles, Nat.cast_mul]
  exact chain (times (by ustd [std_cal_stackAtoms])
    (.of_forall (Nat.cast_pos.mpr cal.stackAtoms_pos))) h.same_slip

lemma same_macroCycles : ↑(cal.macroCycles y) ≐[level YY] L := by
  simp only [Calendar.macroCycles, Nat.cast_mul]
  exact chain (times (by ustd [std_cal_macroStacks])
    (.of_forall (Nat.cast_pos.mpr cal.macroStacks_pos))) h.same_stackCycles

lemma atom_delta (ht : Std YY t) :
    cal.slip y * cal.P - t * L ≲[level YY] 1 := by
  have e : cal.slip y * cal.P - t * cal.L y ≲[level YY] 1 :=
    Budget.Bound.trans (.of_le (.of_forall (sub_nonneg.mpr (cal_slip_time y).1.le))
      (.of_forall (sub_le_iff_le_add'.mpr (cal_slip_time y).2)))
      std_cal_P.level_bound
  simpa only [mul_sub, sub_add_sub_cancel] using e.add (ht.level_bound.mul_left h.L_diff)

end CPU.AliveYear

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
