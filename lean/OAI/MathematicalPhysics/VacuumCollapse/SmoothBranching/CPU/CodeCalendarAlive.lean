module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CodeCalendarScale

/-!
# Live coordinates

Convenience API for calendar indices in a window. See Vb2, Vc.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra Param Cal

section
variable [Device] [Scale]

def AlivePlate (p : Hy Plate) : Prop :=
  AliveYear p.yr ∧ Ev (cal.Valid p)

abbrev AliveMacro (a : Hy ℤ) := AliveYear (cal.yearOfMacro a)
abbrev AliveStack (k : Hy ℤ) := AliveYear (cal.yearOfStack k)
abbrev AliveCycle (i : Hy ℤ) := AliveYear (cal.yearOfCycle i)

namespace AlivePlate

variable {p q : Hy Plate} (h : AlivePlate p)

include h

lemma year : AliveYear p.yr := h.1

lemma valid : Ev (cal.Valid p) := h.2

lemma ok : Scale.Ok := h.year.ok

lemma pos : Ev (0 < p) :=
  h.year.pos.mono fun hp => Plate.pos_iff.mpr (Or.inl hp)

lemma congr (e : Ev (p = q)) : AlivePlate q :=
  ⟨h.year.congr (e.mono (congrArg Plate.yr)), by
    filter_upwards [e, h.valid] with i e hv; rwa [← e]⟩

lemma baseMacro [Running] : AliveMacro (cal.baseMacro p) :=
  h.year.congr (h.valid.mono fun hv => (congrArg Plate.yr (cal.labelMacro_baseMacro hv)).symm)

lemma baseCycle [Running] : AliveCycle (cal.baseCycle p) :=
  h.year.congr (h.valid.mono fun hv => (congrArg Plate.yr (cal.label_baseCycle hv)).symm)

variable [DeviceOK]

lemma adj (e : Ev (cal.Adj p q)) (hv : Ev (cal.Valid q)) : AlivePlate q :=
  ⟨h.year.year_adj (e.mono fun h => ⟨h.yr_le, h.symm.yr_le⟩), hv⟩

lemma «next» : AlivePlate (cal.next p) :=
  h.adj (.of_forall (cal.adj_next p)) (.of_forall (cal.valid_next p))

lemma prev : AlivePlate (cal.prev p) := by
  refine h.adj ?_ (h.valid.mono Calendar.Valid.prev)
  filter_upwards [h.valid, h.pos] with i hv hp using Or.inr (Or.inr (cal.next_prev hv hp))

end AlivePlate

variable {y : Hy ℕ} {a k i : Hy ℤ}

lemma AliveYear.first (h : AliveYear y) : AlivePlate (Calendar.first y) :=
  ⟨h, .of_forall (cal.valid_first y)⟩

lemma AliveYear.last (h : AliveYear y) : AlivePlate (cal.last y) :=
  ⟨h, .of_forall (cal.valid_last y)⟩

lemma AliveMacro.year (h : AliveMacro a) : AliveYear (cal.yearOfMacro a) := h

lemma AliveStack.year (h : AliveStack k) : AliveYear (cal.yearOfStack k) := h

lemma AliveCycle.year (h : AliveCycle i) : AliveYear (cal.yearOfCycle i) := h

lemma AliveCycle.stack (h : AliveCycle i) : AliveStack (cal.stackOfCycle i) := h

lemma AliveCycle.macro (h : AliveCycle i) : AliveMacro (cal.macroOfCycle i) := h

lemma AliveStack.macro (h : AliveStack k) : AliveMacro (cal.macroOfStack k) := h

lemma AliveCycle.plate (h : AliveCycle i) : AlivePlate (cal.label i) :=
  ⟨h, .of_forall (cal.valid_label i)⟩

lemma AliveStack.plate (h : AliveStack k) : AlivePlate (cal.labelStack k) :=
  ⟨h, .of_forall (cal.valid_labelStack k)⟩

lemma AliveMacro.plate (h : AliveMacro a) : AlivePlate (cal.labelMacro a) :=
  ⟨h, .of_forall (cal.valid_labelMacro a)⟩

lemma AliveStack.cycle (h : AliveStack k) : AliveCycle (cal.stackCycle k) :=
  h.year.congr (.of_forall (cal.yearOfCycle_stackCycle k).symm)

lemma AliveMacro.stack (h : AliveMacro a) : AliveStack (cal.macroStack a) :=
  h.year.congr (.of_forall (cal.yearOfStack_macroStack a).symm)

lemma AliveMacro.cycle (h : AliveMacro a) : AliveCycle (cal.macroCycle a) :=
  h.year.congr (.of_forall (cal.yearOfCycle_macroCycle a).symm)

lemma AliveStack.congr_stack {l : Hy ℤ} (h : AliveStack k) (e : Ev (k = l)) : AliveStack l :=
  h.year.congr (e.mono (congrArg cal.yearOfStack))

lemma AliveMacro.congr_macro {b : Hy ℤ} (h : AliveMacro a) (e : Ev (a = b)) : AliveMacro b :=
  h.year.congr (e.mono (congrArg cal.yearOfMacro))

lemma AliveCycle.congr_cycle {j : Hy ℤ} (h : AliveCycle i) (e : Ev (i = j)) : AliveCycle j :=
  h.year.congr (e.mono (congrArg cal.yearOfCycle))

lemma AliveStack.write (h : AliveStack k) : AliveCycle (cal.write k) :=
  h.congr_stack (.of_forall (cal.stackOfCycle_write k).symm)

lemma AliveStack.check (h : AliveStack k) : AliveCycle (cal.check k) :=
  h.congr_stack (.of_forall (cal.stackOfCycle_check k).symm)

lemma AliveCycle.shift [DeviceOK] {j : Hy ℤ} (h : AliveCycle i)
    (e : (j : ℝ) - i ≲[powb] 1) : AliveCycle j :=
  h.year.cycle_shift e

end

/-! ## Stack shifts -/

private lemma year_adj_stack (c : Calendar) {k l : ℤ} (hy : 0 < c.yearOfStack k)
    (h : |l - k| ≤ c.M (c.yearOfStack k)) :
    c.yearOfStack k ≤ c.yearOfStack l + 1 ∧ c.yearOfStack l ≤ c.yearOfStack k + 1 := by
  rcases c.mode with ⟨_, e⟩ | _run
  · rw [c.yearOfStack_stop e, c.yearOfStack_stop e]; omega
  have gap (y) :
      c.startStack y + (c.M (y + 1) : ℤ) ≤ c.startStack (y + 1) := by
    rw [c.startStack_succ]
    refine add_le_add_right ?_ _
    exact_mod_cast (c.M_succ_le_yearMacros y).trans
      (Nat.le_mul_of_pos_right _ c.macroStacks_pos)
  rw [abs_le] at h
  constructor
  · rcases le_or_gt (c.yearOfStack k - 1) 0 with hz | hz
    · omega
    have := gap (c.yearOfStack k - 1)
    rw [Nat.sub_add_cancel hy] at this
    have := c.startStack_le hy
    have := (c.le_yearOfStack_iff (k := l) hz).mpr (by omega)
    omega
  · apply Nat.le_of_lt_succ
    rw [c.yearOfStack_lt_iff (Nat.succ_pos _)]
    have := gap (c.yearOfStack k + 1)
    have := c.lt_startStack_succ k
    have := c.M_monotone (show c.yearOfStack k ≤ c.yearOfStack k + 1 + 1 by omega)
    change _ < c.startStack (_ + 1)
    omega

private lemma steps (f : ℤ → ℝ) {B : ℝ} {k l : ℤ} (hkl : k ≤ l)
    (h : ∀ i, k ≤ i → i < l → |f (i + 1) - f i| ≤ B) :
    |f l - f k| ≤ B * ((l : ℝ) - k) := by
  induction l, hkl using Int.leInduction with
  | base => simp
  | succ i hi ih =>
    refine (abs_sub_le _ (f i) _).trans ((add_le_add (h i hi (by omega))
      (ih fun _ a b => h _ a (by omega))).trans ?_)
    rw [Int.cast_add, Int.cast_one, add_sub_right_comm, mul_add, mul_one, add_comm]

private lemma step_chord (f : ℤ → ℝ) {B : ℝ} {k l : ℤ}
    (h : ∀ i, |i - k| ≤ |l - k| → |f (i + 1) - f i| ≤ B) :
    |f l - f k| ≤ B * |(l : ℝ) - k| := by
  rcases le_total k l with e | e
  · rw [abs_of_nonneg (sub_nonneg.mpr (Int.cast_le (R := ℝ) |>.mpr e))]
    refine steps f e fun i a b => h i ?_
    rw [abs_of_nonneg (sub_nonneg.mpr e), abs_le]
    omega
  · rw [abs_sub_comm, abs_sub_comm (l : ℝ),
      abs_of_nonneg (sub_nonneg.mpr (Int.cast_le (R := ℝ) |>.mpr e))]
    refine steps f e fun i a b => h i ?_
    rw [abs_of_nonpos (sub_nonpos.mpr e), abs_le]
    omega

variable [Device]

lemma slip_adj [UIdx] {y z : ℕ} (e : y ≤ z + 1 ∧ z ≤ y + 1) :
    |(cal.slip z : ℝ) - cal.slip y| ≤ slipSlope + 1 := by
  have a (n : ℕ) : (cal.slip n : ℝ) ∈ Set.Ioc (slipSlope * n) (slipSlope * n + 1) := by
    have := Calendar.slipRound_mem slipSlope_pos.le zero_lt_one n
    rwa [mul_one, mul_one] at this
  have f {u v : ℕ} (h : u ≤ v + 1) : (cal.slip u : ℝ) - cal.slip v ≤ slipSlope + 1 := by
    refine (sub_le_sub (a u).2 (a v).1.le).trans ?_
    rw [add_sub_right_comm, add_le_add_iff_right, ← mul_sub]
    exact mul_le_of_le_one_right slipSlope_pos.le (sub_le_iff_le_add'.mpr (by exact_mod_cast h))
  exact abs_sub_le_iff.mpr ⟨f e.2, f e.1⟩

private lemma stack_chord [UIdx] {k l : ℤ} (hy : 0 < cal.yearOfStack k)
    (h : |l - k| ≤ cal.M (cal.yearOfStack k)) :
    |(cal.stackCycle l : ℝ) - cal.stackCycle k - ((l : ℝ) - k) *
      cal.stackCycles (cal.yearOfStack k)| ≤
      cal.stackAtoms * (slipSlope + 1) * |(l : ℝ) - k| := by
  rw [sub_mul, sub_sub_sub_comm]
  refine step_chord (fun i =>
    (cal.stackCycle i : ℝ) - i * cal.stackCycles (cal.yearOfStack k)) ?_
  intro i e
  rw [Calendar.stackCycle_add_one, Int.cast_add, Int.cast_natCast, Int.cast_add]
  rw [Int.cast_one, sub_sub_sub_comm, add_sub_cancel_left,
    add_mul, add_sub_cancel_left, one_mul, Calendar.stackCycles, Calendar.stackCycles,
    Nat.cast_mul, Nat.cast_mul, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (slip_adj (year_adj_stack cal hy (e.trans h)))
    (Nat.cast_nonneg _)

open Ultra.Budget
variable [Scale] [DeviceOK]

namespace AliveStack

variable {k l : Hy ℤ} (h : AliveStack k) (e : (l : ℝ) - k ≲[powb] 1)
include h e

private lemma sep : Ev (|l - k| ≤ cal.M (cal.yearOfStack k)) := by
  have : (l : ℝ) - k ≺[powb] ↑(cal.M (cal.yearOfStack k)) :=
    fun g => h.year.one_strict_M (g.trans e)
  filter_upwards [this.strict.lt] with i g
  rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] at g
  exact_mod_cast g.le

lemma year_near : Ev (
    cal.yearOfStack k ≤ cal.yearOfStack l + 1 ∧ cal.yearOfStack l ≤ cal.yearOfStack k + 1) := by
  filter_upwards [h.year.pos, h.sep e] with i p g using year_adj_stack cal p g

lemma shift : AliveStack l :=
  h.year.year_adj (h.year_near e)

lemma chord :
    (cal.stackCycle l : ℝ) - cal.stackCycle k -
      ((l : ℝ) - k) * cal.stackCycles (cal.yearOfStack k) ≲[level YY] (l : ℝ) - k := by
  refine bound_level_iff.mpr ⟨cal.stackAtoms * (slipSlope + 1),
    by ustd [std_cal_stackAtoms, std_slipSlope], .of_forall (mul_pos (Nat.cast_pos.mpr cal.stackAtoms_pos)
      (add_pos slipSlope_pos one_pos)), ?_⟩
  filter_upwards [h.year.pos, h.sep e] with i p g using stack_chord p g

lemma delta :
    (cal.stackCycle l : ℝ) - cal.stackCycle k ≲[level YY] ((l : ℝ) - k) * L := by
  have hs : (l : ℝ) - k ≲[level YY] ((l : ℝ) - k) * L := by
    simpa only [mul_one] using
      (Bound.mul (.refl ((l : ℝ) - k)) h.year.ok.one_strict_L.bound)
  simpa only [sub_add_cancel] using ((h.chord e).trans hs).add
    (Bound.mul .rfl h.year.same_stackCycles.1)

lemma moderate :
    (cal.stackCycle l : ℝ) - cal.stackCycle k ≲[powb] 1 :=
  ((h.delta e).mono level_le_powb).trans (e.mul_right (h.year.ok.L_sub.1.mono sub_le_powb))

lemma adj_plate :
    Ev (cal.Adj (cal.labelStack k) (cal.labelStack l)) := by
  simpa only [Calendar.label_stackCycle] using h.cycle.year.adj (h.moderate e)

end AliveStack

namespace AliveMacro

variable {a b : Hy ℤ} (h : AliveMacro a) (e : (b : ℝ) - a ≲[powb] 1)

include e

lemma stack_delta :
    (cal.macroStack b : ℝ) - cal.macroStack a ≲[powb] 1 := by
  have hs := std_cal_macroStacks.map (fun n => (n : ℝ))
  simpa only [Calendar.macroStack, Int.cast_mul, Int.cast_natCast, sub_mul] using
    e.mul_right (hs.level_bound.mono level_le_powb)

include h

lemma shift : AliveMacro b :=
  (h.stack.shift (stack_delta e)).year.congr
    (.of_forall (cal.yearOfStack_macroStack b))

lemma moderate :
    (cal.macroCycle b : ℝ) - cal.macroCycle a ≲[powb] 1 := by
  simpa only [Calendar.stackCycle_macroStack] using h.stack.moderate (stack_delta e)

lemma adj_plate :
    Ev (cal.Adj (cal.labelMacro a) (cal.labelMacro b)) := by
  simpa only [Calendar.label_macroCycle] using h.cycle.year.adj (h.moderate e)

end AliveMacro

namespace AliveCycle

variable {i : Hy ℤ} (h : AliveCycle i)
include h

lemma stack_lag :
    (i : ℝ) - cal.stackCycle (cal.stackOfCycle i) ≲[level YY] L := by
  refine Bound.trans ?_ h.stack.year.same_stackCycles.1
  refine .of_le (.of_forall ?_) (.of_forall ?_)
  · intro
    exact sub_nonneg.mpr (Int.cast_le.mpr (cal.stackCycle_le i))
  · intro
    have e := cal.lt_stackCycle_add_one i
    rw [Calendar.stackCycle_add_one] at e
    exact sub_le_iff_le_add'.mpr (by exact_mod_cast e.le)

end AliveCycle

/-! ## Time units -/

lemma AliveYear.stack_time {y : Hy ℕ} (h : AliveYear y) (ht : Std YY t) :
    cal.stackCycles y * cal.P - w * Splan * L ≲[level YY] 1 := by
  have hs := std_cal_stackAtoms.map (fun n => (n : ℝ))
  refine Bound.trans (.of_ev_eq (.of_forall ?_)) (hs.level_bound.mul_left (h.atom_delta ht))
  intro
  have hn := (Nat.cast_pos (α := ℝ)).mpr cal.stackAtoms_pos
  have hc : (6 : ℝ) * r = cal.stackAtoms := by
    rw [Calendar.stackAtoms, Nat.cast_mul, Nat.cast_ofNat]; rfl
  rw [Calendar.stackCycles, Nat.cast_mul, mul_assoc, t, hc, mul_sub,
    ← mul_assoc _ _ L, mul_div_cancel₀ _ hn.ne']

lemma AliveStack.time_chord {k l : Hy ℤ} (h : AliveStack k) (e : (l : ℝ) - k ≲[powb] 1)
    (ht : Std YY t) :
    cal.time (cal.stackCycle l) - cal.time (cal.stackCycle k) -
      ((l : ℝ) - k) * (w * Splan * L) ≲[level YY] (l : ℝ) - k := by
  refine Bound.trans (.of_ev_eq (.of_forall ?_))
    (((h.chord e).mul_right std_cal_P.level_bound).add
      (Bound.mul_right .rfl (h.year.stack_time ht)))
  intro
  rw [Calendar.time, Calendar.time, ← sub_mul, sub_mul (_ - _),
    mul_assoc _ _ cal.P, mul_sub, sub_add_sub_cancel]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
