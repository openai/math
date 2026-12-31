module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Calendar.CodeCalendar

/-!
# Calendar index arithmetic

Basic results on the year/macro/stack/cycle hierarchy and time.
A coarsening map is a floor operation; see the `le_..._iff`,
`..._lt_iff`, and `..._eq_iff` lemmas at each level. Recall all
negative indices are included in year zero. Thus characterizations
comparing an arbitrary year `y` with `yearOfCycle i` etc. are posed
with hypothesis `0 < y` where necessary.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Calendar

set_option autoImplicit false

@[expose] public section

noncomputable section

variable (c : Calendar)

def macroStack (a : ℤ) : ℤ := a * c.macroStacks

/-! ## Years of macros -/

lemma startMacro_zero : c.startMacro 0 = 0 := Finset.sum_range_zero _

lemma startMacro_succ (y) : c.startMacro (y + 1) = c.startMacro y + c.yearMacros y :=
  Finset.sum_range_succ _ _

lemma startMacro_strictMono : StrictMono c.startMacro :=
  strictMono_nat_of_lt_succ fun y => by
    rw [startMacro_succ]
    exact lt_add_of_pos_right _ (Int.natCast_pos.mpr (c.yearMacros_pos y))

lemma le_startMacro (y : ℕ) : (y : ℤ) ≤ c.startMacro y := by
  induction y with
  | zero => rw [startMacro_zero, Int.natCast_zero]
  | succ y ih =>
    exact Int.add_one_le_of_lt (ih.trans_lt (c.startMacro_strictMono y.lt_succ_self))

lemma le_yearOfMacro_iff [c.Runs] {y a} (hy : 0 < y) :
    y ≤ c.yearOfMacro a ↔ c.startMacro y ≤ a := by
  rw [yearOfMacro, stop_none, Option.getD_none]
  constructor
  · contrapose!
    intro h
    apply lt_of_le_of_lt (b := y - 1) _ (Nat.sub_lt hy Nat.zero_lt_one)
    apply csSup_le'
    intro j hj
    exact Nat.le_sub_one_of_lt (c.startMacro_strictMono.lt_iff_lt.mp (lt_of_le_of_lt hj h))
  · intro h
    exact le_csSup ⟨a.toNat, fun j hj => by
      have := (c.le_startMacro j).trans hj
      omega⟩ h

lemma yearOfMacro_lt_iff [c.Runs] {a y} (hy : 0 < y) :
    c.yearOfMacro a < y ↔ a < c.startMacro y :=
  lt_iff_lt_of_le_iff_le (c.le_yearOfMacro_iff hy)

lemma yearOfMacro_eq_iff [c.Runs] {a y} :
    c.yearOfMacro a = y ↔ (0 < y → c.startMacro y ≤ a) ∧ a < c.startMacro (y + 1) := by
  rw [← c.yearOfMacro_lt_iff (Nat.succ_pos y)]
  simp +contextual only [← c.le_yearOfMacro_iff]
  omega

lemma yearOfMacro_monotone : Monotone c.yearOfMacro := by
  intro u v huv
  rcases c.mode with ⟨_, h⟩ | h
  · rw [c.yearOfMacro_stop h, c.yearOfMacro_stop h]
  rcases (Nat.zero_le (c.yearOfMacro u)).eq_or_lt with h | h
  · exact h ▸ Nat.zero_le _
  · exact (c.le_yearOfMacro_iff h).mpr (((c.le_yearOfMacro_iff h).mp le_rfl).trans huv)

lemma yearOfMacro_startMacro [c.Runs] (y) : c.yearOfMacro (c.startMacro y) = y :=
  c.yearOfMacro_eq_iff.mpr ⟨fun _ => le_rfl, c.startMacro_strictMono (Nat.lt_succ_self _)⟩

lemma startMacro_le [c.Runs] {a} (hy : 0 < c.yearOfMacro a) : c.startMacro (c.yearOfMacro a) ≤ a :=
  (c.le_yearOfMacro_iff hy).mp le_rfl

lemma lt_startMacro_succ [c.Runs] (a) : a < c.startMacro (c.yearOfMacro a + 1) :=
  (c.yearOfMacro_lt_iff (Nat.succ_pos _)).mp (Nat.lt_succ_self _)

/-! ## Macros and years of stacks -/

lemma macroStack_zero : c.macroStack 0 = 0 := zero_mul _

lemma macroStack_add_one (a) : c.macroStack (a + 1) = c.macroStack a + c.macroStacks :=
  add_one_mul _ _

lemma macroStack_strictMono : StrictMono c.macroStack :=
  fun _ _ h => mul_lt_mul_of_pos_right h (Int.natCast_pos.mpr c.macroStacks_pos)

lemma le_macroOfStack_iff {a k} : a ≤ c.macroOfStack k ↔ c.macroStack a ≤ k :=
  Int.le_ediv_iff_mul_le (Int.natCast_pos.mpr c.macroStacks_pos)

lemma macroOfStack_lt_iff {k a} : c.macroOfStack k < a ↔ k < c.macroStack a :=
  lt_iff_lt_of_le_iff_le c.le_macroOfStack_iff

lemma macroOfStack_eq_iff {k a} :
    c.macroOfStack k = a ↔ c.macroStack a ≤ k ∧ k < c.macroStack (a + 1) := by
  rw [← le_macroOfStack_iff, ← macroOfStack_lt_iff, Int.lt_add_one_iff, ← ge_antisymm_iff]

lemma macroStack_le (k) : c.macroStack (c.macroOfStack k) ≤ k := c.le_macroOfStack_iff.mp le_rfl

lemma lt_macroStack_add_one (k) : k < c.macroStack (c.macroOfStack k + 1) :=
  c.macroOfStack_lt_iff.mp (lt_add_one _)

lemma macroOfStack_monotone : Monotone c.macroOfStack :=
  fun _ _ h => c.le_macroOfStack_iff.mpr ((c.macroStack_le _).trans h)

lemma macroOfStack_macroStack (a) : c.macroOfStack (c.macroStack a) = a :=
  c.macroOfStack_eq_iff.mpr ⟨le_rfl, c.macroStack_strictMono (lt_add_one _)⟩

lemma startStack_zero : c.startStack 0 = 0 := by
  rw [startStack, startMacro_zero, zero_mul]

lemma startStack_succ (y) :
    c.startStack (y + 1) = c.startStack y + (c.yearMacros y : ℤ) * c.macroStacks := by
  rw [startStack, startMacro_succ, add_mul, startStack]

lemma macroStack_startMacro (y) : c.macroStack (c.startMacro y) = c.startStack y := rfl

lemma startStack_strictMono : StrictMono c.startStack :=
  c.macroStack_strictMono.comp c.startMacro_strictMono

lemma le_yearOfStack_iff [c.Runs] {y k} (hy : 0 < y) :
    y ≤ c.yearOfStack k ↔ c.startStack y ≤ k :=
  (c.le_yearOfMacro_iff hy).trans c.le_macroOfStack_iff

lemma yearOfStack_lt_iff [c.Runs] {k y} (hy : 0 < y) :
    c.yearOfStack k < y ↔ k < c.startStack y :=
  lt_iff_lt_of_le_iff_le (c.le_yearOfStack_iff hy)

lemma yearOfStack_eq_iff [c.Runs] {k y} :
    c.yearOfStack k = y ↔ (0 < y → c.startStack y ≤ k) ∧ k < c.startStack (y + 1) := by
  rw [← c.yearOfStack_lt_iff (Nat.succ_pos y)]
  simp +contextual only [← c.le_yearOfStack_iff]
  omega

lemma yearOfStack_monotone : Monotone c.yearOfStack :=
  c.yearOfMacro_monotone.comp c.macroOfStack_monotone

lemma yearOfStack_startStack [c.Runs] (y) : c.yearOfStack (c.startStack y) = y :=
  c.yearOfStack_eq_iff.mpr ⟨fun _ => le_rfl, c.startStack_strictMono (Nat.lt_succ_self _)⟩

lemma startStack_le [c.Runs] {k} (hy : 0 < c.yearOfStack k) : c.startStack (c.yearOfStack k) ≤ k :=
  (c.le_yearOfStack_iff hy).mp le_rfl

lemma lt_startStack_succ [c.Runs] (k) : k < c.startStack (c.yearOfStack k + 1) :=
  (c.yearOfStack_lt_iff (Nat.succ_pos _)).mp (Nat.lt_succ_self _)

lemma yearOfStack_macroStack (a) : c.yearOfStack (c.macroStack a) = c.yearOfMacro a := by
  rw [yearOfStack, macroOfStack_macroStack]

/-! ## Stacks of cycles -/

lemma start_zero : c.start 0 = 0 := Finset.sum_range_zero _

lemma start_succ (y) : c.start (y + 1) = c.start y + c.yearCycles y :=
  Finset.sum_range_succ _ _

lemma start_strictMono : StrictMono c.start :=
  strictMono_nat_of_lt_succ fun y => by
    rw [start_succ]
    exact lt_add_of_pos_right _ (Int.natCast_pos.mpr (c.yearCycles_pos y))

lemma stackCycle_startStack [c.Runs] (y) : c.stackCycle (c.startStack y) = c.start y := by
  simp only [stackCycle, yearOfStack_startStack, sub_self, zero_mul, add_zero]

lemma stackCycle_zero [c.Runs] : c.stackCycle 0 = 0 := by
  calc
    _ = c.stackCycle (c.startStack 0) := by rw [startStack_zero]
    _ = 0 := (c.stackCycle_startStack _).trans c.start_zero

lemma stackCycle_on [c.Runs] {y k}
    (h : 0 < y → c.startStack y ≤ k) (h' : k ≤ c.startStack (y + 1)) :
    c.stackCycle k = c.start y + (k - c.startStack y) * c.stackCycles y := by
  rcases h'.eq_or_lt with rfl | h'
  · rw [stackCycle_startStack, start_succ, startStack_succ, add_sub_cancel_left, yearCycles,
      macroCycles, Int.natCast_mul, Int.natCast_mul, mul_assoc]
  · simp only [stackCycle, c.yearOfStack_eq_iff.mpr ⟨h, h'⟩]

lemma stackCycle_add_one (k) :
    c.stackCycle (k + 1) = c.stackCycle k + c.stackCycles (c.yearOfStack k) := by
  rcases c.mode with ⟨y,h⟩ | h
  · simp only [stackCycle, c.yearOfStack_stop h]
    rw [add_sub_right_comm, add_one_mul, ← add_assoc]
  rw [c.stackCycle_on (fun h => (c.startStack_le h).trans (lt_add_one k).le)
    (Int.add_one_le_of_lt (c.lt_startStack_succ k)), add_sub_right_comm, add_one_mul, ← add_assoc]
  rfl

lemma stackCycle_strictMono : StrictMono c.stackCycle :=
  strictMono_int_of_lt_succ fun k => by
    rw [stackCycle_add_one]
    exact lt_add_of_pos_right _ (Int.natCast_pos.mpr (c.stackCycles_pos _))

private lemma sub_le_of_strictMono {f : ℤ → ℤ} (hf : StrictMono f) {a b} (h : a ≤ b) :
    b - a ≤ f b - f a := by
  induction b, h using Int.leInduction with
  | base => omega
  | succ b _ _ =>
    have := hf (lt_add_one b)
    omega

lemma sub_le_stackCycle_sub {k l} (h : k ≤ l) :
    l - k ≤ c.stackCycle l - c.stackCycle k :=
  sub_le_of_strictMono c.stackCycle_strictMono h

lemma le_stackOfCycle_iff {k i} : k ≤ c.stackOfCycle i ↔ c.stackCycle k ≤ i := by
  constructor
  · contrapose!
    intro h
    apply lt_of_le_of_lt (b := k - 1) _ (sub_one_lt _)
    refine csSup_le ⟨min (i - c.stackCycle 0) 0, ?_⟩ ?_
    · change c.stackCycle (min (i - c.stackCycle 0) 0) ≤ i
      have := c.sub_le_stackCycle_sub (min_le_right (i - c.stackCycle 0) 0)
      omega
    · intro j hj
      exact Int.le_sub_one_of_lt (c.stackCycle_strictMono.lt_iff_lt.mp (lt_of_le_of_lt hj h))
  · intro h
    refine le_csSup ⟨max (i - c.stackCycle 0) 0, ?_⟩ h
    intro j hj
    apply c.stackCycle_strictMono.le_iff_le.mp
    have := c.sub_le_stackCycle_sub (le_max_right (i - c.stackCycle 0) 0)
    exact le_trans hj (by omega)

lemma stackOfCycle_lt_iff {i k} : c.stackOfCycle i < k ↔ i < c.stackCycle k :=
  lt_iff_lt_of_le_iff_le c.le_stackOfCycle_iff

lemma stackOfCycle_eq_iff {i k} :
    c.stackOfCycle i = k ↔ c.stackCycle k ≤ i ∧ i < c.stackCycle (k + 1) := by
  rw [← le_stackOfCycle_iff, ← stackOfCycle_lt_iff, Int.lt_add_one_iff, ← ge_antisymm_iff]

lemma stackCycle_le (i) : c.stackCycle (c.stackOfCycle i) ≤ i := c.le_stackOfCycle_iff.mp le_rfl

lemma lt_stackCycle_add_one (i) : i < c.stackCycle (c.stackOfCycle i + 1) :=
  c.stackOfCycle_lt_iff.mp (lt_add_one _)

lemma stackOfCycle_monotone : Monotone c.stackOfCycle :=
  fun _ _ h => c.le_stackOfCycle_iff.mpr ((c.stackCycle_le _).trans h)

lemma stackOfCycle_stackCycle (k) : c.stackOfCycle (c.stackCycle k) = k :=
  c.stackOfCycle_eq_iff.mpr ⟨le_rfl, c.stackCycle_strictMono (lt_add_one _)⟩

/-! ## Macros of cycles -/

lemma stackCycle_macroStack (a) : c.stackCycle (c.macroStack a) = c.macroCycle a := by
  simp only [stackCycle, macroCycle, yearOfStack_macroStack]
  rw [macroStack, startStack, ← sub_mul, mul_assoc, macroCycles, Int.natCast_mul]

lemma macroCycle_strictMono : StrictMono c.macroCycle := by
  intro a b h
  rw [← stackCycle_macroStack, ← stackCycle_macroStack]
  exact c.stackCycle_strictMono (c.macroStack_strictMono h)

lemma macroCycle_zero [c.Runs] : c.macroCycle 0 = 0 := by
  rw [← stackCycle_macroStack, macroStack_zero, stackCycle_zero]

lemma macroCycle_startMacro [c.Runs] (y) : c.macroCycle (c.startMacro y) = c.start y := by
  rw [← stackCycle_macroStack, macroStack_startMacro, stackCycle_startStack]

lemma macroCycle_on [c.Runs] {y a}
    (h : 0 < y → c.startMacro y ≤ a) (h' : a ≤ c.startMacro (y + 1)) :
    c.macroCycle a = c.start y + (a - c.startMacro y) * c.macroCycles y := by
  rcases h'.eq_or_lt with rfl | h'
  · rw [macroCycle_startMacro, start_succ, startMacro_succ, add_sub_cancel_left, yearCycles,
      Int.natCast_mul]
  · simp only [macroCycle, c.yearOfMacro_eq_iff.mpr ⟨h, h'⟩]

lemma macroCycle_add_one (a) :
    c.macroCycle (a + 1) = c.macroCycle a + c.macroCycles (c.yearOfMacro a) := by
  rcases c.mode with ⟨y,h⟩ | h
  · simp only [macroCycle, c.yearOfMacro_stop h]
    rw [add_sub_right_comm, add_one_mul, ← add_assoc]
  rw [c.macroCycle_on (fun h => (c.startMacro_le h).trans (lt_add_one a).le)
    (Int.add_one_le_of_lt (c.lt_startMacro_succ a)), add_sub_right_comm, add_one_mul, ← add_assoc]
  rfl

lemma sub_le_macroCycle_sub {a b} (h : a ≤ b) :
    b - a ≤ c.macroCycle b - c.macroCycle a :=
  sub_le_of_strictMono c.macroCycle_strictMono h

lemma le_macroOfCycle_iff {a i} : a ≤ c.macroOfCycle i ↔ c.macroCycle a ≤ i := by
  rw [macroOfCycle, le_macroOfStack_iff, le_stackOfCycle_iff, stackCycle_macroStack]

lemma macroOfCycle_lt_iff {i a} : c.macroOfCycle i < a ↔ i < c.macroCycle a :=
  lt_iff_lt_of_le_iff_le c.le_macroOfCycle_iff

lemma macroOfCycle_eq_iff {i a} :
    c.macroOfCycle i = a ↔ c.macroCycle a ≤ i ∧ i < c.macroCycle (a + 1) := by
  rw [← le_macroOfCycle_iff, ← macroOfCycle_lt_iff, Int.lt_add_one_iff, ← ge_antisymm_iff]

lemma macroCycle_le (i) : c.macroCycle (c.macroOfCycle i) ≤ i := c.le_macroOfCycle_iff.mp le_rfl

lemma lt_macroCycle_add_one (i) : i < c.macroCycle (c.macroOfCycle i + 1) :=
  c.macroOfCycle_lt_iff.mp (lt_add_one _)

lemma macroOfCycle_monotone : Monotone c.macroOfCycle :=
  fun _ _ h => c.le_macroOfCycle_iff.mpr ((c.macroCycle_le _).trans h)

lemma macroOfCycle_macroCycle (a) : c.macroOfCycle (c.macroCycle a) = a :=
  c.macroOfCycle_eq_iff.mpr ⟨le_rfl, c.macroCycle_strictMono (lt_add_one _)⟩

lemma macroOfCycle_stackCycle (k) : c.macroOfCycle (c.stackCycle k) = c.macroOfStack k := by
  rw [macroOfCycle, stackOfCycle_stackCycle]

/-! ## Years of cycles -/

lemma le_yearOfCycle_iff [c.Runs] {y i} (hy : 0 < y) :
    y ≤ c.yearOfCycle i ↔ c.start y ≤ i := by
  rw [yearOfCycle, c.le_yearOfMacro_iff hy, le_macroOfCycle_iff, macroCycle_startMacro]

lemma yearOfCycle_lt_iff [c.Runs] {i y} (hy : 0 < y) :
    c.yearOfCycle i < y ↔ i < c.start y :=
  lt_iff_lt_of_le_iff_le (c.le_yearOfCycle_iff hy)

lemma yearOfCycle_eq_iff [c.Runs] {i y} :
    c.yearOfCycle i = y ↔ (0 < y → c.start y ≤ i) ∧ i < c.start (y + 1) := by
  rw [← c.yearOfCycle_lt_iff (Nat.succ_pos y)]
  simp +contextual only [← c.le_yearOfCycle_iff]
  omega

lemma yearOfCycle_monotone : Monotone c.yearOfCycle :=
  c.yearOfMacro_monotone.comp c.macroOfCycle_monotone

lemma yearOfCycle_start [c.Runs] (y) : c.yearOfCycle (c.start y) = y :=
  c.yearOfCycle_eq_iff.mpr ⟨fun _ => le_rfl, c.start_strictMono (Nat.lt_succ_self _)⟩

lemma start_le [c.Runs] {i} (hy : 0 < c.yearOfCycle i) : c.start (c.yearOfCycle i) ≤ i :=
  (c.le_yearOfCycle_iff hy).mp le_rfl

lemma lt_start_succ [c.Runs] (i) : i < c.start (c.yearOfCycle i + 1) :=
  (c.yearOfCycle_lt_iff (Nat.succ_pos _)).mp (Nat.lt_succ_self _)

lemma yearOfCycle_stackCycle (k) : c.yearOfCycle (c.stackCycle k) = c.yearOfStack k := by
  rw [yearOfCycle, macroOfCycle_stackCycle, yearOfStack]

lemma yearOfCycle_macroCycle (a) : c.yearOfCycle (c.macroCycle a) = c.yearOfMacro a := by
  rw [yearOfCycle, macroOfCycle_macroCycle]

/-! ## Time -/

def startTime (y : ℕ) : ℝ := c.time (c.start y)

lemma time_zero : c.time 0 = 0 := by rw [time, Int.cast_zero, zero_mul]

lemma time_add (i j) : c.time (i + j) = c.time i + c.time j := by
  rw [time, Int.cast_add, add_mul, time, time]

lemma time_add_one (i) : c.time (i + 1) = c.time i + c.P := by
  rw [time, Int.cast_add, Int.cast_one, add_one_mul, time]

lemma time_strictMono : StrictMono c.time :=
  fun _ _ h => mul_lt_mul_of_pos_right (Int.cast_lt.mpr h) c.P_pos

lemma le_cycle_iff {i t} : i ≤ c.cycle t ↔ c.time i ≤ t :=
  Int.le_floor.trans (le_div_iff₀ c.P_pos)

lemma cycle_lt_iff {t i} : c.cycle t < i ↔ t < c.time i :=
  lt_iff_lt_of_le_iff_le c.le_cycle_iff

lemma cycle_eq_iff {t i} :
    c.cycle t = i ↔ c.time i ≤ t ∧ t < c.time (i + 1) := by
  rw [← le_cycle_iff, ← cycle_lt_iff, Int.lt_add_one_iff, ← ge_antisymm_iff]

lemma time_le (t) : c.time (c.cycle t) ≤ t := c.le_cycle_iff.mp le_rfl

lemma lt_time_add_one (t) : t < c.time (c.cycle t + 1) :=
  c.cycle_lt_iff.mp (lt_add_one _)

lemma cycle_monotone : Monotone c.cycle :=
  fun _ _ h => c.le_cycle_iff.mpr ((c.time_le _).trans h)

lemma cycle_time (i) : c.cycle (c.time i) = i :=
  c.cycle_eq_iff.mpr ⟨le_rfl, c.time_strictMono (lt_add_one _)⟩

lemma cycle_add_time (t i) : c.cycle (t + c.time i) = c.cycle t + i := by
  rw [cycle, time, add_div, mul_div_cancel_right₀ _ c.P_pos.ne', Int.floor_add_intCast, cycle]

lemma startTime_zero : c.startTime 0 = 0 := by rw [startTime, start_zero, time_zero]

lemma startTime_strictMono : StrictMono c.startTime := c.time_strictMono.comp c.start_strictMono

lemma le_year_iff [c.Runs] {y t} (hy : 0 < y) : y ≤ c.year t ↔ c.startTime y ≤ t :=
  (c.le_yearOfCycle_iff hy).trans c.le_cycle_iff

lemma year_lt_iff [c.Runs] {t y} (hy : 0 < y) :
    c.year t < y ↔ t < c.startTime y :=
  lt_iff_lt_of_le_iff_le (c.le_year_iff hy)

lemma year_eq_iff [c.Runs] {t y} :
    c.year t = y ↔ (0 < y → c.startTime y ≤ t) ∧ t < c.startTime (y + 1) := by
  rw [← c.year_lt_iff (Nat.succ_pos y)]
  simp +contextual only [← c.le_year_iff]
  omega

lemma year_monotone : Monotone c.year :=
  c.yearOfCycle_monotone.comp c.cycle_monotone

lemma year_startTime [c.Runs] (y) : c.year (c.startTime y) = y :=
  c.year_eq_iff.mpr ⟨fun _ => le_rfl, c.startTime_strictMono (Nat.lt_succ_self _)⟩

lemma startTime_le [c.Runs] {t} (hy : 0 < c.year t) : c.startTime (c.year t) ≤ t :=
  (c.le_year_iff hy).mp le_rfl

lemma lt_startTime_succ [c.Runs] (t) : t < c.startTime (c.year t + 1) :=
  (c.year_lt_iff (Nat.succ_pos _)).mp (Nat.lt_succ_self _)

lemma year_time (i) : c.year (c.time i) = c.yearOfCycle i := by rw [year, cycle_time]

/-! ## Writes and checks -/

lemma stackCycle_lt_write (k) : c.stackCycle k < c.write k :=
  lt_add_of_pos_right _ (mul_pos (mul_pos (by decide) (Int.natCast_pos.mpr c.r_pos))
    (Int.natCast_pos.mpr (c.slip_pos _)))

lemma write_lt_check (k) : c.write k < c.check k := by
  unfold write check
  gcongr
  · exact Int.natCast_pos.mpr (c.slip_pos _)
  · exact Int.natCast_pos.mpr c.r_pos
  · decide

lemma check_lt_stackCycle (k) : c.check k < c.stackCycle (k + 1) := by
  rw [check, stackCycle_add_one, stackCycles, stackAtoms, Int.natCast_mul, Int.natCast_mul]
  gcongr
  · exact Int.natCast_pos.mpr (c.slip_pos _)
  · exact Int.natCast_pos.mpr c.r_pos
  · decide

lemma stackOfCycle_write (k) : c.stackOfCycle (c.write k) = k :=
  c.stackOfCycle_eq_iff.mpr ⟨(c.stackCycle_lt_write k).le,
    (c.write_lt_check k).trans (c.check_lt_stackCycle k)⟩

lemma stackOfCycle_check (k) : c.stackOfCycle (c.check k) = k :=
  c.stackOfCycle_eq_iff.mpr
    ⟨((c.stackCycle_lt_write k).trans (c.write_lt_check k)).le, c.check_lt_stackCycle k⟩

lemma write_strictMono : StrictMono c.write := by
  intro k l h
  exact lt_of_not_ge fun e => h.not_ge (by
    simpa only [stackOfCycle_write] using c.stackOfCycle_monotone e)

lemma check_strictMono : StrictMono c.check := by
  intro k l h
  exact lt_of_not_ge fun e => h.not_ge (by
    simpa only [stackOfCycle_check] using c.stackOfCycle_monotone e)

/-! ## Steps and ticks -/

lemma step_zero (y) : c.step y 0 = c.start y := by rw [step, zero_mul, add_zero]

lemma step_add (y a b) : c.step y (a + b) = c.step y a + b * c.macroCycles y := by
  rw [step, add_mul, ← add_assoc, step]

lemma step_add_one (y a) : c.step y (a + 1) = c.step y a + c.macroCycles y := by
  rw [step_add, one_mul]

lemma step_yearMacros (y) : c.step y (c.yearMacros y) = c.start (y + 1) := by
  rw [step, start_succ, yearCycles, Int.natCast_mul]

lemma step_strictMono (y) : StrictMono (c.step y) :=
  fun _ _ h => add_lt_add_right
    (mul_lt_mul_of_pos_right h (Int.natCast_pos.mpr (c.macroCycles_pos y))) _

lemma step_eq [c.Runs] {y} {a : ℤ} (ha : 0 ≤ a) (ha' : a ≤ c.yearMacros y) :
    c.step y a = c.macroCycle (c.startMacro y + a) := by
  rw [c.macroCycle_on (y := y), add_sub_cancel_left, step]
  · exact fun _ => le_add_of_nonneg_right ha
  · rw [startMacro_succ]
    exact add_le_add_right ha' _

lemma start_lt_send (y) : c.start y < c.send y := by
  rw [send, ← step_zero]
  exact c.step_strictMono y (Int.natCast_pos.mpr (c.beforeSend_pos y))

lemma land_lt_start (y) : c.land y < c.start y := by
  rw [land, ← step_zero]
  exact c.step_strictMono y (neg_neg_of_pos (Int.natCast_pos.mpr (c.prep_pos y)))

lemma land_succ (y) :
    c.land (y + 1) = c.send y + c.macroCycles y + c.macroCycles (y + 1) := by
  have h := congrArg (fun n : ℕ => (n : ℤ)) (c.prep_add_one (y + 1))
  beta_reduce at h
  rw [Nat.add_sub_cancel, Int.natCast_add, Int.natCast_one, Int.natCast_mul] at h
  rw [land, step, eq_sub_of_add_eq h, send, step, start_succ, yearCycles, yearMacros, afterSend]
  push_cast
  ring

lemma send_lt_land (y) : c.send y < c.land (y + 1) := by
  rw [land_succ]
  exact lt_add_of_lt_of_nonneg
    (lt_add_of_pos_right _ (Int.natCast_pos.mpr (c.macroCycles_pos y))) (Int.natCast_nonneg _)

lemma tick_zero (y) : c.tick y 0 = c.land y := by
  rw [tick, Int.natCast_zero, zero_sub, land]

lemma tick_prep (y) : c.tick y (c.prep y) = c.start y := by rw [tick, sub_self, step_zero]

lemma tick_prep_add (y i) : c.tick y (c.prep y + i) = c.step y i := by
  rw [tick, Int.natCast_add, add_sub_cancel_left]

lemma tick_succ (y i) : c.tick y (i + 1) = c.tick y i + c.macroCycles y := by
  rw [tick, Int.natCast_add, Int.natCast_one, add_sub_right_comm, step_add_one, tick]

lemma tick_strictMono (y) : StrictMono (c.tick y) :=
  fun _ _ h => c.step_strictMono y (sub_lt_sub_right (Int.ofNat_lt.mpr h) _)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Calendar
