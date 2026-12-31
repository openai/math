module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloCalendar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Scheduler

/-!
# Unfolding the calendar

* Running years (`Calendar.Run`), reading the calendar parameters in `K`
  (`Calendar.link`), shifting.
* Year zero independently of the choice of play (`Dawn.raw`,
  `Dawn.slip`). This also gives us the calendar in use before all
  parameters have been decided upon. See `Calendar.dawn`.
* Desk arithmetic on days and ages.

The arithmetic of widths and time meshes is treated separately.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

open Ultra ZoomCalc Stage Desk

/-! ## Raw bounds -/

theorem m_lt_one [Request] [Design] [Moment] : m < 1 :=
  m_lt_M.trans (M_lt_h.trans (h_lt_d.trans d_lt_one))

namespace Almanac

abbrev UnitBound (x : ℝ) := 0 ≤ x ∧ x ≤ 1

private theorem unit_one : UnitBound 1 := ⟨zero_le_one, le_rfl⟩

private theorem unit_mul {x y : ℝ} (a : UnitBound x) (b : UnitBound y) : UnitBound (x*y) :=
  ⟨mul_nonneg a.1 b.1,
   (mul_le_mul_of_nonneg_left b.2 a.1).trans ((mul_one _).le.trans a.2)⟩

private theorem unit_inv {x : ℝ} (a : 1 ≤ x) : UnitBound x⁻¹ :=
  ⟨inv_nonneg.mpr (zero_le_one.trans a), inv_le_one_of_one_le₀ a⟩

private theorem unit_div {x y : ℝ} (a : UnitBound x) (b : 1 ≤ y) : UnitBound (x/y) :=
  (div_eq_mul_inv x y).symm ▸ unit_mul a (unit_inv b)

theorem refined_ge (x y : ℝ) (h : 0 ≤ x) : x ≤ refined x y :=
  le_mul_of_one_le_right h (one_le_pow₀ (by norm_num))

variable [Request] [Design] [Block] [UIdx]

private theorem unit_d (n : ℕ) : UnitBound (d ^ n) :=
  ⟨pow_nonneg d_pos.le _, pow_le_one₀ d_pos.le d_lt_one.le⟩

private theorem unit_m {p : ℝ} (h : 0 ≤ p) : UnitBound (m ^ p) :=
  ⟨Real.rpow_nonneg m_pos.le _, Real.rpow_le_one m_pos.le m_lt_one.le h⟩

variable [Forecast]

private theorem unit_deep (z : Mark) : UnitBound (deep z) := by
  unfold deep
  split
  · exact unit_d _
  · exact unit_inv (Mark.one_lt_X _).le

variable [AlmanacTables]

private theorem unit_wide (z : Mark) : UnitBound (wide z) := by
  unfold wide
  split
  · exact unit_d _
  split
  · exact ⟨m_pos.le, m_lt_one.le⟩
  split
  · exact unit_mul
      ⟨(unit_m (by norm_num)).1.trans AlmanacTables.gap_bounds.1,
        AlmanacTables.gap_bounds.2.trans (unit_m (by norm_num)).2⟩ (unit_d _)
  · exact unit_inv (Mark.one_lt_X _).le

variable [Bell]

omit [Forecast] in
theorem base_ge (l : Lane) (i : ℤ) : 1 ≤ base l i := by
  unfold base
  split
  · exact one_le_mul_of_one_le_of_one_le Bell.den_bounds.1 AlmanacTables.multiple_bounds.1
  · exact le_rfl

variable (l : Lane) (z : Mark)

omit [Forecast] in
theorem refined_base_ge (i : ℤ) (y : ℝ) : 1 ≤ refined (base l i) y :=
  (base_ge ..).trans (refined_ge _ _ (zero_le_one.trans (base_ge ..)))

private theorem unit_fine : UnitBound (fine l z) := unit_inv (refined_base_ge ..)

private theorem unit_merged : UnitBound (merged l z) := by
  unfold merged
  split
  · exact unit_div (unit_fine ..) Bell.den_bounds.1
  · exact unit_fine ..

private theorem unit_inherited : UnitBound (inherited l z) := by
  dsimp only [inherited]
  split
  · exact unit_one
  split
  · exact unit_div (unit_merged ..) AlmanacTables.multiple_bounds.1
  · exact unit_merged ..

structure Bounds (a : Almanac ℝ) : Prop where
  inherited : UnitBound a.time.inherited
  coarse : UnitBound a.time.coarse
  fine : UnitBound a.time.fine
  slow : UnitBound a.time.slow
  merged : UnitBound a.time.merged
  wide : UnitBound a.width.wide
  past : UnitBound a.width.past
  narrow : UnitBound a.width.narrow
  deep : UnitBound a.width.deep
  finer : UnitBound a.width.finer
  pole : UnitBound a.width.pole
  twin : UnitBound a.width.twin

theorem bounds : Bounds (make l z) := by
  have us : UnitBound (if l = .main ∧ z.i = 0 then Bell.slow else 0) := by
    split
    · exact ⟨(sq_nonneg _).trans Bell.slow_bounds.1,
        Bell.slow_bounds.2.trans (unit_m (by norm_num)).2⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have uc : UnitBound (coarse l z) := unit_inv (refined_base_ge ..)
  unfold make widths
  split
  · refine ⟨unit_inherited .., uc, unit_fine .., us, unit_merged ..,
      unit_wide .., unit_wide .., unit_wide .., unit_deep .., unit_deep .., ?_, ?_⟩
    · dsimp only; split
      · exact unit_d _
      · exact unit_inv (one_le_pow₀ (Mark.one_lt_X _).le)
    · dsimp only; split <;> exact unit_inv (one_le_pow₀ (Mark.one_lt_X _).le)
  · exact ⟨unit_inherited .., uc, unit_fine .., us, unit_merged ..,
      unit_one, unit_one, unit_one, unit_one, unit_one, unit_one, unit_one⟩

end Almanac

/-! ## Reading -/

namespace Calendar

theorem readFinite_eq {α : Type} [Inhabited α] [Finite α] (x : Hy α) :
    Ev (x = readFinite x) := by
  have h : ∃ a, Ev (x = a) :=
    std_zero_iff.mp (Std.of_mem_finite (.const Set.univ)
      (.of_forall (Set.finite_univ)) (.of_forall (Set.mem_univ _)))
  rw [readFinite, dite_eq_left h]
  exact h.choose_spec

private theorem read_unit [Zoom] {x : Hy ℝ} (h : ∀ [UIdx], Almanac.UnitBound x) :
    Reads (K.of x) x :=
  ((Moderate.const 1).of_bound (.of_le (.of_forall h.1) (.of_forall h.2))).reads

variable [Request] [Design] [Forecast] [Block] [Zoom] [Desk] [Calendar] [Bell] [AlmanacTables]

theorem bounds (i : ℤ) [UIdx] : Almanac.Bounds (raw i) :=
  @Almanac.bounds _ _ _ world _ _ _ lane (here.shift i)

/-- Reading any year. -/
theorem link (i : ℤ) : (slip i).toAlmanac.Link (raw i) where
  page := page_shift i
  X := (Reads.mon _).congr ((X_shift i).mono (fun h => h.symm))
  oldPage := by
    filter_upwards [page_shift (i-1)] with u h
    rw [sub_eq_add_neg, Mark.shift_add] at h
    exact h
  oldX := (Reads.mon _).congr (by
    filter_upwards [X_shift (i-1)] with u h
    rw [sub_eq_add_neg, Mark.shift_add] at h
    exact h.symm)
  age := readFinite_eq _
  odd := readFinite_eq _
  time := {
    inherited := read_unit (bounds i).inherited
    coarse := read_unit (bounds i).coarse
    fine := read_unit (bounds i).fine
    slow := read_unit (bounds i).slow
    merged := read_unit (bounds i).merged }
  width := {
    wide := read_unit (bounds i).wide
    past := read_unit (bounds i).past
    narrow := read_unit (bounds i).narrow
    deep := read_unit (bounds i).deep
    finer := read_unit (bounds i).finer
    pole := read_unit (bounds i).pole
    twin := read_unit (bounds i).twin }

end Calendar

private theorem const_congr {α : Type} {a : α} {r s : Hy α}
    (ha : Ev (r = a)) (e : Ev (r = s)) : Ev (s = a) :=
  (ha.and e).mono (fun h => h.2.symm.trans h.1)

private theorem const_uniq {α : Type} {a b : α} {r : Hy α}
    (ha : Ev (r = a)) (hb : Ev (r = b)) : a = b :=
  ev_const.mp ((ha.and hb).mono (fun h => h.1.symm.trans h.2))

namespace Spacing
variable {R : Type}

theorem eq {a b : Spacing R}
    (hinherited : a.inherited = b.inherited)
    (hcoarse : a.coarse = b.coarse)
    (hfine : a.fine = b.fine)
    (hslow : a.slow = b.slow)
    (hmerged : a.merged = b.merged) :
    a = b := by
  cases a; cases b
  dsimp only at *
  subst_vars; rfl

variable [Zoom] {a b : Spacing K} {r s : Hy (Spacing ℝ)}

theorem Link.congr (ha : a.Link r) (e : Ev (r = s)) : a.Link s where
  inherited := ha.inherited.congr (e.mono (congrArg Spacing.inherited))
  coarse := ha.coarse.congr (e.mono (congrArg Spacing.coarse))
  fine := ha.fine.congr (e.mono (congrArg Spacing.fine))
  slow := ha.slow.congr (e.mono (congrArg Spacing.slow))
  merged := ha.merged.congr (e.mono (congrArg Spacing.merged))

theorem Link.uniq (ha : a.Link r) (hb : b.Link r) : a = b :=
  Spacing.eq
    (ha.inherited.uniq hb.inherited)
    (ha.coarse.uniq hb.coarse)
    (ha.fine.uniq hb.fine)
    (ha.slow.uniq hb.slow)
    (ha.merged.uniq hb.merged)

end Spacing

namespace Swatch
variable {R : Type}

theorem eq {a b : Swatch R}
    (hwide : a.wide = b.wide)
    (hpast : a.past = b.past)
    (hnarrow : a.narrow = b.narrow)
    (hdeep : a.deep = b.deep)
    (hfiner : a.finer = b.finer)
    (hpole : a.pole = b.pole)
    (htwin : a.twin = b.twin) :
    a = b := by
  cases a; cases b
  dsimp only at *
  subst_vars; rfl

variable [Zoom] {a b : Swatch K} {r s : Hy (Swatch ℝ)}

theorem Link.congr (ha : a.Link r) (e : Ev (r = s)) : a.Link s where
  wide := ha.wide.congr (e.mono (congrArg Swatch.wide))
  past := ha.past.congr (e.mono (congrArg Swatch.past))
  narrow := ha.narrow.congr (e.mono (congrArg Swatch.narrow))
  deep := ha.deep.congr (e.mono (congrArg Swatch.deep))
  finer := ha.finer.congr (e.mono (congrArg Swatch.finer))
  pole := ha.pole.congr (e.mono (congrArg Swatch.pole))
  twin := ha.twin.congr (e.mono (congrArg Swatch.twin))

theorem Link.uniq (ha : a.Link r) (hb : b.Link r) : a = b :=
  Swatch.eq
    (ha.wide.uniq hb.wide)
    (ha.past.uniq hb.past)
    (ha.narrow.uniq hb.narrow)
    (ha.deep.uniq hb.deep)
    (ha.finer.uniq hb.finer)
    (ha.pole.uniq hb.pole)
    (ha.twin.uniq hb.twin)

end Swatch

namespace Almanac
variable [Request] [Design] [Forecast] {R : Type}

theorem eq {a b : Almanac R}
    (hpage : a.page = b.page)
    (hX : a.X = b.X)
    (holdPage : a.oldPage = b.oldPage)
    (holdX : a.oldX = b.oldX)
    (hage : a.age = b.age)
    (hodd : a.odd = b.odd)
    (htime : a.time = b.time)
    (hwidth : a.width = b.width) :
    a = b := by
  cases a; cases b
  dsimp only at *
  subst_vars; rfl

variable [Zoom] {a b : Almanac K} {r s : Hy (Almanac ℝ)}

theorem Link.congr (ha : a.Link r) (e : Ev (r = s)) : a.Link s where
  page := const_congr ha.page (e.mono (congrArg Almanac.page))
  X := ha.X.congr (e.mono (congrArg Almanac.X))
  oldPage := const_congr ha.oldPage (e.mono (congrArg Almanac.oldPage))
  oldX := ha.oldX.congr (e.mono (congrArg Almanac.oldX))
  age := const_congr ha.age (e.mono (congrArg Almanac.age))
  odd := const_congr ha.odd (e.mono (congrArg Almanac.odd))
  time := ha.time.congr (e.mono (congrArg Almanac.time))
  width := ha.width.congr (e.mono (congrArg Almanac.width))

theorem Link.uniq (ha : a.Link r) (hb : b.Link r) : a = b :=
  Almanac.eq
    (const_uniq ha.page hb.page)
    (ha.X.uniq hb.X)
    (const_uniq ha.oldPage hb.oldPage)
    (ha.oldX.uniq hb.oldX)
    (const_uniq ha.age hb.age)
    (const_uniq ha.odd hb.odd)
    (ha.time.uniq hb.time)
    (ha.width.uniq hb.width)

end Almanac

variable [Request] [Design] [Forecast]

/-- Canonical exponents. -/
structure Slip.Normal [Zoom] (a : Slip) : Prop where
  X : a.X = mon (-a.x)
  oldX : a.oldX = mon (-a.old)
  fees : a.fee = Calendar.fees a.width

theorem Slip.Normal.uniq [Zoom] {a b : Slip} (ha : a.Normal) (hb : b.Normal)
    (e : a.toAlmanac = b.toAlmanac) : a = b := by
  have hx : a.x = b.x := by
    apply neg_injective; apply mon_strictAnti.injective
    rw [← ha.X, ← hb.X, e]
  have ho : a.old = b.old := by
    apply neg_injective; apply mon_strictAnti.injective
    rw [← ha.oldX, ← hb.oldX, e]
  have hf : a.fee = b.fee := by rw [ha.fees, hb.fees, e]
  cases a; cases b
  dsimp only at e hx ho hf
  subst_vars; rfl

/-! ## Years of a run -/

variable [Block]

namespace Calendar

variable [Zoom] [Desk] [Calendar]

theorem normal [Bell] [AlmanacTables] (i : ℤ) : (slip i).Normal := ⟨rfl, rfl, rfl⟩

/-- The year at the given offset is included in the run. -/
@[expose] def Run (i : ℤ) : Prop := Ev (0 ≤ here.i + i)

variable {i j : ℤ}

/-- It suffices to have nonnegative offset. -/
theorem run (hi : 0 ≤ i) : Run i := stage.mono (fun h => add_nonneg h hi)

theorem today : Run 0 := run le_rfl

theorem initial (h : ¬ Late) : Initial := Desk.initial h first

omit [Block] [Calendar] in
theorem Run.mono (hi : Run i) (h : i ≤ j) : Run j :=
  Ev.mono hi (fun a => a.trans (by omega))

omit [Block] [Calendar] in
theorem Run.next (hi : Run i) : Run (i+1) := hi.mono (by omega)

@[expose, instance_reducible] def shift (hi : Run i) :
    @Calendar _ _ _ _ _ (Desk.shift i) :=
  @Calendar.mk _ _ _ _ _ (Desk.shift i) lane world hi start first
    (fun h => zoom (fun hl => h (hl.shift i)))
    (fun h => actual (fun hl => h (hl.shift i)))

variable [Bell] [AlmanacTables]

theorem raw_shift (hi : Run i) (j : ℤ) :
    @raw _ _ _ _ _ (Desk.shift i) (shift hi) _ _ j =
    @raw _ _ _ _ _ _ _ _ _ (i+j) := by
  funext u
  unfold raw
  rw [Mark.shift_add]
  rfl

theorem slip_shift (hi : Run i) (j : ℤ) :
    @slip _ _ _ _ _ (Desk.shift i) (shift hi) _ _ j = slip (i+j) := by
  apply (@normal _ _ _ _ _ (Desk.shift i) (shift hi) _ _ j).uniq (normal _)
  have h := @link _ _ _ _ _ (Desk.shift i) (shift hi) _ _ j
  rw [raw_shift] at h
  exact h.uniq (link _)

theorem age_eq (i : ℤ) :
    Ev ((slip i).age.val = min (here.i + i).toNat 31) :=
  (link i).age.mono (fun h => congrArg Fin.val h.symm)

theorem odd_eq (i : ℤ) :
    Ev ((slip i).odd = decide ((here.i+i) % 2 = 1)) :=
  (link i).odd.mono (fun h => h.symm)

theorem Run.year (hi : Run i) (h : (slip i).age.val < 31) :
    Ev (here.i + i = (slip i).age.val) :=
  (Ev.and hi (age_eq i)).mono (by intro u a; omega)

theorem Run.early (hi : Run i) (h : (slip i).age.val < 31) : ¬ Late := by
  intro hl
  obtain ⟨u, a, b⟩ := ((hi.year h).and (hl (31-i))).exists_point
  omega

theorem Run.start (hi : Run i) (h : (slip i).age = 0) :
    Ev (here.i + i = 0) := by
  have a := hi.year (h ▸ by decide)
  rwa [h] at a

theorem Run.age_next (hi : Run i) :
    (slip (i+1)).age.val = min ((slip i).age.val + 1) 31 := by
  obtain ⟨u, a, b, c⟩ := (Ev.and hi ((age_eq i).and (age_eq (i+1)))).exists_point
  omega

theorem odd_next (i : ℤ) :
    (slip (i+1)).odd = !(slip i).odd := by
  obtain ⟨u, a, b⟩ := ((odd_eq i).and (odd_eq (i+1))).exists_point
  rw [a, b, ← decide_not]
  exact decide_eq_decide.mpr (by omega)

theorem Run.prev (hi : Run i) (h : (slip i).age ≠ 0) : Run (i-1) := by
  have hp : (slip i).age.val ≠ 0 := fun e => h (Fin.ext e)
  exact (Ev.and hi (age_eq i)).mono (by intro u a; omega)

end Calendar

/-! ## First-year independence -/

namespace Stage.Play
variable [Play]

@[expose, instance_reducible] def calendar (l : Lane) (i : ℤ) (hi : 0 ≤ i) :
    @Calendar _ _ _ _ _ (desk l i) :=
  @Calendar.mk _ _ _ _ _ (desk l i)
    l (fun [u : UIdx] => u)
    (ev_const.mpr hi)
    (.of_forall rfl)
    (.of_forall first)
    (fun _ => rfl)
    (fun _ => rfl)

end Stage.Play

omit [Forecast] in
theorem m_inv_ge_two [UIdx] : 2 ≤ m⁻¹ := by
  have ht : 1 ≤ -Real.log d := by simpa only [pow_zero] using! Block.tiny.log (Nat.zero_le _)
  have ht' := Real.log_le_sub_one_of_pos (inv_pos.mpr d_pos)
  rw [Real.log_inv] at ht'
  have hd : m ≤ d := (m_lt_M.trans (M_lt_h.trans h_lt_d)).le
  exact le_trans (by linarith only [ht, ht']) (inv_anti₀ m_pos hd)

omit [Forecast] in
theorem dummy_den [UIdx] :
    1 ≤ (⌈m⁻¹⌉₊ : ℝ) ∧ (⌈m⁻¹⌉₊ : ℝ) ≤ (m^2)⁻¹ := by
  rw [← inv_pow]
  refine ⟨((show (1:ℝ) ≤ 2 from by norm_num).trans m_inv_ge_two).trans (Nat.le_ceil _),
    (Nat.ceil_lt_add_one (inv_nonneg.mpr m_pos.le)).le.trans ?_⟩
  have h := mul_le_mul_of_nonneg_right m_inv_ge_two (inv_nonneg.mpr m_pos.le)
  linarith only [m_inv_ge_two, h]

omit [Forecast] in
theorem dummy_den_pos [UIdx] : 0 < (⌈m⁻¹⌉₊ : ℝ) := zero_lt_one.trans_le dummy_den.1

@[instance_reducible, expose] def Bell.dummy : Bell where
  den := fun [_] => (⌈m⁻¹⌉₊ : ℝ)
  slow := fun [_] => (⌈m⁻¹⌉₊ : ℝ)⁻¹
  int := ⟨⌈m⁻¹⌉₊, (Int.cast_natCast _).symm⟩
  int_mul := ⟨1, by rw [Int.cast_one, inv_mul_cancel₀ dummy_den_pos.ne']⟩
  den_bounds := ⟨dummy_den.1, dummy_den.2.trans (by
    rw [← inv_pow, ← inv_pow]
    exact pow_le_pow_right₀ (one_le_inv₀ m_pos |>.mpr m_lt_one.le) (by decide))⟩
  slow_bounds := by
    intro u
    refine ⟨?_, ?_⟩
    · simpa using inv_anti₀ dummy_den_pos dummy_den.2
    · have h := inv_anti₀ (inv_pos.mpr m_pos) (Nat.le_ceil _)
      rw [inv_inv] at h
      exact h.trans (((Real.rpow_one _).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_ge m_pos m_lt_one.le (by norm_num))))

@[instance_reducible, expose] def AlmanacTables.dummy : AlmanacTables where
  multiple := 1
  gap := m ^ (2.2 : ℝ)
  multiple_bounds :=
    ⟨le_rfl, (one_le_inv₀ (pow_pos m_pos _)).mpr (pow_le_one₀ m_pos.le m_lt_one.le)⟩
  int := ⟨1, Int.cast_one.symm⟩
  gap_bounds :=
    ⟨le_rfl, Real.rpow_le_rpow_of_exponent_ge m_pos m_lt_one.le (by norm_num)⟩

namespace Dawn
open Calendar

/-- An arbitrary schedule to give us a desk for the first year. -/
@[instance_reducible] def fallback : Play :=
  (Scheduler.play [] []).choose

@[expose, instance_reducible] def desk (l : Lane) : Desk :=
  letI := fallback
  Play.desk l 0

@[expose, instance_reducible] def calendar (l : Lane) :
    letI := desk l
    Calendar :=
  letI := fallback
  Play.calendar l 0 le_rfl

instance compact (l : Lane) : @Compact _ _ _ _ (desk l) :=
  letI := fallback
  Play.isCompact l 0

variable [Bell]

@[expose] def raw (l : Lane) : Hy (Almanac ℝ) :=
  fun [_] =>
  letI := desk l
  letI := calendar l
  letI := AlmanacTables.dummy
  Calendar.raw 0

/-- Canonical first year. For its use:
```
letI := Dawn.desk l
letI := Dawn.calendar l
letI := AlmanacTables.dummy
-- now Calendar.slip 0 is Dawn.slip l
```
-/
@[expose, instance_reducible] def slip (l : Lane) : Slip :=
  letI := desk l
  letI := calendar l
  letI := AlmanacTables.dummy
  Calendar.slip 0

theorem link (l : Lane) : (slip l).toAlmanac.Link (raw l) := by
  let := desk l
  let := calendar l
  let := AlmanacTables.dummy
  exact Calendar.link 0

theorem normal (l : Lane) : (slip l).Normal := by
  let := desk l
  let := calendar l
  let := AlmanacTables.dummy
  exact Calendar.normal 0

theorem age (l : Lane) : (slip l).age = 0 := by
  obtain ⟨u, hu⟩ := (link l).age.exists_point
  exact hu.symm

end Dawn

variable [Bell]

namespace Almanac
variable [UIdx]

/-- Explicit first-year parameters. -/
@[expose] def opening (l : Lane) : Almanac ℝ where
  page := firstMenu
  X := l.start
  oldPage := firstMenu
  oldX := l.start ^ (firstMenu.ratio : ℝ)⁻¹
  age := 0
  odd := false
  time :=
    let y := l.start ^ firstMenu.ratio
    let a := (refined 1 (y ^ (3 * firstMenu.v 232.2)))⁻¹
    let c := (refined 1 (y ^ (2000 / (firstMenu.v 232.4 : ℝ))))⁻¹
    ⟨1, c, a, if l = .main then Bell.slow else 0,
      if l = .main then a / Bell.den else a⟩
  width :=
    if l = .main then
      ⟨d ^ s 274, d ^ s 273, d ^ s 278, d ^ s 640, d ^ s 644, d ^ s 299,
        (l.start ^ c 78)⁻¹⟩
    else ⟨1,1,1,1,1,1,1⟩

theorem make_zero [AlmanacTables] {l : Lane} {z : Mark} (hz : z.i = 0)
    (hst : z.book.start = l.start)
    (hf : z.book.sched.page 0 = firstMenu)
    (hs : z.book.speed = Menu.ratio) :
    make l z = opening l := by
  have hpage : z.page = firstMenu := by rw [Mark.page, hz, hf]
  have hX : z.X = l.start := by rw [Mark.X, hz, Album.X_zero, hst]
  have hprev : (z.shift (-1)).page = firstMenu :=
    (z.book.sched.frozen (z.i + -1) (by omega)).trans hf
  have hs' : (z.shift (-1)).book.speed = Menu.ratio := hs
  have hF : z.F = l.start ^ firstMenu.ratio := by
    rw [Mark.F_eq, Mark.stride, hX, hs, hpage]
  unfold make opening
  refine Almanac.eq hpage hX hprev ?_ ?_ ?_ ?_ ?_
  · dsimp only
    rw [Mark.X_eq, ← Mark.X_shift_one, neg_add_cancel, Mark.shift_zero,
      Mark.stride, hX, hs', hprev]
  · apply Fin.ext; dsimp only; rw [hz]; rfl
  · dsimp only; rw [hz]; rfl
  · dsimp only
    simp only [spacings, inherited, coarse, merged, fine, base, hz, hpage, hF,
      le_refl, lt_self_iff_false, and_false, and_true, ↓reduceIte]
  · dsimp only
    unfold widths
    split
    · norm_num only [wide, deep, Mark.shift, hz, hX]
      simp only [↓reduceIte]
    · rfl

end Almanac

namespace Dawn

theorem opening (l : Lane) [UIdx] : raw l = Almanac.opening l := by
  let := fallback
  let := AlmanacTables.dummy
  -- offset selects first mark
  change Almanac.make l (Play.mark l 0) = _
  exact Almanac.make_zero rfl rfl Play.first rfl

theorem raw_disk (id : DiskID) [u : UIdx] :
    raw (.disk id) = @raw _ _ _ _ Bell.dummy (.disk id) u := by
  rw [opening, @opening _ _ _ _ Bell.dummy]
  have hd : Lane.disk id ≠ .main := nofun
  simp only [Almanac.opening, ite_eq_right hd]

theorem slip_disk (id : DiskID) :
    slip (.disk id) = @slip _ _ _ _ Bell.dummy (.disk id) :=
  (normal _).uniq (@normal _ _ _ _ Bell.dummy _)
    (((link _).congr (.of_forall (raw_disk id))).uniq (@link _ _ _ _ Bell.dummy _))

end Dawn

variable [AlmanacTables]

theorem Stage.Play.almanac_zero [Play] (l : Lane) [UIdx] (env : Bus) :
    (input l env 0).almanac = Dawn.raw l := by
  rw [Dawn.opening]
  exact Almanac.make_zero (z := mark l 0) rfl rfl Play.first rfl

namespace Calendar
variable [Desk] [Calendar] [Compact]

-- Here the zoom is `Block.zoom`.

theorem dawn_raw {i : ℤ} (hi : Run i) (h : (slip i).age = 0) :
    Ev (raw i = Dawn.raw lane) := by
  have he := hi.early (h ▸ by decide)
  filter_upwards [hi.start h, start, first, speed_eq] with u h0 st f s
  rw [Dawn.opening]
  unfold raw
  rw [actual he]
  rw [actual he] at st
  exact Almanac.make_zero h0 st f (s.trans Compact.compact)

/-- At the beginning. For specialization from arbitrary zoom,
`have := Calendar.zoom (hi.early (h ▸ by decide)); subst z`. -/
theorem dawn {i : ℤ} (hi : Run i) (h : (slip i).age = 0) :
    slip i = Dawn.slip lane :=
  (normal _).uniq (Dawn.normal _) (((link _).congr (dawn_raw hi h)).uniq (Dawn.link _))

end Calendar

namespace Stage.Scenario
variable [Script] [Zoom] [Desk] [Compact] [Scenario]

theorem link (i : ℤ) :
    letI := calendar
    (Calendar.slip i).toAlmanac.Link (point.shift i).almanac :=
  letI := calendar
  Calendar.link i

theorem link_here :
    letI := calendar
    (Calendar.slip 0).toAlmanac.Link point.almanac :=
  letI := calendar
  (link 0).congr (.of_forall (by
    intro u
    rw [Input.shift, Mark.shift_zero]))

end Stage.Scenario

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
