module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Menu
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBasePrice

/-!
# Stages of an infinite iteration

Schedule and frequency conventions as used for both exterior iterations,
compact (ADS `dstations`, `par`) and outer. In particular:

* `Schedule` has a slowly increasing path of menus, and a separate
  readiness counter. `Album` adds the frequency information.
* `Mark` marks one stage. Fields `.X`, `.F` are the old and new frequencies.
  Indices are integers so we can always look to neighbors on either side;
  the run starts at 0.
* The single-step proofs take place in the ultrapower.
  See `Desk`, where in particular we work at unlimited readiness,
  old frequency a fixed power of the zoom, and a fixed menu.
  The lemmas here include invariance under passing to a neighboring stage,
  and some controls in a "late" regime, when the index is unlimited.
* This file doesn't build schedules meeting particular requirements;
  see the scheduling lemmas later.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

open Filter Ultra ZoomCalc

variable [Request] [Design] [Forecast]

/-- Data shared among iterations that have to be synchronized. -/
structure Schedule where
  page : ℤ → Menu
  next (i : ℤ) : (page i).Next (page (i+1))
  grow {q : ℚ} : Menu.Fine q → Tendsto (fun i => (page i).v q) atTop atTop
  ready : ℤ → ℕ
  ready_mono : Monotone ready
  ready_next (i : ℤ) : ready (i+1) ≤ ready i + 1
  ready_grow : Tendsto ready atTop atTop
  ready_left (i : ℤ) : i ≤ 0 → ready i = ready 0
  frozen (i : ℤ) : i ≤ ready i → page i = page 0

omit [Request] [Design] [Forecast] in
private theorem gradual (f : ℤ → ℕ) (hm : Monotone f)
    (hd : ∀ i : ℤ, f (i+1) ≤ f i + 1) (i j : ℤ) :
    f j ≤ f i + (j-i).toNat := by
  rcases le_total i j with h | h
  · induction j, h using Int.leInduction with
    | base => exact Nat.le_add_right ..
    | succ j hj ih =>
      exact (hd j).trans ((Nat.succ_le_succ ih).trans (by omega))
  · exact (hm h).trans (Nat.le_add_right ..)

namespace Schedule

variable (t : Schedule)

theorem page_mono : Monotone (fun i => (t.page i).v) :=
  monotone_int_of_le_succ (fun i => (t.next i).le)

theorem page_le (i j : ℤ) (q : ℚ) :
    (t.page j).v q ≤ (t.page i).v q + (j-i).toNat :=
  gradual _ (fun _ _ h => t.page_mono h q) (fun i => (t.next i).small q) i j

theorem ready_le (i j : ℤ) : t.ready j ≤ t.ready i + (j-i).toNat :=
  gradual _ t.ready_mono t.ready_next i j

end Schedule

/-! ### Frequency levels -/

structure Album where
  sched : Schedule
  speed : Menu → ℕ
  one_lt_speed (p : Menu) : 1 < speed p
  start : ℝ
  one_lt_start : 1 < start

namespace Album

variable (a : Album)

abbrev stride (i : ℤ) : ℕ := a.speed (a.sched.page i)

theorem one_lt_stride (i : ℤ) : 1 < a.stride i := a.one_lt_speed _

theorem stride_pos (i : ℤ) : 0 < a.stride i := Nat.zero_lt_one.trans (a.one_lt_stride i)

/-- Old frequency at each stage. The recurrence extends to negative
indices, so still unlimited at any standard offset from an unlimited
stage (at fixed neighboring menus). -/
def X (i : ℤ) : ℝ :=
  Int.inductionOn' (motive := fun _ => ℝ) i 0 a.start
    (fun k _ x => x ^ (a.stride k))
    (fun k _ x => x ^ (a.stride (k-1) : ℝ)⁻¹)

theorem X_zero : a.X 0 = a.start :=
  Int.inductionOn'_self

private theorem X_up (i : ℤ) (hi : 0 ≤ i) :
    a.X (i+1) = (a.X i) ^ (a.stride i) :=
  Int.inductionOn'_add_one hi

private theorem X_down (i : ℤ) (hi : i ≤ 0) :
    a.X (i-1) = (a.X i) ^ (a.stride (i-1) : ℝ)⁻¹ :=
  Int.inductionOn'_sub_one hi

theorem one_lt_X (i : ℤ) : 1 < a.X i := by
  induction i using Int.inductionOn' (b := 0) with
  | zero => rw [X_zero]; exact a.one_lt_start
  | succ i hi ih =>
    rw [a.X_up i hi]
    exact one_lt_pow₀ ih (a.stride_pos _).ne'
  | pred i hi ih =>
    rw [a.X_down i hi]
    exact Real.one_lt_rpow ih (inv_pos.mpr (Nat.cast_pos.mpr (a.stride_pos _)))

theorem X_pos (i : ℤ) : 0 < a.X i := zero_lt_one.trans (a.one_lt_X i)

theorem X_add_one (i : ℤ) : a.X (i+1) = (a.X i) ^ (a.stride i) := by
  rcases le_or_gt 0 i with h | h
  · exact a.X_up i h
  have he := a.X_down (i+1) (by omega)
  rw [add_sub_cancel_right] at he
  rw [he, Real.rpow_inv_natCast_pow (a.X_pos _).le (a.stride_pos _).ne']

theorem X_strictMono : StrictMono a.X :=
  strictMono_int_of_lt_succ (by
    intro i
    rw [a.X_add_one]
    exact lt_self_pow₀ (a.one_lt_X i) (a.one_lt_stride i))

/-- Simple uniform lower bound. -/
theorem pow_le_X (i : ℤ) (n : ℕ) : (a.X i) ^ (n+1) ≤ a.X (i+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsq : a.X (i+n) * a.X (i+n) ≤ a.X (i+n+1) := by
      rw [← sq, a.X_add_one]
      exact pow_le_pow_right₀ (a.one_lt_X _).le (a.one_lt_stride _)
    rw [pow_succ, Nat.cast_succ, ← add_assoc]
    exact (mul_le_mul ih (a.X_strictMono.monotone (by omega)) (a.X_pos _).le
      (a.X_pos _).le).trans hsq

theorem start_pow_le_X {i : ℤ} {n : ℕ} (h : n ≤ i) :
    a.start ^ (n+1) ≤ a.X i := by
  rw [← a.X_zero]
  exact (a.pow_le_X 0 n).trans (a.X_strictMono.monotone (by omega))

theorem X_grow : Tendsto a.X atTop atTop := by
  refine tendsto_atTop.2 (fun x => ?_)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt x a.one_lt_start
  filter_upwards [eventually_ge_atTop (n : ℤ)] with i hi
  exact hn.le.trans ((pow_le_pow_right₀ a.one_lt_start.le (Nat.le_succ n)).trans
    (a.start_pow_le_X hi))

end Album

/-! ### Mark one stage -/

structure Mark where
  book : Album
  i : ℤ

namespace Mark

variable (z : Mark)

-- Keep these transparent to expose offsets, but not abbreviations:
-- preserving such names is useful in transfer calculations.

@[expose] def X : ℝ := z.book.X z.i
@[expose] def F : ℝ := z.book.X (z.i+1)
@[expose] def page : Menu := z.book.sched.page z.i
@[expose] def stride : ℕ := z.book.speed z.page
@[expose] def ready : ℕ := z.book.sched.ready z.i
@[expose] def shift (k : ℤ) : Mark := { z with i := z.i+k }
@[expose] def next : Mark := z.shift 1

theorem one_lt_stride : 1 < z.stride := z.book.one_lt_speed _
theorem stride_pos : 0 < z.stride := Nat.zero_lt_one.trans z.one_lt_stride

theorem one_lt_X : 1 < z.X := z.book.one_lt_X _
theorem X_pos : 0 < z.X := z.book.X_pos _
theorem one_lt_F : 1 < z.F := z.book.one_lt_X _
theorem F_pos : 0 < z.F := z.book.X_pos _

theorem F_eq : z.F = z.X ^ z.stride := z.book.X_add_one _

theorem X_eq : z.X = z.F ^ (z.stride : ℝ)⁻¹ := by
  rw [F_eq, Real.pow_rpow_inv_natCast z.X_pos.le z.stride_pos.ne']

theorem X_next : z.next.X = z.F := rfl

theorem page_next : z.page.Next z.next.page := z.book.sched.next _

theorem shift_zero : z.shift 0 = z := by simp [shift]
theorem shift_add (k l : ℤ) : z.shift (k+l) = (z.shift k).shift l := by
  simp [shift, add_assoc]

theorem X_shift_one (k : ℤ) : (z.shift (k+1)).X = (z.shift k).F := by
  rw [shift_add]; rfl

theorem page_shift_le (k l : ℤ) (q : ℚ) :
    (z.shift l).page.v q ≤ (z.shift k).page.v q + (l-k).toNat := by
  simpa only [add_sub_add_left_eq_sub] using! z.book.sched.page_le (z.i+k) (z.i+l) q

theorem ready_shift_le (k l : ℤ) :
    (z.shift l).ready ≤ (z.shift k).ready + (l-k).toNat := by
  simpa only [add_sub_add_left_eq_sub] using! z.book.sched.ready_le (z.i+k) (z.i+l)

end Mark

/-! ### Desk of a single-step calculation -/

variable [Zoom]

/-- Mark a stage in the ultrapower. We have:

* fixed menus, even at any standard offset;
* unlimited readiness;
* the frequencies are exact standard inverse powers of the zoom.
  Their (positive) exponents are called weights. E.g. if
  `xw 0` is 2 and a field has price `p` in powers of `X`,
  its price in the ZoomCalc is `2*p`.

See `Desk.of` for a constructor requiring just the offset-zero hypotheses.
When no particular zoom is needed we can also zoom to `1/X`.
-/
class Desk where
  here : Hy Mark
  rich (n : ℕ) : Ev (n ≤ here.ready)
  speedFn : Menu → ℕ
  speed_eq : Ev (here.book.speed = speedFn)
  menu : ℤ → Menu
  page_shift (k : ℤ) : Ev ((here.shift k).page = menu k)
  xw : ℤ → ℝ
  xw_pos (k : ℤ) : 0 < xw k
  X_shift (k : ℤ) : Ev ((here.shift k).X = stepR (-xw k))

namespace Desk
variable [Desk]

/-- Weight of the new frequency. -/
abbrev fw (k : ℤ) : ℝ := xw (k+1)

/-- Price translation from powers of the new frequency. -/
abbrev fy (k : ℤ) (p : ℝ) : ℝ := fw k * p

/-- Price translation from powers of the old frequency. -/
abbrev xy (k : ℤ) (p : ℝ) : ℝ := xw k * p

abbrev stride (k : ℤ) : ℕ := speedFn (menu k)

/-- Ratio of logs, of old to new frequency. -/
abbrev σd (k : ℤ) : ℝ := (stride k : ℝ)⁻¹

/-- The stepping speed used in the compact iteration. -/
class Compact : Prop where
  compact : speedFn = Menu.ratio

theorem page_eq : Ev (here.page = menu 0) := by
  simpa only [Mark.shift_zero] using page_shift 0

theorem X_eq : Ev (here.X = stepR (-xw 0)) := by
  simpa only [Mark.shift_zero] using X_shift 0

theorem F_eq : Ev (here.F = stepR (-fw 0)) := X_shift 1

theorem F_shift (k : ℤ) : Ev ((here.shift k).F = stepR (-fw k)) := by
  simpa only [Mark.X_shift_one] using X_shift (k+1)

theorem stride_shift (k : ℤ) : Ev ((here.shift k).stride = stride k) := by
  filter_upwards [page_shift k, speed_eq] with i h₁ h₂
  change here.book.speed (here.shift k).page = speedFn (menu k)
  rw [h₁, h₂]

theorem stride_eq : Ev (here.stride = stride 0) := by
  simpa only [Mark.shift_zero] using stride_shift 0

theorem one_lt_speedFn (p : Menu) : 1 < speedFn p := by
  obtain ⟨i, hi⟩ := speed_eq.exists_point
  rw [← hi]
  exact here.book.one_lt_speed _

theorem one_lt_stride (k : ℤ) : 1 < stride k := one_lt_speedFn _
theorem stride_pos (k : ℤ) : 0 < stride k := Nat.zero_lt_one.trans (one_lt_stride k)
theorem σd_pos (k : ℤ) : 0 < σd k := inv_pos.mpr (Nat.cast_pos.mpr (stride_pos k))
theorem fw_pos (k : ℤ) : 0 < fw k := xw_pos _

theorem menu_next (k : ℤ) : (menu k).Next (menu (k+1)) := by
  obtain ⟨i, h, h'⟩ := ((page_shift k).and (page_shift (k+1))).exists_point
  rw [← h, ← h', Mark.shift_add]
  exact (here.shift k).page_next

theorem menu_le (k l : ℤ) (q : ℚ) :
    (menu l).v q ≤ (menu k).v q + (l-k).toNat := by
  obtain ⟨i, h, h'⟩ := ((page_shift k).and (page_shift l)).exists_point
  rw [← h, ← h']
  exact here.page_shift_le k l q

omit [Request] [Design] [Forecast] [Desk] in
private theorem stepR_inj {p q : ℝ} (h : Ev (stepR p = stepR q)) : p = q := by
  rcases lt_trichotomy p q with l | rfl | l
  · obtain ⟨i, a, b⟩ := (h.and (stepR_lt l)).exists_point
    exact (b.ne a.symm).elim
  · rfl
  · obtain ⟨i, a, b⟩ := (h.and (stepR_lt l)).exists_point
    exact (b.ne a).elim

theorem fw_eq (k : ℤ) : fw k = xw k * stride k := by
  apply neg_injective
  apply stepR_inj
  filter_upwards [F_shift k, X_shift k, stride_shift k] with i f x s
  rw [← f, Mark.F_eq, x, s, ← neg_mul, stepR_eq, stepR_eq,
    Real.rpow_mul_natCast Zoom.pos.le]

theorem xw_eq (k : ℤ) : xw k = fw k * σd k := by
  rw [fw_eq, σd, mul_assoc, mul_inv_cancel₀ (Nat.cast_pos.mpr (stride_pos k)).ne', mul_one]

theorem xw_strictMono : StrictMono xw :=
  strictMono_int_of_lt_succ (fun k => (lt_mul_of_one_lt_right
    (xw_pos _) (Nat.one_lt_cast.mpr (one_lt_stride k))).trans_eq (fw_eq k).symm)

theorem xw_of {k : ℤ} {w : ℝ} (h : Ev ((here.shift k).X = stepR (-w))) :
    xw k = w :=
  neg_injective (stepR_inj (by
    filter_upwards [h, X_shift k] with i a b
    exact b.symm.trans a))

/-! ### Shifts -/

@[expose, instance_reducible] def shift (l : ℤ) : Desk where
  here := here.shift l
  rich := by
    intro n
    filter_upwards [rich (n + (0-l).toNat)] with i h
    have t := here.ready_shift_le l 0
    rw [Mark.shift_zero] at t
    exact Nat.le_of_add_le_add_right (h.trans t)
  speedFn := speedFn
  speed_eq := speed_eq
  menu k := menu (l+k)
  page_shift k := by
    simpa only [Mark.shift_add] using page_shift (l+k)
  xw k := xw (l+k)
  xw_pos _ := xw_pos _
  X_shift k := by
    simpa only [Mark.shift_add] using X_shift (l+k)

theorem compact_shift [Compact] (l : ℤ) : @Compact _ _ _ _ (shift l) :=
  @Compact.mk _ _ _ _ (shift l) Compact.compact

/-! ### Price interface -/

/-- `F⁻ᵖ` becomes a literal monomial of price `fw * p`. -/
theorem pow_F (k : ℤ) (p : ℝ) :
    Ev ((here.shift k).F ^ (-p) = stepR (fy k p)) := by
  filter_upwards [F_shift k] with i h
  rw [h, stepR_eq, ← Real.rpow_mul Zoom.pos.le, neg_mul_neg]
  exact (stepR_eq _).symm

theorem reads_pow_F (k : ℤ) (p : ℝ) :
    Reads (mon (fy k p)) ((here.shift k).F ^ (-p)) :=
  (Reads.mon _).congr ((pow_F k p).mono (fun h => h.symm))

theorem pow_X (k : ℤ) (p : ℝ) :
    Ev ((here.shift k).X ^ (-p) = stepR (xy k p)) := by
  filter_upwards [X_shift k] with i h
  rw [h, stepR_eq, ← Real.rpow_mul Zoom.pos.le, neg_mul_neg]
  exact (stepR_eq _).symm

theorem reads_pow_X (k : ℤ) (p : ℝ) :
    Reads (mon (xy k p)) ((here.shift k).X ^ (-p)) :=
  (Reads.mon _).congr ((pow_X k p).mono (fun h => h.symm))

/-! ### Late desks -/

@[expose] def Late : Prop := ∀ n : ℤ, Ev (n ≤ here.i)

theorem Late.shift (h : Late) (l : ℤ) : @Late _ _ _ _ (Desk.shift l) := by
  intro n
  filter_upwards [h (n-l)] with i hi using sub_le_iff_le_add.mp hi

theorem Late.start_lt (h : Late) (p : ℝ) (hp : p < 0) :
    Ev (here.book.start < stepR p) := by
  -- Old frequency beats any fixed power of the start,
  -- by running over an arbitrarily large number of stages.
  obtain ⟨n, hn⟩ := exists_nat_gt (xw 0 / (-p))
  have e : p * ((n+1 : ℕ) : ℝ) < -xw 0 := by
    have hn' := (div_lt_iff₀ (neg_pos.mpr hp)).mp
      (hn.trans (Nat.cast_lt.mpr (Nat.lt_succ_self n)))
    rw [mul_comm]; rw [mul_neg] at hn'; exact lt_neg.mp hn'
  filter_upwards [stepR_lt e, X_eq, h n] with i a b c
  rw [← b, stepR_eq, Real.rpow_mul_natCast Zoom.pos.le, ← stepR_eq] at a
  have d := (here.book.start_pow_le_X c).trans_lt a
  by_contra! le
  exact d.not_ge (pow_le_pow_left₀ (stepR_pos _).le le _)

/-- If we are running, failure to be late means the stage index is fixed. -/
theorem early (stage : Ev (0 ≤ here.i)) (h : ¬ Late) :
    ∃ n : ℕ, Ev (here.i = n) := by
  obtain ⟨k, hk⟩ := not_forall.mp h
  have std : Std 0 here.i.toNat :=
    Std.of_le (.const k.toNat) ((ev_not.mpr hk).mono (by intro i h; omega))
  obtain ⟨n, hn⟩ := std_zero_iff.mp std
  refine ⟨n, ?_⟩
  filter_upwards [stage, hn] with i a b using by omega

theorem frozen (h : ¬ Late) (l : ℤ) :
    Ev (menu l = here.book.sched.page 0) := by
  obtain ⟨k, hk⟩ := not_forall.mp h
  have r : Ev ((k+l).toNat ≤ (here.shift l).ready) :=
    @rich _ _ _ _ (shift l) _
  filter_upwards [page_shift l, r, ev_not.mpr hk] with i p r' hi
  rw [← p]
  exact here.book.sched.frozen (here.i+l) (by change _ ≤ ((here.shift l).ready : ℤ); omega)

theorem menu_frozen (h : ¬ Late) (l : ℤ) : menu l = menu 0 := by
  obtain ⟨i, a, b⟩ := ((frozen h l).and (frozen h 0)).exists_point
  exact a.trans b.symm

/-- Useful marker for the initial part of a run. -/
class Initial [Block] : Prop where
  all_first (k : ℤ) : menu k = firstMenu

theorem initial [Block] (h : ¬ Late) (e : Ev (here.book.sched.page 0 = firstMenu)) :
    Initial := by
  refine ⟨fun k => ?_⟩
  obtain ⟨i, a, b⟩ := ((frozen h k).and e).exists_point
  exact a.trans b

theorem menu_v_first [Block] [Forecast.Ready] [Initial]
    (k : ℤ) {q : ℚ} (hq : Menu.Valid q) : (menu k).v q = s q := by
  rw [Initial.all_first]
  exact firstMenu_v hq

theorem huge_X : Huge 0 here.X :=
  (Zoom.huge.rpow (.const (- -xw 0)) (.of_forall (by rw [neg_neg]; exact xw_pos _))).mono
    (X_eq.mono (fun h => h.ge))

theorem huge_F : Huge 0 here.F := @huge_X _ _ _ _ (shift 1)

end Desk

/-! ### Constructor -/

namespace Desk

omit [Zoom] in
theorem page_standard (z : Hy Mark) {a : Menu} (ha : Ev (z.page = a)) (k : ℤ) :
    ∃ b, Ev ((z.shift k).page = b) := by
  apply std_zero_iff.mp
  let w : ℚ → ℕ := fun q => a.v q + (k-0).toNat
  refine Std.of_mem_finite (.const _) (.of_forall (Menu.finite_le w)) ?_
  filter_upwards [ha] with i hi
  intro q
  simpa only [Mark.shift_zero, hi] using z.page_shift_le 0 k q

omit [Zoom] in
private theorem stride_standard (z : Hy Mark) {a : Menu} (ha : Ev (z.page = a))
    {s : Menu → ℕ} (hs : Ev (z.book.speed = s)) (k : ℤ) :
    ∃ n : ℕ, 0 < (n : ℝ) ∧ Ev ((z.shift k).stride = n) := by
  obtain ⟨b, hb⟩ := page_standard z ha k
  have h : Ev ((z.shift k).stride = s b) := by
    filter_upwards [hb, hs] with i hi hi'
    rw [← hi', ← hi]; rfl
  refine ⟨_, Nat.cast_pos.mpr ?_, h⟩
  obtain ⟨i, hi⟩ := h.exists_point
  rw [← hi]
  exact (z.shift k).stride_pos

theorem weight_exists (z : Hy Mark) {a : Menu} (ha : Ev (z.page = a))
    {s : Menu → ℕ} (hs : Ev (z.book.speed = s))
    {w : ℝ} (hw : 0 < w) (hx : Ev (z.X = stepR (-w))) (k : ℤ) :
    ∃ w', 0 < w' ∧ Ev ((z.shift k).X = stepR (-w')) := by
  induction k using Int.inductionOn' (b := 0) with
  | zero =>
    refine ⟨_, hw, ?_⟩
    simpa only [Mark.shift_zero] using hx
  | succ k _ ih =>
    obtain ⟨n, hn, he⟩ := stride_standard z ha hs k
    obtain ⟨w', hw', hx'⟩ := ih
    refine ⟨_, mul_pos hw' hn, ?_⟩
    filter_upwards [he, hx'] with i hi e
    rw [Mark.X_shift_one, Mark.F_eq, hi, e, ← neg_mul, stepR_eq, stepR_eq,
      Real.rpow_mul_natCast Zoom.pos.le]
  | pred k _ ih =>
    obtain ⟨n, hn, he⟩ := stride_standard z ha hs (k-1)
    obtain ⟨w', hw', hx'⟩ := ih
    refine ⟨_, mul_pos hw' (inv_pos.mpr hn), ?_⟩
    filter_upwards [he, hx'] with i hi e
    rw [Mark.X_eq, hi, ← Mark.X_shift_one, sub_add_cancel, e, ← neg_mul,
      stepR_eq, stepR_eq, Real.rpow_mul Zoom.pos.le]

/-- Make a desk from its offset-zero specifications. The mark and speed function
are as given definitionally; otherwise use uniqueness. -/
@[expose, instance_reducible] def of (z : Hy Mark) (hr : ∀ n : ℕ, Ev (n ≤ z.ready))
    {s : Menu → ℕ} (hs : Ev (z.book.speed = s))
    {a : Menu} (ha : Ev (z.page = a))
    {w : ℝ} (hw : 0 < w) (hx : Ev (z.X = stepR (-w))) : Desk where
  here := z
  rich := hr
  speedFn := s
  speed_eq := hs
  menu k := (page_standard z ha k).choose
  page_shift k := (page_standard z ha k).choose_spec
  xw k := (weight_exists z ha hs hw hx k).choose
  xw_pos k := (weight_exists z ha hs hw hx k).choose_spec.1
  X_shift k := (weight_exists z ha hs hw hx k).choose_spec.2

end Desk

namespace Mark
omit [Zoom]

/-- Zoom to the old frequency. -/
@[expose, instance_reducible] def zoomX (z : Hy Mark) (hx : Huge 0 z.X) : Zoom where
  eps := z.X⁻¹
  pos := inv_pos.mpr z.X_pos
  tiny := by
    rintro ⟨c, _, hc⟩
    obtain ⟨i, a, b⟩ := (hc.and (hx.const_lt c)).exists_point
    rw [abs_one, abs_of_pos (inv_pos.mpr z.X_pos), ← div_eq_mul_inv, le_div_iff₀ z.X_pos,
      one_mul] at a
    exact b.not_ge a

theorem zoomX_eq (z : Hy Mark) (hx : Huge 0 z.X) :
    letI := zoomX z hx
    Ev (z.X = stepR (-1)) := by
  let := zoomX z hx
  apply Ev.of_forall
  intro i
  rw [stepR, neg_neg, Real.rpow_one]
  exact (inv_inv _).symm

end Mark

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
