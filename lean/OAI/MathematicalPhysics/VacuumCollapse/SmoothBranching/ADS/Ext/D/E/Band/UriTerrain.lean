module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Shelter

/-!
# Regions used to advance the optical correction

ADS `dann`, F.D9. Here are the masks' thresholds, comparisons including
through halos, and how to land the two bills strictly within respective
calendar windows (so that the optical correction requests apply).

Each payment is at date `d`, initiating or advancing a zone of success.
Begin even at date zero, with a slightly different schedule. Supports
extend on the deep side up to the pegline. Seek to advance success through
the endline or even beyond on the shallow side.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
namespace Step

open ZoomCalc T.Glide Place
variable [Request] [Design] [Forecast]

variable {m : Menu}

/-- First positive date, with value definitionally one. -/
def peg (m : Menu) : Date m :=
  ⟨1, Nat.succ_lt_succ (Rung.steps_pos m)⟩

theorem peg_val (m : Menu) : (peg m).val = 1 := rfl

def pegline (d : Date m) : ℝ := if d.val = 0 then -0.26 else d.val - 0.13

def gate (d : Date m) : ℝ := if d.val = 0 then 0.5 else d.val + 0.25

def noon (d : Date m) : Age :=
  if d.val = 0 then .cut 0.6 else .wage d.val true

variable [Zoom] {b : Book} (a : Atlas b) (d : Date b.page)

abbrev stripe (u : ℝ) := a.depth (K.real u)

abbrev bonus (j : ℕ) := stripe a (j - 0.05)

abbrev short (j : ℕ) := stripe a (j + 0.03)

abbrev stripeAt (s : ℝ) := stripe a (d.val + s)

def base : K :=
  if d.val = Rung.steps b.page then
    0.24 * b.dial.Odiam
  else
    stripeAt a d 0.99

def endline : K :=
  if d.val = Rung.steps b.page then
    0.4 * b.dial.Odiam
  else
    bonus a (d.val+1)

abbrev crest := stripe a (pegline d)

/-- From the indicated threshold through the deepest limit. -/
structure Scope (c : K) (p : KV 4) : Prop where
  ap : b.dial.Ap b.ann 608 (p 3)
  lo : Fuzzy c (p 2)
  hi : Fuzzy (p 2) (a.depth (-1))

/-- Where the request can be supported. -/
structure Core (p : KV 4) : Prop where
  ap : Age.Ap b (gate d) (p 3)
  lo : Fuzzy (base a d) (p 2)
  hi : Fuzzy (p 2) (crest a d)

/-- Where we can spend on this date. -/
abbrev lot := aperture a (pegline d) (Age.α b (gate d))

structure OnLot (p : KV 4) : Prop where
  ap : Age.Ap b (gate d) (p 3)
  hi : Fuzzy (p 2) (crest a d)

/-- On the shallow side, past all tight halo thresholds at +0.2. -/
def Far (x : K) : Prop :=
  ∃ s : ℝ, 0.2 < s ∧ s < 0.3 ∧ Fuzzy x (stripeAt a d s)

/-- Latest, weaker goal. -/
abbrev tip (b : Book) := 0.5e-16 * b.dial.Ldiam

/-! ## Ages and offsets -/

section
omit [Zoom]
variable (d : Date m)

theorem date_le : d.val ≤ Rung.steps m :=
  Nat.le_of_lt_succ d.isLt

theorem offset_lt {s : ℝ} (hs : s < 2) :
    d.val + s < Rung.steps m + (2:ℝ) :=
  add_lt_add_of_le_of_lt (Nat.cast_le.mpr (date_le d)) hs

theorem pegline_range :
    d.val - 0.26 ≤ pegline d ∧ pegline d ≤ d.val - 0.13 := by
  unfold pegline
  split
  · rw [‹d.val = 0›]; norm_num
  · exact ⟨sub_le_sub_left (by norm_num) _, le_rfl⟩

theorem pegline_low : -0.26 ≤ pegline d :=
  le_trans (by rw [sub_eq_add_neg]; exact le_add_of_nonneg_left (Nat.cast_nonneg _))
    (pegline_range d).1

theorem pegline_jamb : -0.4 ≤ pegline d :=
  le_trans (by norm_num) (pegline_low d)

theorem pegline_lt : pegline d < Rung.steps m + (2:ℝ) :=
  lt_of_le_of_lt (pegline_range d).2 (offset_lt d (by norm_num : (-0.13:ℝ) < 2))

theorem gate_range :
    d.val + 0.25 ≤ gate d ∧ gate d ≤ d.val + 0.5 := by
  unfold gate
  split
  · rw [‹d.val = 0›]; norm_num
  · exact ⟨le_rfl, add_le_add le_rfl (by norm_num)⟩

theorem gate_day : d.val ≤ gate d :=
  le_trans (le_add_of_nonneg_right (by norm_num)) (gate_range d).1

theorem gate_cohort : gate d ≤ d.val + 0.75 :=
  (gate_range d).2.trans (add_le_add le_rfl (by norm_num))

theorem gate_next : gate d ≤ d.val + 1 :=
  (gate_range d).2.trans (add_le_add le_rfl (by norm_num))

theorem gate_last : gate d ≤ Rung.steps m + 1 :=
  (gate_next d).trans (add_le_add (Nat.cast_le.mpr (date_le d)) le_rfl)

theorem noon_date : (noon d).j = d.val := by
  unfold noon
  split
  · exact Eq.symm ‹_›
  · rfl

theorem noon_busy : (noon d).stage ≠ .idle := by
  unfold noon
  split <;> nofun

end

theorem noon_valid : (noon d).Valid b := by
  unfold noon
  split
  · exact Age.cut_valid b ⟨by norm_num, by norm_num⟩
  · exact Age.wage_valid (Nat.pos_of_ne_zero ‹_›) (date_le d) true

/-! ## Stripes and gaps -/

theorem tip_near (b : Book) : tip b = K.real 5e-31 * b.δ^2 := by
  -- 0.5e-16 * 1e-14
  rw [real_scientific, tip, Dial.Ldiam, ← mul_assoc]
  norm_num

theorem floor_tip (b : Book) : Gap b (floor b) (tip b) := by
  rw [floor_near, tip_near]
  exact near_gap b (by norm_num) (by norm_num)

end Step

open ZoomCalc T.Glide Place Step
variable [Request] [Design] [Forecast] [Zoom]
variable {b : Place.Book} {a : Place.Atlas b} (h : Shelter a) (d : Place.Date b.page)

namespace Shelter
include h

theorem line_gap {s t : ℝ} (hs : s < 2) (ht : t < s) :
    Gap b (stripeAt a d s) (stripeAt a d t) :=
  h.day_gap (offset_lt d hs) (add_lt_add_of_le_of_lt le_rfl ht)

theorem near_line {s t : ℝ} (hs : 0 < s) (ht : t < 2) :
    Gap b (K.real s * b.δ^2) (stripeAt a d t) :=
  h.near_day hs (offset_lt d ht)

theorem line_mark {s : ℝ} (hs : s < 2) :
    Mark b (stripeAt a d s) :=
  (h.floor_day (offset_lt d hs)).right

theorem bonus_crest : Gap b (bonus a d.val) (crest a d) :=
  h.day_gap
    (offset_lt d (by norm_num : (-0.05:ℝ) < 2))
    (lt_of_le_of_lt (pegline_range d).2 (sub_lt_sub_left (by norm_num) _))

theorem crest_earlier {s : ℝ} (hs : s < -0.26) :
    Gap b (crest a d) (stripe a s) :=
  h.day_gap (pegline_lt d) (hs.trans_le (pegline_low d))

theorem crest_fund : Gap b (crest a d) (a.depth (-1)) := by
  simpa only [stripe, map_neg, map_one] using h.crest_earlier d
    (by norm_num : (-1:ℝ) < -0.26)

/-! Interweaving bills. -/

omit h in
private theorem bonus_next :
    bonus a (d.val+1) = stripeAt a d 0.95 := by
  unfold stripeAt bonus
  rw [Nat.cast_add, Nat.cast_one, add_sub_assoc]
  norm_num

theorem base_endline : Gap b (base a d) (endline a d) := by
  unfold base endline
  split
  · rw [← real_scientific, ← real_scientific]
    exact near_gap b (by norm_num) (by norm_num)
  · rw [bonus_next]
    exact h.line_gap d (by norm_num) (by norm_num)

theorem tip_base : Gap b (tip b) (base a d) := by
  rw [tip_near]
  unfold base
  split
  · rw [← real_scientific]
    exact near_gap b (by norm_num) (by norm_num)
  · exact h.near_line d (by norm_num) (by norm_num)

theorem floor_base : Gap b (floor b) (base a d) :=
  (floor_tip b).trans (h.tip_base d)

theorem floor_endline : Gap b (floor b) (endline a d) :=
  (h.floor_base d).trans (h.base_endline d)

theorem endline_ahead {s : ℝ} (hs : s < 0.95) :
    Gap b (endline a d) (stripeAt a d s) := by
  unfold endline
  split
  · rw [← real_scientific]
    exact h.near_line d (by norm_num) (hs.trans (by norm_num))
  · rw [bonus_next]
    exact h.line_gap d (by norm_num) hs

theorem endline_bonus : Gap b (endline a d) (bonus a d.val) :=
  h.endline_ahead d (by norm_num : (-0.05:ℝ) < 0.95)

theorem floor_bonus : Gap b (floor b) (bonus a d.val) :=
  (h.floor_endline d).trans (h.endline_bonus d)

theorem short_next (notLast : d.val ≠ Rung.steps b.page) :
    Gap b (short a (d.val+1)) (base a d) := by
  unfold short base
  rw [ite_eq_right notLast, Nat.cast_add, Nat.cast_one, add_assoc]
  exact h.line_gap d (by norm_num) (by norm_num)

/-! ## The far part -/

theorem far_short {x : K} (f : Far a d x) : ¬ Fuzzy (short a d.val) x := by
  obtain ⟨s, lo, hi, fx⟩ := f
  exact fun g => (h.line_gap d (hi.trans (by norm_num))
    (lt_trans (by norm_num : (0.03:ℝ) < 0.2) lo)).disjoint g fx

theorem split_far {x : K} (g : Fuzzy x (stripeAt a d 0.69)) : Far a d x :=
  ⟨0.25, by norm_num, by norm_num, g.trans_right
    (h.line_gap d (by norm_num) (by norm_num)).lt.le⟩

/-- Make a mask supported far which is one throughout a halo at this `x`. -/
theorem far_room {x : K} (f : Far a d x) :
    ∃ l u, Gap b l u ∧
      (∀ y, High (2*b.d) (y-x) → y < l) ∧
      (∀ y, Fuzzy y u → Far a d y) := by
  obtain ⟨s, lo, hi, fx⟩ := f
  obtain ⟨t, lot, ts⟩ := exists_between lo
  obtain ⟨r, lor, rt⟩ := exists_between lot
  have s2 : s < 2 := hi.trans (by norm_num)
  have st := h.line_gap d s2 ts
  exact ⟨_, _, h.line_gap d (ts.trans s2) rt,
    fun _ p => st.below (fx.perturb st.left.cost.low p),
    fun _ g => ⟨r, lor, rt.trans (ts.trans hi), g⟩⟩

/-! ## Landing in calendar zones -/

private theorem day_later {s t : ℝ} (s2 : s < 2) (ts : t < s) {p : KV 4}
    (l : Fuzzy (p 2) (stripeAt a d s)) :
    K.real t ≤ a.day p - d.val := by
  have g := (h.after _ (offset_lt d s2) _).mp l _
    (add_lt_add_of_le_of_lt le_rfl ts)
  rw [map_add, map_natCast, add_comm] at g
  exact le_sub_iff_add_le.mpr g.le

private theorem day_earlier {s t : ℝ} (s2 : s < 2) (st : s < t) {p : KV 4}
    (l : Fuzzy (stripeAt a d s) (p 2)) :
    a.day p - d.val ≤ K.real t := by
  have g := (h.before _ (offset_lt d s2) _).mp l _
    (add_lt_add_of_le_of_lt le_rfl st)
  rw [map_add, map_natCast, add_comm] at g
  exact sub_le_iff_le_add.mpr g.le

/-- Prize may be spent on stars of this date: the prize mask cuts off
at +0.71 unless it's the last date. -/
theorem prize_zone {p : KV 4} (hp : Core a d p)
    (cut : d.val ≠ Rung.steps b.page → Fuzzy (stripeAt a d 0.71) (p 2)) :
    a.Zone (.star d) (a.day p) := by
  constructor
  · have g : Fuzzy (p 2) (stripeAt a d (-0.26)) :=
      hp.hi.trans_right (h.depth_anti.antitone
        (K.real_strictMono.monotone (pegline_range d).1))
    rw [← real_scientific, ← map_neg]
    exact h.day_later d (by norm_num) (by norm_num) g
  · split
    · have l := hp.lo
      rw [base, ite_eq_left ‹_›, ← real_scientific] at l
      change _ ≤ a.depth (date a (p 2))
      rw [h.depth_date, ← real_scientific]
      exact ((near_gap b (by norm_num) (by norm_num)).above l).le
    · rw [← real_scientific]
      exact h.day_earlier d (by norm_num) (by norm_num) (cut ‹_›)

/-- The rolled-over part may be spent on stars of tomorrow. -/
theorem roll_zone {p : KV 4} (hp : Core a d p)
    (cut : Fuzzy (p 2) (stripeAt a d 0.69))
    {d' : Date b.page} (k : d'.val = d.val + 1) :
    a.Zone (.star d') (a.day p) := by
  have notLast : d.val ≠ Rung.steps b.page :=
    Nat.ne_of_lt (show d.val + 1 ≤ _ from k ▸ date_le d')
  have slide (s : ℝ) : stripeAt a d' s = stripeAt a d (1+s) := by
    unfold stripeAt
    rw [k, Nat.cast_add, Nat.cast_one, add_assoc]
  have g : Fuzzy (stripeAt a d' (-0.01)) (p 2) := by
    rw [slide, show (1 + -0.01:ℝ) = 0.99 by norm_num]
    simpa only [base, ite_eq_right notLast] using hp.lo
  constructor
  · rw [← real_scientific, ← map_neg]
    apply h.day_later d' (by norm_num : (-0.31:ℝ) < 2) (by norm_num)
    rw [slide, show (1 + -0.31:ℝ) = 0.69 by norm_num]
    exact cut
  · split
    · change _ ≤ a.depth (date a (p 2))
      rw [h.depth_date, ← real_scientific]
      exact ((h.near_line d' (by norm_num) (by norm_num)).above g).le
    · rw [← real_scientific]
      exact h.day_earlier d' (by norm_num) (by norm_num) g

end Shelter

namespace Step
variable {d} {p : KV 4}

/-! ## Scope and lot -/

variable {c c' : K}

theorem Scope.down (s : Scope a c p) (l : c' ≤ c) :
    Scope a c' p :=
  ⟨s.ap, s.lo.trans_left l, s.hi⟩

include h in
theorem Scope.mark (s : Scope a (floor b) p) : Mark b (p 2) :=
  span (floor_mark b) h.floor_fund.right s.lo s.hi

include h in
theorem Scope.shutter (s : Scope a (floor b) p) : b.Shutter p :=
  shutter_iff.mpr ⟨s.lo.trans_left (shutter_gap b).lt.le,
    (s.mark h).cost.price, s.ap.mono (mon_pos _).le (by norm_num)⟩

include h in
theorem Scope.mem_fund (s : Scope a (floor b) p) :
    b.ann.pocketChart p ∈ fund a := by
  have t := s.shutter h
  rw [fund, Set.mem_ofPred_eq, h.shutter_level t, h.shutter_admit_iff t]
  exact ⟨s.lo, s.hi, s.ap.mono (mon_pos _).le (by norm_num)⟩

theorem OnLot.outer (hp : OnLot a d p) : b.dial.Ap b.ann 660 (p 3) :=
  hp.ap.outer (gate_last d)

include h in
theorem lot_iff (t : b.Shutter p) :
    b.ann.pocketChart p ∈ lot a d ↔ OnLot a d p := by
  rw [lot, aperture, Set.mem_ofPred_eq, h.shutter_level t, h.shutter_admit_iff t]
  have l : -(2*b.dial.Hdiam) ≤ p 2 :=
    le_trans (neg_nonpos.mpr (mul_nonneg (by norm_num) b.yr.nextScale.Hdiam_pos.le))
      (shutter_mark t).pos.le
  exact ⟨fun x => ⟨x.2.2, x.2.1⟩, fun x => ⟨.of_le l, x.hi, x.ap⟩⟩

theorem Core.onLot (hp : Core a d p) : OnLot a d p := ⟨hp.ap, hp.hi⟩

include h

theorem Core.scope (hp : Core a d p) : Scope a (base a d) p :=
  ⟨hp.onLot.outer.mono (mon_pos _).le (by norm_num), hp.lo,
    hp.hi.trans_right (h.crest_fund d).lt.le⟩

theorem Core.full (hp : Core a d p) : Scope a (floor b) p :=
  (hp.scope h).down (h.floor_base d).lt.le

theorem Core.shutter (hp : Core a d p) : b.Shutter p :=
  (hp.full h).shutter h

variable (d)

omit h in
theorem gate_alpha : 640 ≤ Age.α b (gate d) :=
  le_trans (by norm_num : (640:ℝ) ≤ 660) (Age.α_range
    ⟨le_trans (Nat.cast_nonneg _) (gate_day d), gate_last d⟩).1

theorem lot_jamb : lot a d ⊆ jamb a :=
  fun _ x =>
    ⟨x.1, x.2.1.trans_right (h.depth_anti.antitone
      (K.real_strictMono.monotone (pegline_jamb d))),
      x.2.2.mono (mon_pos _).le (K.real_strictMono.monotone (gate_alpha d))⟩

omit h in
theorem lot_admit {X : KV 4} (x : X ∈ lot a d) :
    Age.Admit b (d.val + 1) X :=
  Age.Admit.mono x.2.2 (gate_next d)

end Step

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band
