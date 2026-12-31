module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineAuroraStage
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareDoor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Aging through axial acquisition

Schedule for ADS `dann`, F.D (especially D9 and D10). We use the stages:

* idle: pre-install reserves;
* cut: extinguish G;
* late: do the positive steps.

At each age we have an allowed slot program, width budgets, and a notion
of later age. These schedules are to apply to **whole fields**, not just
at points of a given calendar date.

* We add nodes by advancing a counter, with an intra-step switch
  (`runs`) to unleash the fresh transactions of a particular step.
* Cutting and Star reserve slots may run under delayed echo rules.
  These expire upon finishing the step of their date.
* Simultaneously we run two kinds of width budgets: widening
  strips of support (thus descending price), and narrowing arc
  widths (ascending price). Likewise we graduate the digit budgets,
  including a strict raw G budget even through the cut.
* We allow more aperture over time, and can book ahead (a fixed
  aperture per cohort). A choke aperture is narrower than its
  corresponding Loom aperture; there is room for old beams even
  in the choke aperture.

Here are definitions, budget arithmetic, fading and widening
certificates and aperture helpers.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc T.Glide
open Place Engine.Aurora

/-- One age, including intra-step switches.

`j` tags the step (zero for idle or cutting; can use J+1 after
all steps). `t` is a budget clock. In step j we switch `runs` on
to enable the fresh transactions (and advance the node counter).
-/
structure Age where
  stage : Stage
  j : ℕ
  t : ℝ
  runs : Bool

variable [Request] [Design] [Forecast] [Zoom]
variable {b : Book}

/-- Calendar day of a Cartesian point. -/
def Place.Atlas.cartDay (a : Atlas b) (X : KV 4) : K :=
  a.toFieldData.day b (b.ann.level X)

namespace Age

variable (a : Atlas b)

/-- Aperture rung. -/
def α (b : Book) (t : ℝ) : ℝ := 760 - 100*t / (Rung.steps b.page + 1)

def Ap (b : Book) (t : ℝ) (y : K) : Prop :=
  b.dial.Ap b.ann (K.real (α b t)) y

def Admit (b : Book) (t : ℝ) (X : KV 4) : Prop :=
  b.dial.Admit b.ann (K.real (α b t)) X

/-- Aperture rule for the whole cohort of a given type and date.
Not asserted to be internally testable. -/
def book (c : a.Cell) (job : Job b.page) : Prop :=
  match job with
  | .star d _ => Ap b (d.val + 0.85) (a.y c)
  | .cut _ => b.dial.Ap b.ann 790 (a.y c)
  | .loom d => Ap b (d.val + 0.2) (a.y c)

/-- Choke positions in the pocket. -/
def Nail (d : ℕ) (p : KV 4) : Prop :=
  Price (b.py (d + 0.2)) (a.day p - d) ∧ Ap b (d + 0.1) (p 3)

/-- Choke positions in Cartesian. -/
def Choke (d : ℕ) (X : KV 4) : Prop :=
  Price (b.py (d + 0.2)) (a.cartDay X - d) ∧ Admit b (d + 0.1) X

def idle : Age := ⟨.idle, 0, 0, false⟩

def cut (t : ℝ) : Age := ⟨.cut, 0, t, false⟩

def late (j : ℕ) (t : ℝ) (runs : Bool) : Age := ⟨.late, j, t, runs⟩

/-- At the choke of a positive step. Budget clock fixed,
can allow or disallow the fresh transactions. -/
def wage (j : ℕ) (runs : Bool) := late j (j+0.2) runs

/-- Heading into a positive step (or at J+1 after all steps). -/
def dawn (j : ℕ) := late j j false

def count (e : Age) := if e.runs then e.j+1 else e.j

def level (e : Age) (b : Book) := e.t / (Rung.steps b.page + 1)

def program (e : Age) (a : Atlas b) : Program a where
  stage := e.stage
  count := e.count
  book := book a
  level := e.level b
  raw := if e.stage = .late then e.level b else 0
  pad := b.py e.t
  pulse := b.pp e.t
  delay j := decide ((j.kind = .cut ∨ j.kind = .star) ∧ e.j ≤ j.date.val)

def widths (e : Age) (b : Book) := Widths.day b e.t

structure Valid (e : Age) (b : Book) : Prop where
  lo : ↑e.j ≤ e.t
  hi : e.t ≤ e.j + 0.75
  last : e.t ≤ Rung.steps b.page + 1
  idle : e.stage = .idle → e.t = 0
  late : e.stage = .late ↔ 0 < e.j
  runs : e.runs → 0 < e.j ∧ e.j ≤ Rung.steps b.page

/-- Aging in the sense of widening the budgets/program (when both
ages are valid). As for `Program.Widens`, on transitioning to the late
stage one still needs to check stricter suffix rules separately. -/
structure Widens (e e' : Age) : Prop where
  time : e.t ≤ e'.t
  count : e.count ≤ e'.count
  idle : e'.stage = .idle → e.stage = .idle

end Age

/-! ## Width estimates -/

namespace Place.Book

variable (hf : 0 < b.f)
include hf

theorem py_strict : StrictAnti b.py := by
  have hb : (0 : ℝ) < b.page.v 242.71 := by eprice []
  intro s t h
  dsimp only [py]
  gcongr

theorem pp_strict : StrictAnti b.pp := by
  have hb : (0 : ℝ) < b.page.v 242.6 := by eprice []
  intro s t h
  dsimp only [pp]
  gcongr

theorem py_range {t : ℝ} (ht : t ∈ Set.Icc 0 (Rung.steps b.page + 1 : ℝ)) :
    b.py t ∈ Set.Icc (b.pad/2) (2*b.pad) := by
  refine ⟨le_trans ?_ ((py_strict hf).antitone ht.2),
          ((py_strict hf).antitone ht.1).trans ?_⟩
  · eprice [hf]
  · eprice [hf, Rung.steps_bound b.page]

theorem pp_range {t : ℝ} (ht : t ∈ Set.Icc 0 (Rung.steps b.page + 1 : ℝ)) :
    b.pp t ∈ Set.Icc (b.pulse/2) (2*b.pulse) := by
  refine ⟨le_trans ?_ ((pp_strict hf).antitone ht.2),
          ((pp_strict hf).antitone ht.1).trans ?_⟩
  · eprice [hf]
  · eprice [hf, Rung.steps_bound b.page]

theorem dayX_range {t : ℝ} (ht : t ∈ Set.Icc 0 (Rung.steps b.page + 1 : ℝ)) :
    b.dayX t ∈ Set.Icc b.blank b.band := by
  refine ⟨le_trans ?_ ((dayX_strict hf).monotone ht.1),
          ((dayX_strict hf).monotone ht.2).trans ?_⟩
  · eprice [hf]
  · eprice [hf, Rung.steps_bound b.page]

theorem dayT_range {t : ℝ} (ht : t ∈ Set.Icc 0 (Rung.steps b.page + 1 : ℝ)) :
    b.dayT t ∈ Set.Icc (0.9*b.tz) b.tz := by
  refine ⟨le_trans ?_ ((dayT_strict hf).monotone ht.1),
          ((dayT_strict hf).monotone ht.2).trans ?_⟩
  · eprice []
  · eprice [hf, Rung.steps_bound b.page]

end Place.Book

/-! ## Budget certificates -/

namespace Age

variable {e e' : Age}

private theorem pos (b : Book) : (0 : ℝ) < Rung.steps b.page + 1 := by positivity

omit [Request] [Design] [Forecast] [Zoom] in
theorem count_bounds (e : Age) : e.j ≤ e.count ∧ e.count ≤ e.j+1 := by
  unfold count
  split <;> omega

theorem level_lt (b : Book) (h : e.t < e'.t) : e.level b < e'.level b :=
  div_lt_div_of_pos_right h (pos b)

namespace Valid

variable (h : e.Valid b)
include h

theorem range : e.t ∈ Set.Icc 0 (Rung.steps b.page + 1 : ℝ) :=
  ⟨(Nat.cast_nonneg _).trans h.lo, h.last⟩

theorem level : e.level b ∈ Set.Icc 0 1 :=
  ⟨div_nonneg h.range.1 (pos b).le, (div_le_one (pos b)).mpr h.last⟩

theorem count_le : e.count ≤ Rung.steps b.page + 1 := by
  unfold count
  split
  · exact Nat.succ_le_succ (h.runs ‹_›).2
  · exact_mod_cast h.lo.trans h.last

theorem count_off (ne : e.stage ≠ .late) : e.count = 0 := by
  have := mt h.late.mpr ne
  unfold count
  split
  · exact absurd (h.runs ‹_›).1 this
  · omega

/-- Besides delayed echo, a date classification for other digits:
vintage prices of strictly older dates are already covered by the
width budget at this age. At this or any later date vintage price
is still strictly ahead, even at level zero. -/
theorem vintage_old {d : ℕ} {σ : ℝ} (hd : d < e.j) (hσ : σ ≤ 1) :
    vintage d σ < e.t := by
  have hd' : (d : ℝ) + 1 ≤ e.j := by exact_mod_cast hd
  unfold vintage
  linarith only [hd', h.lo, hσ]

theorem vintage_new {d : ℕ} {σ : ℝ} (hd : e.j ≤ d) (hσ : 0 ≤ σ) :
    e.t < vintage d σ := by
  have hd' : (e.j : ℝ) ≤ d := by exact_mod_cast hd
  unfold vintage
  linarith only [hd', h.hi, hσ]

theorem j_mono (h' : e'.Valid b) (le : e.t ≤ e'.t) : e.j ≤ e'.j := by
  by_contra! he
  have he' : (e'.j : ℝ) + 1 ≤ e.j := by exact_mod_cast he
  linarith only [he', h.lo, h'.hi, le]

variable (hf : 0 < b.f)
include hf

theorem width_x : (e.widths b).x ∈ Set.Icc b.blank b.band :=
  Book.dayX_range hf h.range

theorem width_time : (e.widths b).time ∈ Set.Icc (0.9*b.tz) b.tz :=
  Book.dayT_range hf h.range

theorem program_sound (a : Atlas b) : (e.program a).Sound where
  count := h.count_off
  level := h.level
  raw := by
    dsimp only [program]
    split
    · exact h.level
    · exact ⟨le_rfl, zero_le_one⟩
  pad := Book.py_range hf h.range
  pulse := Book.pp_range hf h.range
  delay hd :=
    let hh := of_decide_eq_true hd
    ⟨hh.1, e.count_bounds.2.trans (Nat.succ_le_succ hh.2)⟩

end Valid

namespace Widens

omit [Request] [Design] [Forecast] [Zoom] in
theorem refl (e : Age) : e.Widens e := ⟨le_rfl, le_rfl, id⟩

variable (d : e.Widens e')
include d

omit [Request] [Design] [Forecast] [Zoom] in
theorem trans {e'' : Age} (d' : e'.Widens e'') : e.Widens e'' :=
  ⟨d.time.trans d'.time, d.count.trans d'.count, d.idle ∘ d'.idle⟩

theorem level (b : Book) : e.level b ≤ e'.level b :=
  div_le_div_of_nonneg_right d.time (pos b).le

theorem widths (hf : 0 < b.f) : (e.widths b).Widens (e'.widths b) :=
  ⟨(dayX_strict hf).monotone d.time,
   (dayT_strict hf).monotone d.time,
   (dayT_strict hf).monotone d.time, id⟩

variable (h : e.Valid b) (h' : e'.Valid b)
include h h'

theorem j : e.j ≤ e'.j := h.j_mono h' d.time

theorem late (he : e.stage = .late) : e'.stage = .late :=
  h'.late.mpr ((h.late.mp he).trans_le (d.j h h'))

/-- The price of a delayed slot fits strictly into the width budget
when the delay expires. -/
theorem expire {a : Atlas b} {j}
    (ne : (e.program a).delay j ≠ (e'.program a).delay j) :
    vintage j.date.val (e.level b) < e'.t := by
  apply h'.vintage_old _ h.level.2
  by_contra! hj
  exact ne (by simp [Age.program, hj, (d.j h h').trans hj])

theorem program (hf : 0 < b.f) (a : Atlas b) :
    (e.program a).Widens (e'.program a) (e.widths b) (e'.widths b) where
  book hb := hb
  allows hall := by
    rcases hall with star | ⟨ne, cut⟩ | early
    · exact .inl star
    · exact .inr (.inl ⟨mt d.idle ne, cut⟩)
    · exact .inr (.inr (early.trans_le d.count))
  pad := (Book.py_strict hf).antitone d.time
  pulse := (Book.pp_strict hf).antitone d.time
  level := d.level _
  raw := by
    dsimp only [Age.program]
    split
    · rw [ite_eq_left (d.late h h' ‹_›)]
      exact d.level _
    · split
      · exact h'.level.1
      · exact le_rfl
  widths := d.widths hf
  delay ne := (dayX_strict hf (d.expire h h' ne)).le

end Widens

/-! ## Walking through the steps -/

theorem idle_valid (b : Book) : idle.Valid b :=
  ⟨by simp [idle], by norm_num [idle], (pos b).le, fun _ => rfl,
    by decide, by simp [idle]⟩

theorem cut_valid (b : Book) {t : ℝ} (ht : t ∈ Set.Icc 0 0.75) : (cut t).Valid b where
  lo := by simpa [cut] using ht.1
  hi := by simpa [cut] using ht.2
  last := ht.2.trans (by linarith only [Nat.cast_nonneg (α := ℝ) (Rung.steps b.page)])
  idle := by simp [cut]
  late := by simp [cut]
  runs := by simp [cut]

variable {j : ℕ}

theorem late_valid (hj : 0 < j) (hJ : j ≤ Rung.steps b.page)
    {t : ℝ} (ht : t ∈ Set.Icc (j : ℝ) (j+0.75)) (runs : Bool) : (late j t runs).Valid b where
  lo := ht.1
  hi := ht.2
  last := ht.2.trans (add_le_add (Nat.cast_le.mpr hJ) (by norm_num))
  idle := by simp [late]
  late := by simp [late, hj]
  runs _ := ⟨hj, hJ⟩

theorem wage_valid (hj : 0 < j) (hJ : j ≤ Rung.steps b.page) (runs : Bool) :
    (wage j runs).Valid b :=
  late_valid hj hJ ⟨by linarith only, by linarith only⟩ runs

theorem dawn_valid (hj : 0 < j) (hJ : j ≤ Rung.steps b.page + 1) :
    (dawn j).Valid b where
  lo := le_rfl
  hi := le_add_of_nonneg_right (by norm_num)
  last := show (j : ℝ) ≤ _ by exact_mod_cast hJ
  idle := by simp [dawn, late]
  late := by simp [dawn, late, hj]
  runs := by simp [dawn, late]

theorem Valid.from_idle (h : e.Valid b) : Age.idle.Widens e :=
  ⟨h.range.1, Nat.zero_le _, fun _ => rfl⟩

theorem Valid.next (h : e.Valid b) : e.Widens (dawn (e.j+1)) where
  time := show e.t ≤ ↑(e.j+1) by
    simpa only [Nat.cast_add, Nat.cast_one] using
      h.hi.trans (add_le_add le_rfl (show (0.75:ℝ) ≤ 1 by norm_num))
  count := e.count_bounds.2
  idle := by simp [dawn, Age.late]

section
omit [Request] [Design] [Forecast] [Zoom]

theorem widen_cut {t t' : ℝ} (ht : t ≤ t') : (cut t).Widens (cut t') :=
  ⟨ht, le_rfl, id⟩

theorem widen_late {t t' : ℝ} {r r' : Bool} (ht : t ≤ t') (hr : r → r') :
    (late j t r).Widens (late j t' r') :=
  ⟨ht, by cases r <;> cases r' <;> simp_all [count, late], id⟩

theorem widen_wage (j : ℕ) : (wage j false).Widens (wage j true) :=
  widen_late le_rfl (fun _ => rfl)

theorem dawn_wage (j : ℕ) (runs : Bool) : (dawn j).Widens (wage j runs) :=
  widen_late (le_add_of_nonneg_right (by norm_num)) (by simp)

end

/-! ## Apertures -/

theorem α_strict (b : Book) : StrictAnti (α b) := by
  intro s t h
  unfold α
  gcongr

theorem α_range {t : ℝ} (ht : t ∈ Set.Icc 0 (Rung.steps b.page + 1 : ℝ)) :
    α b t ∈ Set.Icc 660 760 := by
  refine ⟨le_trans ?_ ((α_strict b).antitone ht.2),
          ((α_strict b).antitone ht.1).trans ?_⟩
  · unfold α
    rw [mul_div_cancel_right₀ _ (pos b).ne']
    norm_num
  · simp [α]

variable {s t : ℝ} {y : K} {X : KV 4}

theorem Ap.mono (h : Ap b s y) (e : s ≤ t) : Ap b t y :=
  Dial.Ap.mono h (mon_pos _).le (K.real_strictMono.monotone ((α_strict b).antitone e))

theorem Admit.mono (h : Admit b s X) (e : s ≤ t) : Admit b t X :=
  Dial.Admit.mono h (mon_pos _).le (K.real_strictMono.monotone ((α_strict b).antitone e))

theorem Ap.turn (h : Ap b t y) {z : K} (hz : Turn z) :
    Ap b t (y + b.ann.a*z) :=
  Dial.Ap.turn h hz

/-- Moving in an angular window doesn't cost aperture. -/
theorem Ap.perturb (h : Ap b t y) (hf : 0 < b.f) {y' : K}
    (e : Price b.d (y'-y)) : Ap b t y' := by
  have e' : High (b.f * Dial.room b.page) (y'-y) := e.high (by eprice [hf])
  exact Dial.Ap.perturb h (mon_pos _).le (ExactPrice.mon _).low e'

theorem Ap.outer (h : Ap b t y) (ht : t ≤ Rung.steps b.page + 1) :
    b.dial.Ap b.ann 660 y :=
  Dial.Ap.mono (h.mono ht) (mon_pos _).le (by
    simpa only [map_ofNat] using K.real_strictMono.monotone (α_range ⟨(pos b).le, le_rfl⟩).1)

theorem Ap.inner (h : b.dial.Ap b.ann 760 y) (ht : 0 ≤ t) : Ap b t y :=
  (show Ap b 0 y from by simpa [Ap, α, map_ofNat] using h).mono ht

variable {a : Atlas b} {c : a.Cell} {job : Job b.page}

/-- Even all future bookings fit within the final aperture. -/
theorem book_final (h : book a c job) : Ap b (Rung.steps b.page + 1) (a.y c) := by
  cases job with
  | star d _ | loom d =>
    have : (d.val : ℝ) ≤ Rung.steps b.page :=
      Nat.cast_le.mpr (Nat.le_of_lt_succ d.isLt)
    exact Ap.mono h (add_le_add this (by norm_num))
  | cut _ =>
    exact .inner (Dial.Ap.mono h (mon_pos _).le (by norm_num)) (pos b).le

theorem book_outer (h : book a c job) : b.dial.Ap b.ann 660 (a.y c) :=
  (book_final h).outer le_rfl

/-- A booking with older date than `j` fits inside the aperture
at age j. -/
theorem book_older (h : book a c job) (hd : job.date.val < j) : Ap b j (a.y c) := by
  cases job with
  | star d _ | loom d =>
    have : (d.val : ℝ) + 1 ≤ j := by
      exact_mod_cast (show d.val + 1 ≤ j from hd)
    exact Ap.mono h (le_trans (add_le_add le_rfl (by norm_num)) this)
  | cut _ =>
    exact .inner (Dial.Ap.mono h (mon_pos _).le (by norm_num)) (Nat.cast_nonneg _)

end Age

/-! ## Pocket and Cartesian -/

section
variable {w : ℝ} {p : KV 4}

theorem Place.Atlas.cartDay_pocket (a : Atlas b) (h : b.ann.Regular w)
    (hp : p ∈ b.ann.pocketBand) :
    a.cartDay (b.ann.pocketChart p) = a.day p := by
  rw [Atlas.cartDay, Atlas.day, Door.level_chart h hp]

namespace Age

theorem admit_pocket {t : ℝ} (h : b.ann.Regular w) (hp : p ∈ b.ann.pocketBand) :
    Admit b t (b.ann.pocketChart p) ↔ Ap b t (p 3) :=
  Dial.admit_pocket h hp

theorem choke_pocket {a : Atlas b} {d : ℕ}
    (h : b.ann.Regular w) (hp : p ∈ b.ann.pocketBand) :
    Choke a d (b.ann.pocketChart p) ↔ Nail a d p := by
  rw [Choke, Nail, a.cartDay_pocket h hp, admit_pocket h hp]

end Age
end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E
