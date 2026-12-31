module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Stamp
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Calendar

/-!
# Acts and coverage

The timeline on the knot grid.

* Minus and Main each have two *takes* (before/after donation or
  assignment); Trip has three *passages*. These are source feeds.
* Acts: stages for the assembly; the mixture uses different feeds
  in different acts (see Feeds).
* Each knot (0 through K) has an act. It could have two, but right
  choice suffices for a positive slice, and matching endpoint data
  is unambiguous.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.PhysicalCascade

open Analysis.AsymptoticField Set Calendar
variable [Scale] [p : Params]

/-! ## Takes and passages -/

inductive Take
  | pre | post

inductive Passage
  | dock | sail | issue

def Take.minusStart : Take → ℝ
  | .pre => 0.02
  | .post => 0.027

def Take.minusStop : Take → ℝ
  | .pre => 0.027
  | .post => 0.055

def Take.mainStart : Take → ℝ
  | .pre => 0.13
  | .post => 0.18

def Take.mainStop (i : ℕ) : Take → ℝ
  | .pre => 0.18
  | .post => lastTime i

def Passage.start : Passage → ℝ
  | .dock => 0
  | .sail => 0.055
  | .issue => 0.13

def Passage.stop : Passage → ℝ
  | .dock => 0.02
  | .sail => 0.13
  | .issue => 1

abbrev Take.minus (k : Take) := Icc k.minusStart k.minusStop

def Take.main (i : ℕ) : Take → Set ℝ
  | .pre => Icc 0.13 0.18
  | .post => Ico 0.18 (lastTime i)

abbrev Passage.leg (k : Passage) := Icc k.start k.stop

/-! ## Acts -/

/-- Whole years are partitioned as follows, up to endpoints:

* Year 0: `dock`, `hold` pre and post, `sail`, `duet` pre and post.
* Later: `stay`.

In particular each act has knot indices in its own year(s);
there can also be a repeated-time step *between* acts. -/
inductive Act
  | dock
  | hold (k : Take)
  | sail
  | duet (k : Take)
  | stay

namespace Act

def start : Act → ℝ
  | .dock => 0
  | .hold k => k.minusStart
  | .sail => 0.055
  | .duet k => k.mainStart
  | .stay => 1

def stop (i : ℕ) : Act → ℝ
  | .dock => 0.02
  | .hold k => k.minusStop
  | .sail => 0.13
  | .duet .pre => 0.18
  | .duet .post => 1
  | .stay => lastTime i

/-- Through the endpoint (short of the horizon). -/
def span (i : ℕ) (r : Act) : Set ℝ :=
  {t | r.start ≤ t ∧ t ≤ r.stop i ∧ t < lastTime i}

/-- Epoch, for slices. -/
abbrev era (i : ℕ) (r : Act) : Set ℝ :=
  Ico r.start (r.stop i)

variable [Calendar]

def Year (a : ℕ) : Act → Prop
  | .stay => 0 < a
  | _ => a = 0

def first (i : ℕ) : Act → ℕ
  | .dock => 0
  | .hold .pre => arr i
  | .hold .post => dona i + 1
  | .sail => leave i + 1
  | .duet .pre => land i
  | .duet .post => assign i + 1
  | .stay => 0

def last (i : ℕ) : Act → ℕ
  | .dock => arr i
  | .hold .pre => dona i
  | .hold .post => leave i
  | .sail => land i
  | .duet .pre => assign i
  | .duet .post => K i
  | .stay => K i

/-- In stage at a knot. -/
structure At (i a j : ℕ) (r : Act) : Prop where
  year : r.Year a
  first : r.first i ≤ j
  last : j ≤ r.last i

/-- Both ends (use on positive slices). -/
structure During (i a j : ℕ) (r : Act) : Prop where
  start : r.At i a j
  stop : r.At i a (j + 1)

variable {i a j : ℕ} {r : Act}

theorem order (r : Act) (i) : r.first i < r.last i := by
  have := marker_order i
  rcases r with _ | (_ | _) | _ | (_ | _) | _ <;> dsimp only [first, last] <;> omega

/-- No pauses in an act in year 0. Later years simply `stay`, even across pauses. -/
theorem wet (hy : r.Year 0) (hj : j ∈ Ico (r.first i) (r.last i)) : Positive i j := by
  rw [positive_iff]
  have := marker_order i
  rcases hj with ⟨lo, hi⟩
  rcases r with _ | (_ | _) | _ | (_ | _) | _ <;>
    dsimp only [Year, first, last] at hy lo hi <;> omega

theorem Year.matches (h : Year 0 r) (i) :
    time i 0 (r.first i) = r.start ∧ time i 0 (r.last i) = r.stop i := by
  rcases r with _ | (_ | _) | _ | (_ | _) | _
  · exact ⟨time_origin i, time_arr i⟩
  · exact ⟨time_arr i, time_dona i⟩
  · exact ⟨time_dona_succ i, time_leave i⟩
  · exact ⟨time_leave_succ i, time_land i⟩
  · exact ⟨time_land i, time_assign i⟩
  · exact ⟨time_assign_succ i, time_issue i⟩
  · exact absurd h (lt_irrefl 0)

theorem Year.times (h : Year a r) :
    r.start ≤ time i a (r.first i) ∧ time i a (r.last i) ≤ r.stop i := by
  by_cases ha : a = 0
  · subst a
    exact ⟨(h.matches i).1.ge, (h.matches i).2.le⟩
  obtain rfl : r = stay := by cases r <;> first | rfl | exact (ha h).elim
  exact ⟨one_le_time h i _, (time_lt_last i a _).le⟩

theorem At.time_mem (h : At i a j r) : time i a j ∈ r.span i :=
  ⟨h.year.times.1.trans (time_mono _ _ h.first),
    (time_mono _ _ h.last).trans h.year.times.2, time_lt_last i a j⟩

theorem During.subset (h : During i a j r) :
    slice i a j ⊆ r.era i :=
  Ico_subset_Ico h.start.time_mem.1 h.stop.time_mem.2.1

theorem During.closed (h : During i a j r) :
    Icc (time i a j) (time i a (j + 1)) ⊆ r.span i :=
  fun _ ht => ⟨h.start.time_mem.1.trans ht.1,
    ht.2.trans h.stop.time_mem.2.1, ht.2.trans_lt h.stop.time_mem.2.2⟩

/-! ## Act selection -/

/-- Right view at a knot (two half-schedules separated by departure). -/
def right (i a j : ℕ) : Act :=
  if a ≠ 0 then .stay
  else if j ≤ leave i then
    if dona i < j then .hold .post
    else if j < arr i then .dock
    else .hold .pre
  else
    if assign i < j then .duet .post
    else if j < land i then .sail
    else .duet .pre

private theorem right_spec (hj : j ≤ K i) :
    At i a j (right i a j) ∧ (Positive i j → j < (right i a j).last i) := by
  unfold right
  split_ifs <;> refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  all_goals
    simp only [Year, first, last, positive_iff]
    first | assumption | omega

theorem at_right (hj : j ≤ K i) : At i a j (right i a j) :=
  (right_spec hj).1

theorem during_right (hj : Positive i j) : During i a j (right i a j) :=
  let b := right_spec (a := a) hj.lt.le
  ⟨b.1, b.1.year, b.1.first.trans j.le_succ, b.2 hj⟩

theorem At.agree {X : Type*} (h : At i a j r) (v : Act → X)
    (ha : a = 0 → j = arr i → v (.hold .pre) = v .dock)
    (hl : a = 0 → j = land i → v (.duet .pre) = v .sail) :
    v (right i a j) = v r := by
  rcases h with ⟨hy, hj, hk⟩
  unfold right
  have ad := arr_lt i
  have dv := (Nat.lt_succ_self _).trans (dona_lt i)
  have vl := (Nat.lt_succ_self _).trans (leave_lt i)
  have la := land_lt i
  rcases r with _ | (_ | _) | _ | (_ | _) | _ <;>
    dsimp only [Year, Act.first, Act.last] at hy hj hk
  · rw [ite_eq_right (not_not.mpr hy), ite_eq_left (hk.trans (ad.trans dv).le),
      ite_eq_right (hk.trans ad.le).not_gt]
    split
    · rfl
    · exact ha hy (le_antisymm hk (by order))
  · rw [ite_eq_right (not_not.mpr hy), ite_eq_left (hk.trans dv.le),
      ite_eq_right hk.not_gt, ite_eq_right hj.not_gt]
  · rw [ite_eq_right (not_not.mpr hy), ite_eq_left hk, ite_eq_left (Nat.lt_of_succ_le hj)]
  · rw [ite_eq_right (not_not.mpr hy), ite_eq_right (Nat.lt_of_succ_le hj).not_ge,
      ite_eq_right (hk.trans la.le).not_gt]
    split
    · rfl
    · exact hl hy (le_antisymm hk (by order))
  · rw [ite_eq_right (not_not.mpr hy), ite_eq_right (vl.trans_le hj).not_ge,
      ite_eq_right hk.not_gt, ite_eq_right hj.not_gt]
  · have aj := Nat.lt_of_succ_le hj
    rw [ite_eq_right (not_not.mpr hy), ite_eq_right (vl.trans (la.trans aj)).not_ge, ite_eq_left aj]
  · rw [ite_eq_left hy.ne']

/-! ## Intervals for combining and posing the chamber scenes. -/

omit [Calendar] p

variable {k : Take} {t : ℝ}

theorem duet_span (h : t ∈ (duet k).span i) :
    t ∈ k.main i ∧ t ∈ Passage.issue.leg := by
  cases k
  · exact ⟨⟨h.1, h.2.1⟩, h.1, h.2.1.trans (by show (0.18 : ℝ) ≤ 1; norm_num)⟩
  · exact ⟨⟨h.1, h.2.2⟩, le_trans (by show (0.13 : ℝ) ≤ 0.18; norm_num) h.1, h.2.1⟩

theorem stay_era (h : t ∈ stay.era i) : t ∈ Take.post.main i :=
  ⟨le_trans (by show (0.18 : ℝ) ≤ 1; norm_num) h.1, h.2⟩

theorem stay_span (h : t ∈ stay.span i) : t ∈ Take.post.main i :=
  stay_era ⟨h.1, h.2.2⟩

theorem duet_era (h : t ∈ (duet k).era i) :
    t ∈ Ico k.mainStart (k.mainStop i) ∧ t ∈ Ico 0.13 1 := by
  cases k
  · exact ⟨h, h.1, h.2.trans (by show (0.18 : ℝ) < 1; norm_num)⟩
  · exact ⟨⟨h.1, h.2.trans (Age.R.good i).one_lt_last⟩,
      le_trans (by show (0.13 : ℝ) ≤ 0.18; norm_num) h.1, h.2⟩

end Act

omit p

theorem Take.main_time {i} {k : Take} :
    Ico k.mainStart (k.mainStop i) ⊆ k.main i := by
  cases k
  · exact Ico_subset_Icc_self
  · exact Subset.rfl

theorem hold_time {i} {k : Take} {t} (ht : t ∈ (Act.hold k).era i) : t ∈ Ico 0.02 0.055 := by
  cases k
  · exact Ico_subset_Ico_right (by show (0.027 : ℝ) ≤ _; norm_num) ht
  · exact Ico_subset_Ico_left (by show _ ≤ (0.027 : ℝ); norm_num) ht

end StableCascade.PhysicalCascade

end

end OAI.MathematicalPhysics.NavierStokes
