module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CA.Universal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CodePress

/-!
# Running-calendar jobs for the CA

How to issue given bits (later: prescription by payload and dither
computation). This file handles:

* calendar clusters, date bits and scheduling;
* transmission by sending Boot symbols;
* reduction of `Frames.Valid` to command correctness.

Only four output slots are needed per event, by placing anchors near
all ticks where outputs can change.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CA

set_option autoImplicit false

@[expose] public section
noncomputable section

open Code

/-- One year. -/
structure Book where
  c : Calendar
  x : Grid
  y : ℕ

namespace Book

variable (r : Book)

/-! ## Timing -/

def n := r.x.count r.y
def bitsN := (r.x.tile - r.x.edge)*r.y + 1
def d := r.x.d
def w := r.c.base r.y ^ 8
def nextW := r.c.base (r.y+1) ^ 8

def M := r.c.M r.y
def final := r.c.finalPlate r.y
def prep := r.c.prep r.y
def send := r.c.prep r.y + r.c.beforeSend r.y
def last := r.final + 2
def finish := r.prep + r.c.yearMacros r.y

/-- Anchor tick for event b. Events through `final` correspond to plates;
then send and end. -/
def anchor (b : ℕ) :=
  if b = r.last then r.finish else r.prep + 1 + b*r.M

/-- Date in epochs. -/
def date (b : ℕ) := r.anchor b / r.n

lemma n_pos : 0 < r.n := r.x.count_pos _
lemma n_eq : r.n = 2^r.bitsN := r.x.count_eq _
lemma d_pos : 0 < r.d := r.x.d_pos

lemma w_mul : r.w*r.w = r.c.base r.y ^ 16 := (pow_add _ 8 8).symm

lemma finish_eq :
    r.finish = r.send + 1 + r.c.M (r.y+1)*r.c.macroCycles (r.y+1) := by
  simp only [finish, prep, Calendar.yearMacros, Calendar.afterSend, send, Nat.add_assoc]

lemma anchor_early {b} (l : b < r.last) :
    r.anchor b = r.prep + 1 + b*r.M :=
  ite_eq_right l.ne

lemma anchor_zero : r.anchor 0 = r.prep + 1 := by
  rw [r.anchor_early (by unfold last; omega), zero_mul, add_zero]

lemma anchor_send : r.anchor (r.final+1) = r.send + 1 := by
  rw [r.anchor_early (by unfold last; omega), add_right_comm]
  rfl

lemma anchor_last : r.anchor r.last = r.finish := ite_eq_left rfl

lemma anchor_gap {b} (l : b < r.last) :
    r.anchor b + r.M ≤ r.anchor (b+1) := by
  rcases (show b+1 ≤ _ from l).lt_or_eq with lt|eq
  · rw [r.anchor_early l, r.anchor_early lt, Nat.succ_mul, ← add_assoc]
  · rw [eq, anchor_last, finish_eq]
    have : b = r.final+1 := Nat.succ.inj eq
    rw [this, anchor_send]
    exact Nat.add_le_add_left
      ((r.c.M_monotone (Nat.le_succ _)).trans
        (Nat.le_mul_of_pos_right _ (r.c.macroCycles_pos _))) _

lemma anchor_mono {a b} (e : a ≤ b) (l : b ≤ r.last) :
    r.anchor a ≤ r.anchor b := by
  induction b, e using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
      exact (ih (by omega)).trans ((Nat.le_add_right ..).trans (r.anchor_gap l))

lemma anchor_min {b} (l : b ≤ r.last) : r.M ≤ r.anchor b := by
  apply le_trans _ (r.anchor_mono (Nat.zero_le _) l)
  rw [anchor_zero, prep, r.c.prep_add_one]
  exact Nat.le_mul_of_pos_right _ (r.c.macroCycles_pos _)

/-! ### Date formulas -/

def logM := r.c.base r.y ^ 16
def logNextM := r.c.base (r.y+1) ^ 16
def lo (b : ℕ) := r.c.macroCycles (r.y-1) + min b (r.final+1)
def hi (b : ℕ) := if b = r.last then r.c.macroCycles (r.y+1) else 0

lemma M_eq : r.M = 2^r.logM := r.c.M_eq _

lemma anchor_shift {b} (l : b ≤ r.last) :
    r.anchor b = 2^r.logNextM * r.hi b + 2^r.logM * r.lo b := by
  have base a (e : a < r.last) :
      r.anchor a = 2^r.logM * (r.c.macroCycles (r.y-1) + a) := by
    rw [r.anchor_early e, prep, r.c.prep_add_one, ← M_eq, mul_add, mul_comm a]; rfl
  rcases l.eq_or_lt with rfl|lt
  · rw [anchor_last, finish_eq, ← anchor_send, base _ (by unfold last; omega), add_comm]
    rw [hi, ite_eq_left rfl, lo, min_eq_right (by unfold last; omega), r.c.M_eq]
    rfl
  · rw [base _ lt, hi, ite_eq_right lt.ne, mul_zero, zero_add, lo,
      min_eq_left (Nat.le_of_lt_succ lt)]

/-- Numerical hypotheses. -/
structure OK : Prop where
  year : 0 < r.y
  big : 6 ≤ r.M
  short : r.finish < 2^r.n
  align : r.n ∣ r.M
  separate : r.send + 1 < 2 ^ r.logNextM
  room : r.w*r.w ≤ r.n
  wide : r.d ≤ r.w
  repeatW : r.d ∣ r.nextW

variable {r}

namespace OK

variable (o : r.OK)
include o

lemma date_mul {b} (l : b ≤ r.last) : r.date b * r.n = r.anchor b := by
  have dvd : r.n ∣ 2 ^ r.logNextM := by
    refine dvd_trans o.align ?_
    rw [M_eq]
    apply pow_dvd_pow
    unfold logM logNextM
    rw [r.c.base_eq, r.c.base_eq]
    exact Nat.pow_le_pow_left
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.le_succ _))) _
  apply Nat.div_mul_cancel
  rw [r.anchor_shift l, ← M_eq]
  exact dvd_add (dvd_mul_of_dvd_left dvd _) (dvd_mul_of_dvd_left o.align _)

lemma date_bit {b} (l : b ≤ r.last) (i) :
    (r.date b).testBit i =
      let k := i + r.bitsN
      if k < r.logNextM then
        if k < r.logM then false else (r.lo b).testBit (k-r.logM)
      else (r.hi b).testBit (k-r.logNextM) := by
  have small : 2 ^ r.logM * r.lo b < 2 ^ r.logNextM := by
    apply lt_of_le_of_lt _ o.separate
    rw [← anchor_send]
    rw [r.anchor_shift (by unfold last; omega)]
    refine le_trans ?_ (Nat.le_add_left ..)
    apply Nat.mul_le_mul_left
    unfold lo
    omega
  rw [date, n_eq, Nat.testBit_div_two_pow, r.anchor_shift l,
    Nat.testBit_two_pow_mul_add _ small, Nat.testBit_two_pow_mul]
  by_cases e : i+r.bitsN < r.logM
  · simp [e, e.not_ge]
  · simp [e, Nat.le_of_not_gt e]

end OK

/-! ## Slots and output changes -/

variable (r)

abbrev Ask := Option (ℕ × Fin 3)

open Classical in
def ask (t : ℕ) : Ask :=
  if r.c.Printing r.y t then
    let a := r.c.printMacro r.y t
    some (r.c.plateOfMacro a, r.c.slot a)
  else none

/-- Print interval for plate b: [anchor-2, stop). -/
def stop (b : ℕ) :=
  if b = r.final then r.finish - 1 else r.anchor (b+1) - 2

/-- Ask formula at slot j (at anchor−3+j). -/
def askSlot (b : ℕ) (j : Fin 4) : Ask :=
  if b ≤ r.final then
    if j.val = 0 then
      if b = 0 then none else some (b-1, 2)
    else some (b, if j.val = 1 then 0 else 1)
  else if b = r.final+1 then some (r.final,1)
  else if j.val < 2 then some (r.final, if j.val = 1 then 2 else 1)
  else none

def sending (b : ℕ) (j : Fin 4) : Bool := decide (b = r.final+1 ∧ j.val = 2)

namespace OK
variable {r} (o : r.OK)
include o

lemma anchor_large {b} (l : b ≤ r.last) : 6 ≤ r.anchor b :=
  o.big.trans (r.anchor_min l)

lemma spaced {a b} (e : a < b) (l : b ≤ r.last) :
    r.anchor a + 6 ≤ r.anchor b :=
  (Nat.add_le_add_left o.big _).trans
    ((r.anchor_gap (Nat.lt_of_lt_of_le e l)).trans (r.anchor_mono e l))

lemma send_space :
    6 ≤ r.anchor r.final ∧ r.anchor r.final + 6 ≤ r.send+1 ∧ r.send+1+6 ≤ r.finish := by
  rw [← anchor_send, ← anchor_last]
  have l : r.final+1 < r.last := by unfold last; omega
  exact ⟨o.anchor_large (by omega), o.spaced (by omega) l.le, o.spaced l le_rfl⟩

lemma prev_space {b} (e : b < r.final) :
    6 ≤ r.anchor b ∧ r.anchor b + 6 ≤ r.anchor (b+1) :=
  have l : b < r.last := by unfold last; omega
  ⟨o.anchor_large l.le, o.spaced (by omega) l⟩

lemma interval {b} (e : b ≤ r.final) :
    6 ≤ r.anchor b ∧ r.anchor b + 4 ≤ r.stop b := by
  rw [stop]
  rcases e.eq_or_lt with rfl|l
  · rw [ite_eq_left rfl]; have := o.send_space; omega
  · rw [ite_eq_right l.ne]; have := o.prev_space l; omega

omit o in
lemma rel_first {b} (e : b ≤ r.final) (t) :
    r.c.printMacro r.y t - r.c.firstMacro r.y b = t+2 - (r.anchor b : ℤ) := by
  rw [r.anchor_early (by unfold last; omega), prep, M, Calendar.printMacro,
    Calendar.firstMacro, Int.natCast_add, Int.natCast_mul]
  omega

lemma rel_last {b} (e : b ≤ r.final) (t) :
    r.c.printMacro r.y t - r.c.lastMacro r.y b = t+1 - (r.stop b : ℤ) := by
  rw [stop, Calendar.lastMacro, ← final]
  rcases e.eq_or_lt with rfl|l
  · rw [ite_eq_left rfl, ite_eq_right (lt_irrefl _), r.c.startMacro_succ, Calendar.printMacro]
    have := o.send_space
    unfold finish prep at *
    omega
  · rw [ite_eq_right l.ne, ite_eq_left l]
    have := rel_first (b := b+1) l t
    have := o.prev_space l
    omega

variable [r.c.Runs]

lemma positions {b} (e : b ≤ r.final) (t : ℕ) :
    r.c.labelMacro (r.c.printMacro r.y t) = ⟨r.y, b⟩ ↔
    r.anchor b ≤ t+2 ∧ t < r.stop b := by
  have pos : (0 : Plate) < ⟨r.y, b⟩ := Plate.pos_iff.mpr (.inl o.year)
  rw [r.c.labelMacro_eq_iff (by exact e), r.c.baseMacro_next, imp_iff_right pos]
  dsimp only [Calendar.baseMacro]
  have := rel_first e t
  have := o.rel_last e t
  omega

lemma ask_here {b t} (e : b ≤ r.final) (l : r.anchor b ≤ t+2) (u : t < r.stop b) :
    r.ask t = some (b, if r.anchor b = t+2 then 0 else if t+1 = r.stop b then 2 else 1) := by
  obtain ⟨yr,ix⟩ := Plate.mk.inj ((o.positions e t).mpr ⟨l,u⟩)
  rw [ask, ite_eq_left (show r.c.Printing _ _ from yr)]
  dsimp only
  rw [r.c.slot_def, ix, yr]
  have := rel_first e t
  have := o.rel_last e t
  have f : r.c.printMacro r.y t = r.c.firstMacro r.y b ↔ r.anchor b = t+2 := by omega
  have g : r.c.printMacro r.y t = r.c.lastMacro r.y b ↔ t+1 = r.stop b := by omega
  simp only [f, g]

lemma printing (t : ℕ) :
    r.c.Printing r.y t ↔ r.anchor 0 ≤ t+2 ∧ t+1 < r.finish := by
  rw [anchor_zero, r.c.printing_iff o.year, finish, prep]
  omega

lemma ask_off {t} (e : t+2 < r.anchor 0 ∨ r.finish ≤ t+1) : r.ask t = none :=
  ite_eq_right (by rw [o.printing]; omega)

lemma ask_first_slot {b} (e : b ≤ r.final) :
    r.ask (r.anchor b - 3) = if b = 0 then none else some (b-1, 2) := by
  cases b with
  | zero =>
    rw [ite_eq_left rfl]
    have := o.anchor_large (Nat.zero_le _)
    exact o.ask_off (.inl (by omega))
  | succ b =>
    have := o.prev_space e
    have s : r.stop b = r.anchor (b+1)-2 := ite_eq_right (Nat.ne_of_lt e)
    rw [o.ask_here (Nat.le_of_lt e) (by omega) (by omega),
      ite_eq_right (Nat.succ_ne_zero _), ite_eq_right (by omega), ite_eq_left (by omega)]
    rfl

lemma ask_at {b} (l : b ≤ r.last) (j : Fin 4) :
    r.ask (r.anchor b - 3 + j.val) = r.askSlot b j := by
  unfold askSlot
  split
  · rename_i e
    split
    · rename_i eq
      rw [eq, Nat.add_zero, o.ask_first_slot e]
    · have := o.interval e
      rw [o.ask_here e (by omega) (by omega)]
      by_cases eq : j.val = 1
      · rw [ite_eq_left (by omega), ite_eq_left eq]
      · rw [ite_eq_right (by omega), ite_eq_right eq, ite_eq_right (by omega)]
  · have := o.send_space
    have s : r.stop r.final = r.finish - 1 := ite_eq_left rfl
    split
    · rename_i eq
      rw [eq, anchor_send, o.ask_here le_rfl (by omega) (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega)]
    · have e : b = r.last := by unfold last at *; omega
      rw [e, anchor_last]
      split
      · rw [o.ask_here le_rfl (by omega) (by omega), ite_eq_right (by omega)]
        split
        · rw [ite_eq_left (by omega)]
        · rw [ite_eq_right (by omega)]
      · exact o.ask_off (.inr (by omega))

omit [r.c.Runs] in
lemma send_at {b} (l : b ≤ r.last) (j : Fin 4) :
    decide (r.anchor b - 3 + j.val = r.send) = r.sending b j := by
  apply decide_eq_decide.mpr
  have := o.anchor_large l
  have := r.anchor_send
  rcases lt_trichotomy b (r.final+1) with e|rfl|e
  · have := o.spaced e (by unfold last; omega)
    omega
  · omega
  · have := o.spaced e l
    omega

lemma unchanged (t) (no : ∀ b, b ≤ r.last → ¬(r.anchor b ≤ t+4 ∧ t+1 ≤ r.anchor b)) :
    r.ask (t+1) = r.ask t := by
  by_cases yes : r.c.Printing r.y t
  swap
  · have q : ¬r.c.Printing r.y ((t+1:ℕ) : ℤ) := by
      rw [o.printing]
      rw [o.printing] at yes
      have := no 0 (by omega)
      omega
    rw [ask, ask, ite_eq_right yes, ite_eq_right q]
  let b := r.c.plateOfMacro (r.c.printMacro r.y t)
  unfold Calendar.Printing at yes
  have l : r.c.labelMacro (r.c.printMacro r.y t) = ⟨r.y, b⟩ := Plate.ext yes rfl
  have e : b ≤ r.final := by
    have := r.c.plateOfMacro_le (r.c.printMacro r.y t)
    rwa [yes] at this
  obtain ⟨a,z⟩ := (o.positions e t).mp l
  have := no b (by unfold last; omega)
  have end_ : t+2 < r.stop b := by
    unfold stop at z ⊢
    split
    · rename_i eq
      rw [ite_eq_left eq, ← anchor_last] at z
      rw [← anchor_last]
      have := no r.last le_rfl
      omega
    · rename_i ne
      rw [ite_eq_right ne] at z
      have := no (b+1) (by unfold last; omega)
      omega
  rw [o.ask_here e (by omega) (by omega), o.ask_here e a z]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

end OK

/-! ## The printing job -/

/-- One year's requested dither bits. -/
structure Bits where
  page : ℕ → Fin 3 → ℕ → Bool
  guard : ℤ → Bool

def Bits.get (p : Bits) (i : ℕ) : Ask → Bool
| none => false
| some (b,k) => p.page b k i

variable (p : Bits) (src : Op → ℕ)

def wire (i : ℤ) :=
  boot r.d (r.x.count (r.y+1)) r.nextW (r.y+1) src
    ((i - r.x.offset r.y) * r.d)

def packetOut (i : ℕ) (a : Ask) (s : Bool) : Out :=
  ⟨p.get i a, s && p.guard i, if s then r.wire src i else 0⟩

def goal (t i : ℕ) :=
  r.packetOut p src i (r.ask t) (decide (t = r.send))

def job : Job :=
  ⟨r.last, r.date, fun b i j =>
    r.packetOut p src i (r.askSlot b j) (r.sending b j)⟩

namespace OK
variable {r} (o : r.OK)
include o

lemma plan [r.c.Runs] : (r.job p src).Plan r.n (r.goal p src) := by
  have := o.send_space
  constructor
  · intro i _
    have := o.anchor_large (Nat.zero_le _)
    rw [goal, o.ask_off (.inl (by omega)), decide_eq_false (by omega)]
    rfl
  · intro i _ b l j
    dsimp only [job] at *
    rw [goal, o.date_mul l, o.ask_at l, o.send_at l]
  · intro t i _ ne
    dsimp only [job]
    by_contra q
    have no b (l : b ≤ r.last) : ¬(r.anchor b ≤ t+4 ∧ t+1 ≤ r.anchor b) := by
      rw [← o.date_mul l]
      exact fun e => q ⟨b,l,e⟩
    apply ne
    have z := no (r.final+1) (by unfold last; omega)
    rw [anchor_send] at z
    rw [goal, goal, o.unchanged t no, decide_eq_false (by omega), decide_eq_false (by omega)]
  · intro t i _ l
    dsimp only [job] at l
    rw [o.date_mul le_rfl, anchor_last] at l
    rw [goal, o.ask_off (.inr (by omega)), decide_eq_false (by omega)]
    rfl

lemma timing {time} (gap : (1 + r.n*(time+2))*r.n < r.M) :
    (r.job p src).Timing r.n time := by
  constructor
  · apply lt_of_mul_lt_mul_right _ (Nat.zero_le r.n)
    dsimp only [job]
    rw [o.date_mul (Nat.zero_le _)]
    exact gap.trans_le (r.anchor_min (Nat.zero_le _))
  · intro b l
    dsimp only [job] at *
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le r.n)
    rw [add_mul, o.date_mul l.le, o.date_mul (b := b+1) l]
    rw [add_mul] at gap
    have := r.anchor_gap l
    omega
  · dsimp only [job]
    rw [date, anchor_last]
    exact (Nat.div_le_self _ _).trans_lt o.short

lemma wire_eq (q : ℝ) :
    r.wire src (r.x.index r.y q) =
      boot r.d (r.x.count (r.y+1)) r.nextW (r.y+1) src (r.x.index (r.y+1) q) := by
  apply repeat_boot r.d_pos _ o.repeatW
  · rw [r.x.index_of_succ o.year, add_sub_cancel_left,
      Int.mul_ediv_cancel _ (Int.natCast_ne_zero.mpr r.d_pos.ne')]
    rfl
  · rw [r.x.count_succ o.year]
    exact dvd_mul_left _ _

lemma wire_zero {i : ℤ} (out : ¬(0 ≤ i ∧ i < r.n)) : r.wire src i = 0 := by
  rw [wire, boot, pad]
  apply ite_eq_right
  rintro ⟨lo,hi⟩
  rw [r.x.count_succ o.year, Int.natCast_mul] at hi
  have pos : 0 < (r.d : ℤ) := Int.natCast_pos.mpr r.d_pos
  have := nonneg_of_mul_nonneg_left lo pos
  have b : i - (r.x.offset r.y : ℤ) < ((2*r.x.inner r.y : ℕ) : ℤ) :=
    lt_of_mul_lt_mul_right (show _ * (r.d : ℤ) < _ * (r.d : ℤ) from hi) pos.le
  have := r.x.offset_add_twice_le r.y
  unfold n at out
  omega

end OK

/-! ## Execution and printing guarantee -/

def frames (c : Calendar) (x : Grid) (kit : Kit) (build : Build) : Frames :=
  ⟨fun y t => kit.orbit (build.hw (x.count y) (c.base y ^ 8) y) x.d t.toNat⟩

/-- Numerical width and gap requirements of a build. -/
structure Enough (build : Build) : Prop where
  reserve : build.reserve ≤ r.w
  gap : (1 + r.n*((2^r.w)^build.exponent + 2))*r.n < r.M

/-- Required behavior at one event and site. -/
def Issued (f : Command) (b i : ℕ) : Prop :=
  (f r.w (args r.w r.y src b i) 0).val = ((r.job p src).packet b i).encode

variable {r p src}

lemma d_min (r : Book) : 6 ≤ r.d := by
  have := r.x.tile_ge
  have := r.x.b_pos
  rw [d, r.x.d_eq]
  exact (show 6 ≤ 2^3 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))

lemma execute [r.c.Runs] (o : r.OK) {kit : Kit} (u : kit.Universal r.d)
    {build : Build} {f} (correct : build.Correct f) (enough : r.Enough build)
    (issued : ∀ b i, b ≤ r.last → i < r.n → r.Issued p (source build.prog) f b i) :
    kit.Success r.d (build.hw r.n r.w r.y)
      (r.job p (source build.prog)) (r.goal p (source build.prog)) := by
  obtain ⟨time,runs⟩ := correct _ _ _ _ enough.reserve o.room
    (o.timing p (source build.prog) enough.gap) issued
  have le : r.d ≤ r.n :=
    o.wide.trans ((Nat.le_mul_of_pos_right _ (r.d_pos.trans_le o.wide)).trans o.room)
  exact u r.d_min ⟨_, r.x.d_eq⟩ _ _ _ time le ⟨_, r.n_eq⟩ runs (o.plan _ _)

lemma pad_goal (o : r.OK)
    (guardBand : ∀ i : ℤ, ¬(0 ≤ i ∧ i < r.n) → p.guard i = false)
    (src) (t i) :
    pad r.n (r.goal p src t) i =
      ⟨if 0 ≤ i ∧ i < r.n then p.get i.toNat (r.ask t) else false,
       decide (t = r.send) && p.guard i,
       if t = r.send then r.wire src i else 0⟩ := by
  unfold pad
  split
  · rename_i m
    rw [goal, packetOut, Int.toNat_of_nonneg m.1]
    simp
  · rename_i m
    rw [guardBand i m, o.wire_zero _ m, ite_self, Bool.and_false]
    rfl

theorem valid [r.c.Runs] (o : r.OK) {kit : Kit} (u : kit.Universal r.d)
    {build : Build} {f} (correct : build.Correct f) (enough : r.Enough build)
    (issued : ∀ b i, b ≤ r.last → i < r.n → r.Issued p (source build.prog) f b i)
    (guardBand : ∀ i : ℤ, ¬(0 ≤ i ∧ i < r.n) → p.guard i = false)
    {s : FilterShape} {ε : ℝ} {g : ℤ → ℝ → ℂ}
    (dither : ∀ a, r.c.yearOfMacro a = r.y → s.Good r.x r.y ε (g a)
      (fun i => p.page (r.c.plateOfMacro a) (r.c.slot a) i.toNat)) :
    (frames r.c r.x kit build).Valid r.c r.x kit.aut s r.y ε g p.guard := by
  let F := frames r.c r.x kit build
  let src := source build.prog
  have boot (y i) : F.state y 0 i =
      kit.feed (CA.boot r.d (r.x.count y) (r.c.base y ^ 8) y src i) := by
    simp only [F, frames, Int.toNat_zero]; rw [Kit.orbit]; rfl
  have ok := execute o u correct enough issued
  have read (t i) : kit.aut.print (F.state r.y t i) =
        (if 0 ≤ i ∧ i < r.n then p.get i.toNat (r.ask t.toNat) else false) ∧
      kit.aut.guard (F.state r.y t i) = (decide (t = r.c.sendTick r.y) && p.guard i) ∧
      kit.aut.tx (F.state r.y t i) = kit.feed (if t = r.c.sendTick r.y then r.wire src i else 0) := by
    have h : kit.Reads (F.state r.y t i) (pad r.n (r.goal p src t.toNat) i) := ok.out t.toNat i
    have e : t.toNat = r.send ↔ t = r.c.sendTick r.y := by
      have := r.c.sendTick_pos r.y
      unfold Calendar.sendTick send at *
      omega
    rw [pad_goal o guardBand] at h
    simp only [e] at h
    exact h
  change F.Valid ..
  constructor
  · exact fun t i => kit.orbit_mem _ _ t.toNat i
  · exact fun {t i} => ok.band t.toNat i
  · intro t _ l i
    apply ok.off
    change r.date r.last * r.n + r.n ≤ t.toNat
    rw [o.date_mul le_rfl, anchor_last]
    unfold finish prep n
    unfold Calendar.offTick at l
    omega
  · intro _ i; rw [boot]; exact kit.good _
  · intro i _ ne
    rw [boot] at ne
    rw [← r.w_mul]
    refine boot_edges (a := r.y) (src := src) o.wide (r.d_pos.trans_le o.wide) ?_
    exact fun e => ne ((congrArg _ e).trans kit.zero)
  · intro t h i
    dsimp only [F, frames]
    have ht := h r.c.stop_none
    rw [show (t+1).toNat = t.toNat + 1 by omega, Kit.orbit]
  · intro t h
    have pos := r.c.awake_printing o.year h r.c.stop_none
    obtain ⟨e,b,l⟩ := dither _ h
    refine ⟨e,b,fun i z m => ?_⟩
    dsimp only
    rw [(read t i).1, ite_eq_left ⟨z,m⟩, ask, Int.toNat_of_nonneg pos, ite_eq_left h]
    exact l i z m
  · intro t h i
    have off : r.ask t.toNat = none := by
      by_cases pos : 0 ≤ t
      · rw [ask, Int.toNat_of_nonneg pos, ite_eq_right h]
      · exact o.ask_off (.inl (by have := o.anchor_large (Nat.zero_le _); omega))
    rw [(read t i).1, off]
    split <;> rfl
  · intro _ i
    rw [(read _ i).2.1, decide_eq_true rfl, Bool.true_and]
  · intro t h i
    rw [(read t i).2.1, decide_eq_false (fun e => h ⟨r.c.stop_none, e⟩), Bool.false_and]
  · intro _ q
    rw [(read _ _).2.2, ite_eq_left rfl, o.wire_eq, boot]
    rfl
  · intro t h i
    rw [(read t i).2.2, ite_eq_right (fun e => h ⟨r.c.stop_none, e⟩), kit.zero]

end Book

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CA
