module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CodeCalendarParam
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.Aut
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.Dither

/-!
# Printing with a finite alphabet

Output API for the digital computation (Vg, Vh; use in Vi–l).
`Frames` describes a trajectory for the printing automaton, for one
printer. In particular the transmission between years is local,
even though it moves across two banks. Within a year evolution is
nearest-neighbor with a single rule.

In frozen mode (constant calendar, used for VI), ticks range over
all of ℤ with no inter-year transmission or powering down. The
same validity contract applies even at years never scheduled.

The guard here has prescribed bits (see `Grid.guardBit` elsewhere),
rather than coming from the dither guarantee.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

noncomputable section

/-! ## Print timing -/

namespace Calendar

variable (c : Calendar)

/-- Integer extension of `tick` (cycle time of a tick). -/
def itick (y : ℕ) (t : ℤ) : ℤ := c.step y (t - c.prep y)

lemma itick_natCast (y) (t : ℕ) : c.itick y t = c.tick y t := rfl

lemma itick_zero (y) : c.itick y 0 = c.land y := c.tick_zero y

lemma itick_prep (y) : c.itick y (c.prep y) = c.start y := c.tick_prep y

lemma itick_prep_add (y i) : c.itick y (c.prep y + i) = c.step y i := by
  rw [itick, add_sub_cancel_left]

lemma itick_succ (y i) : c.itick y (i+1) = c.itick y i + c.macroCycles y := by
  rw [itick, add_sub_right_comm, step_add_one, itick]

lemma itick_strictMono (y) : StrictMono (c.itick y) :=
  fun _ _ h => c.step_strictMono y (by omega)

/-- Intended destination macro from tick t of year y
(meaningful when this is in year y). -/
def printMacro (y : ℕ) (t : ℤ) : ℤ := c.startMacro y + (t + 1 - (c.prep y : ℤ))

/-- True on precisely the ticks used to print. -/
def Printing (y : ℕ) (t : ℤ) : Prop := c.yearOfMacro (c.printMacro y t) = y

def printTick (a : ℤ) : ℤ :=
  let y := c.yearOfMacro a
  a - c.startMacro y + c.prep y - 1

/-- Tick used in running mode to hand off data for year y+1. -/
def sendTick (y : ℕ) : ℤ := c.prep y + c.beforeSend y

/-- In running mode, tick from which the automaton is known to be off
(n is the tile count). -/
def offTick (y n : ℕ) : ℤ := c.prep y + c.yearMacros y + n

/-- Tick is within the domain of the frame trajectory
(including its blank tail). -/
def Awake (t : ℤ) : Prop := c.stop = none → 0 ≤ t

def Sends (y : ℕ) (t : ℤ) : Prop := c.stop = none ∧ t = c.sendTick y

def Lands (t : ℤ) : Prop := c.stop = none ∧ t = 0

instance (t) : Decidable (c.Awake t) := by unfold Awake; infer_instance
instance (t) : Decidable (c.Lands t) := by unfold Lands; infer_instance
instance (y t) : Decidable (c.Sends y t) := by unfold Sends; infer_instance

lemma awake_pred {t} :
    c.Awake (t-1) ↔ c.Awake t ∧ ¬ c.Lands t := by
  unfold Awake Lands
  by_cases h : c.stop = none
  · simp only [h, true_implies, true_and]; omega
  · simp [h]

lemma Awake.succ {c : Calendar} {t} (h : c.Awake t) : c.Awake (t+1) ∧ ¬ c.Lands (t+1) := by
  rwa [← awake_pred, add_sub_cancel_right]

lemma sendTick_pos (y) : 0 < c.sendTick y := by
  have := c.prep_pos y
  unfold sendTick
  omega

lemma printMacro_strictMono (y) : StrictMono (c.printMacro y) := by
  intro i j h
  unfold printMacro
  omega

lemma printing_iff [Runs c] {y} (hy : 0 < y) (t) :
    c.Printing y t ↔ c.prep y ≤ t + 1 ∧ t + 1 < c.prep y + c.yearMacros y := by
  rw [Printing, yearOfMacro_eq_iff, startMacro_succ, printMacro]
  omega

lemma awake_printing {y t} (hy : 0 < y) (h : c.Printing y t) : c.Awake t := by
  intro run
  let : Runs c := ⟨run⟩
  rw [c.printing_iff hy] at h
  have := c.prep_pos y
  omega

lemma printMacro_printTick (a) :
    c.printMacro (c.yearOfMacro a) (c.printTick a) = a := by
  dsimp only [printMacro, printTick]
  omega

lemma printing_printTick (a) :
    c.Printing (c.yearOfMacro a) (c.printTick a) := by
  rw [Printing, c.printMacro_printTick a]

lemma printTick_printMacro {y t} (h : c.Printing y t) :
    c.printTick (c.printMacro y t) = t := by
  unfold Printing at h
  dsimp only [printTick]
  rw [h, printMacro]
  omega

lemma itick_printing {y t} (h : c.Printing y t) :
    c.itick y (t+1) = c.macroCycle (c.printMacro y t) := by
  unfold Printing at h
  dsimp only [macroCycle]
  rw [h, printMacro, add_sub_cancel_left, itick, step]

lemma itick_printTick (a) :
    c.itick (c.yearOfMacro a) (c.printTick a) + c.macroCycles (c.yearOfMacro a)
      = c.macroCycle a := by
  rw [← itick_succ, c.itick_printing (c.printing_printTick a), c.printMacro_printTick a]

lemma itick_sendTick (y) : c.itick y (c.sendTick y) = c.send y :=
  c.itick_prep_add y _

lemma printing_sendTick [Runs c] {y} (hy : 0 < y) : c.Printing y (c.sendTick y) := by
  rw [c.printing_iff hy, sendTick, yearMacros, afterSend]
  have := Nat.mul_pos (c.M_pos (y+1)) (c.macroCycles_pos (y+1))
  omega

lemma sendTick_lt_offTick (y n) : c.sendTick y < c.offTick y n := by
  rw [sendTick, offTick, yearMacros]
  have := c.afterSend_pos y
  omega

lemma printing_lt_offTick [Runs c] {y t} (hy : 0 < y) (h : c.Printing y t) (n) :
    t < c.offTick y n := by
  rw [c.printing_iff hy] at h
  rw [offTick]
  omega

lemma printTick_lt_offTick [Runs c] {a} (h : 0 < c.yearOfMacro a) (n) :
    c.printTick a < c.offTick (c.yearOfMacro a) n :=
  c.printing_lt_offTick h (c.printing_printTick _) n

end Calendar

/-! ## Trajectories and observations -/

namespace Code

/-- Sequence of configurations. -/
structure Frames where
  /-- Symbol per year, tick and tile. -/
  state : ℕ → ℤ → ℤ → ℕ
  deriving Inhabited

/-- Printing guarantee for spectrum requests `g` (by macro)
and send-time guard bits `gd` (by tile), at one year. -/
structure Frames.Valid (f : Frames) (c : Calendar) (x : Grid)
    (a : Aut) (s : FilterShape) (y : ℕ) (ε : ℝ)
    (g : ℤ → ℝ → ℂ) (gd : ℤ → Bool) : Prop where
  mem (t i) : f.state y t i ∈ a.syms
  band {t i} : f.state y t i ≠ 0 → 0 ≤ i ∧ i < x.count y
  off {t} : c.stop = none → c.offTick y (x.count y) ≤ t → ∀ i, f.state y t i = 0
  boot : c.stop = none → ∀ i, f.state y 0 i = 0 ∨ f.state y 0 i ∈ a.boots
  edges {i} : c.stop = none → f.state y 0 i ≠ 0 →
    i < ((c.base y ^ 16 : ℕ) : ℤ) ∨ (x.count y : ℤ) - x.d ≤ i
  step {t} : c.Awake t → ∀ i, f.state y (t+1) i = a.step (fun j => f.state y t (i + nbr j))
  print {t} : c.Printing y t →
    s.Good x y ε (g (c.printMacro y t)) (fun i => a.print (f.state y t i))
  print_off {t} : ¬ c.Printing y t → ∀ i, a.print (f.state y t i) = false
  guard : c.stop = none → ∀ i, a.guard (f.state y (c.sendTick y) i) = gd i
  guard_off {t} : ¬ c.Sends y t → ∀ i, a.guard (f.state y t i) = false
  tx : c.stop = none → ∀ q,
    a.tx (f.state y (c.sendTick y) (x.index y q)) = f.state (y+1) 0 (x.index (y+1) q)
  tx_off {t} : ¬ c.Sends y t → ∀ i, a.tx (f.state y t i) = 0

lemma Frames.Valid.printTick {f : Frames} {c : Calendar} {x a s k ε g gd}
    (h : f.Valid c x a s (c.yearOfMacro k) ε g gd) :
    s.Good x (c.yearOfMacro k) ε (g k)
      (fun i => a.print (f.state (c.yearOfMacro k) (c.printTick k) i)) := by
  simpa only [c.printMacro_printTick k] using h.print (c.printing_printTick k)

/-! ## Fixed press -/

open Ultra Param

/-- One automaton and shape for the construction. -/
class Press where
  aut : Hy Aut
  shape : Hy FilterShape

class PressOK [Press] : Prop where
  std_aut : Std 1030 Press.aut
  std_shape : Std YY Press.shape
  order : Ev (Press.shape.Order cpOrder)

end Code

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
