module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.Duty

/-!
# A neutral configuration

The coordinates in the neutral solution of ADS (`janchor`)
include real, reversal-invariant amplitudes. We keep their signs:
one of the balancing variables effectively flips a sign in a
Reserve lock. On top of the catalog's fixed carrier shift we put a
velocity, which pays for the residual cost per power. It annihilates
the locks; on Tanner waves we will not need one at all. It needn't
put us on mesh until after a final rounding.

The rest of the coordinates are:

* The station jump data, in free Darboux coordinates (badge);
  we obtain the station jump itself by a reset, later.
* High mismatch data (script), allowing us to track a relaxed form
  of matching (to be corrected).
* A small width, bounding the frequency extent of badge data.

Here **width** plays an active role: we can spend it, increasing
the width at each iteration to make our estimates hold exactly
where we need them.

We specify these data and their size/range restrictions. There will
also be configurations mid-insertion, with one **pending** team:
its amplitudes and velocities are zero.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped FastAdd

variable [Zoom]

open Soft Pod.Duty

namespace Book

/-- Signed wave amplitudes and velocities. -/
structure Game (b : Book) where
  amp : b.Wave → K
  vel : b.Wave → K

def Game.power {b : Book} (g : b.Game) (i : b.Wave) := g.amp i ^ 2

/-- Coordinates on the working station. -/
structure Dock (b : Book) extends b.Game where
  width : ℝ
  badge : Ribbon
  script : Ribbon

end Book

variable [Request] [Design] [Forecast]

namespace Cabin

variable (s : Stage)

/-! ## Allowances -/

abbrev bondFee := s.fy s.e
abbrev labor := bondFee s + s.ny (s.v 230.474)

abbrev velPay (e : ℤˣ) := sidePower s e - labor s

abbrev badgePay := 2 * s.rCost - s.ny (s.v 230.472)

abbrev scriptPay := signal s - s.fy (s.v 208)

def margin : Team → ℝ
  | .soloR | .soloT => s.ny (s.v 230.295)
  | .reserve => s.ny (s.v 230.212)
  | .tanner => bondFee s / 10

/-- Free, real, reversible and frequency-restricted. -/
structure JumpData (w : ℝ) (y : Ribbon) : Prop where
  pad : Pad w y
  free : keep s 0 y = y
  reality : conjR y = y
  reversible : revR y = y

end Cabin

namespace Album

open Cabin

variable (a : Album)

/-- Amplitude relative to nominal. -/
def fraction (g : a.Game) (i : a.Wave) := g.amp i / a.amp i

variable (s : Stage)

structure Admissible (p : Option Team) (g : a.Game) : Prop where
  lifts_amp : Lifts g.amp
  lifts_vel : Lifts g.vel

  ann : Pod.Annihilates a.toBook g.vel
  fixed (i) : a.team i = .tanner → g.vel i = 0
  price_vel (i) : Price (velPay s (a.side i)) (g.vel i)

  fraction_sq (i) : p ≠ some (a.team i) →
    Price (margin s (a.team i)) (a.fraction g i ^ 2 - 1)
  fraction (i) : p ≠ some (a.team i) → a.team i ≠ .reserve →
    Price (margin s (a.team i)) (a.fraction g i - 1)

  zero_amp (i) : p = some (a.team i) → g.amp i = 0
  zero_vel (i) : p = some (a.team i) → g.vel i = 0

structure Aboard (w : ℝ) (p : Option Team) (d : a.Dock) : Prop
    extends a.Admissible s p d.toGame where
  wide : w ≤ d.width
  thin : d.width < 10 * w

  badge : JumpData s d.width d.badge
  price_badge : Price (badgePay s) d.badge
  script : JumpData s s.bandN d.script
  high (u : Soft.Mark) : u ∈ LowMark s → d.script u = 0
  price_script : Price (scriptPay s) d.script

end Album

namespace Cabin.JumpData

variable {s : Stage} {w w' : ℝ} {x y : Ribbon}

open scoped ComplexConjugate

/-- Per-coordinate support restrictions. -/
def Here (s : Stage) (w : ℝ) (a : Soft.Mark) : Prop :=
  Price (-w) a.key.val ∧ Free s 0 a ∧ ¬ a.key.val < 0

theorem here (h : JumpData s w x) {a : Soft.Mark} (ha : x a ≠ 0) :
    Here s w a := by
  refine ⟨h.pad.freq a ha, ?_, ?_⟩
  · by_contra e
    exact ha ((congrFun h.free a).symm.trans (ite_eq_right e))
  · intro e
    have hn := congrFun h.reversible a
    rw [revR, ite_eq_left e] at hn
    exact ha (neg_eq_self.mp hn)

theorem real (h : JumpData s w x) (a) : conj (x a) = x a :=
  congrFun h.reality a

theorem make (hl : Lifts x)
    (h : ∀ a, x a ≠ 0 → Here s w a)
    (r : ∀ a, conj (x a) = x a) :
    JumpData s w x where
  pad := ⟨hl, fun a ha => (h a ha).1⟩
  free := by
    funext a
    by_cases e : x a = 0
    · simp [keep, mask, e]
    · exact ite_eq_left (h a e).2.1
  reality := funext r
  reversible := by
    funext a
    by_cases e : x a = 0
    · simp [revR, e]
    · exact ite_eq_right (h a e).2.2

theorem zero : JumpData s w 0 :=
  make (.const _) (fun _ h => (h rfl).elim) (fun _ => map_zero _)

theorem wider (h : JumpData s w x) (hw : w ≤ w') :
    JumpData s w' x :=
  { h with pad := ⟨h.pad.lifts, fun a ha => (h.pad.freq a ha).mono (neg_le_neg hw)⟩ }

theorem add (h : JumpData s w x) (k : JumpData s w y) :
    JumpData s w (x + y) := by
  refine make (h.pad.lifts.add k.pad.lifts) (fun a ha => ?_) (fun a => ?_)
  · by_cases e : x a = 0
    · rw [Pi.add_apply, e, zero_add] at ha
      exact k.here ha
    · exact h.here e
  · rw [Pi.add_apply, map_add, h.real, k.real]

theorem neg (h : JumpData s w x) : JumpData s w (-x) := by
  refine make h.pad.lifts.neg (fun a ha => h.here (neg_ne_zero.mp ha)) (fun a => ?_)
  rw [Pi.neg_apply, map_neg, h.real]

theorem sub (h : JumpData s w x) (k : JumpData s w y) :
    JumpData s w (x - y) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem cut (h : JumpData s w x) {P : Soft.Mark → Prop} (hp : Lifts P) :
    JumpData s w (mask P x) := by
  classical
  refine make (hp.if_then_else h.pad.lifts (.const _)) (fun a ha => h.here ?_) (fun a => ?_)
  · intro e
    exact ha (by simp [mask, e])
  · rw [mask]
    split
    · exact h.real a
    · exact map_zero _

theorem pins_zero (h : JumpData s w x) : pins s 0 x = 0 := by
  funext a
  by_cases e : x a = 0
  · simp [pins, mask, e]
  · exact ite_eq_right (h.here e).2.1.1

theorem awake (h : JumpData s w x) : AwakeData s w x :=
  ⟨h.pad, h.reality, h.reversible, by rw [sight, h.pins_zero, h.free, zero_add]⟩

end Cabin.JumpData

theorem Album.Aboard.highNote {a : Album} {s : Stage} {w : ℝ} {p : Option Team} {d : a.Dock}
    (h : a.Aboard s w p d) : HighNote s 0 d.script :=
  ⟨h.script.pad, h.script.free, h.high⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
