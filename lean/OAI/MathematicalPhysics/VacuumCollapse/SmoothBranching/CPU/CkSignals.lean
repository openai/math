module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.SoftDefs

/-!
# Signal arithmetic on the chamber (vocabulary)

See Ck1–3. Internal maps give:

* quartic sources on four signed fields;
* routing maps from logic signals to logic or writing signals;
* raw writing source of a writing signal (the source fed into replay).

There are two versions of the routing map. One uses only enabled emissions.
These are the ones we'll need an accurate formula for, down to the actual
through-passage operators (but even then, only for certain inputs). For
the rest, coarse mapping properties, with the write-label bonuses (Ck9.1),
will suffice.

Each signal uses just four fields. These may contain data at many copies
of many gates; we can keep everything in chamber spaces. Terms on a shelf
store data in both banks, with normalizations always at the appropriate
calendar scales.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra Param

abbrev Terms := Fin 4 → CFld

def twiceReal (f : CFld) : Fld :=
  fun x i => 2 * (f x i).re

def orient (f : Terms) : Terms :=
  fun j => if j < 2 then f j else star (f j)

def SignalBall [Clock] (d : Hy ℝ) (f : Hy Terms) : Prop :=
  ∀ j : Fin 4, Ch 1 d (f j)

def SignalPath [Clock] [Scale] (c : Hy ℝ) (f : Hy (ℝ → Terms)) : Prop :=
  ∀ j : Fin 4, ChPath c (fun t => f t j)

/-- Allowed extra charge in the envelope estimate: a further cost of
`b` powers at label `u` of the slot `j`. -/
def EnvTag [Scale] (j : Fin 4) (u b : Hy ℝ) : Prop :=
  Ev (b = 0) ∨ (j = 0 ∧ ∃ c : Hy ℝ, Std YY c ∧ Ev (0 ≤ c ∧ c ≤ σE) ∧
    hh ^ c ≲[sub] |u| ∧ Ev (b = (σE - c) * S))

inductive Shelf
  | logic
  | write
  deriving Inhabited, DecidableEq

/-- The first argument is always the low variation `n`. -/
class Quartic where
  /-- Quartic source on the given slots (no sign insertion). -/
  qRoot : Hy (Fld → Terms → CFld)

/-- Again, the first argument is `n`. -/
class Signals where
  /-- Routing map from logic terms. -/
  qOut : Hy (Fld → Shelf → Terms → Terms)
  /-- Same but emitting only on the schedule. -/
  qSched : Hy (Fld → Shelf → Terms → Terms)
  /-- Replay source on writing terms. -/
  writing : Hy (Fld → Terms → Fld)

export Quartic (qRoot)
export Signals (qOut qSched writing)

/-- Version of the logic map using the actual solution process,
on inputs (`R`, `f`, tentative logic signal). We must solve
`live R f E = E`, up to negligible error. -/
class LiveGate where
  live : Hy (Fld → Fld → Terms → Terms)

export LiveGate (live)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
