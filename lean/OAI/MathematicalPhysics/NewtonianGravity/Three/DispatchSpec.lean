module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.VGate
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CLSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Mask.Recurrent

/-!
# From layout to scheduling

## Layout interface (§CH)

This is the complexity part of the pulse compiler contract,
independent of the analysis.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CH
open Filter NC

/-- Schedule of *letters*, for a single virtual gate at a given index
within the cycle. Takes size parameter, gate index and gate request.
Exact length is `k.letters`. -/
abbrev Compiler (d : ℕ) := ℕ → ℕ → VGate d → List (Letter d)

structure Compiler.Easy {d : ℕ} (k : Knobs) (c : Compiler d) : Prop where
  length : ∀ᶠ n in atTop, ∀ (i) (g : VGate d), i < k.pulses n → g.Small →
    (c n i g).length = k.letters n
  index {α : Type} {C : Ctx α} {i : α → ℕ} {g : α → VGate d}
      (hn : Tendsto C.n C.l atTop)
      (hi : Runs .nc C i)
      (hg : Runs .nc C g)
      (valid : ∀ᶠ x in C.l, i x < k.pulses (C.n x) ∧ (g x).Small) :
    Index .nc C (fun x => c (C.n x) (i x) (g x))

end OAI.MathematicalPhysics.NewtonianGravity.Three.CH

/-!
## Protected memory scheduler interface (§CL.1)

The code that computes a letter to issue at a given position is arbitrary up to a
rate. It can be set even after constructing downstream data (like the drift)
using the scheduler *itself*, since we allow the code to be supplied as a field
in the setting.

This lets us construct the scheduler without knowing the final letter compiler
(or its constants). Its exact amounts of padding are also fixed in advance.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CL

open Filter NC Mask

/-- Scheduler taking the size index and setting. -/
abbrev Sequencer (D : Dim) (A : Type) := ℕ → Setting D → Recurrent A

/-- Eventually all capacities at least `mem` work. The reset state 0 always emits a hatch.

`specialize`: if we can index the desired letter schedule `w` given the setting
(only needed on settings of interest), then one fixed code works:
eventually, at any such setting with that microcode and schedule of proper length,
we achieve the trace.
-/
structure SequencerFor {D : Dim} {A : Type} [Encode A]
    (k : Knobs) (blank hatch : A) (R : Sequencer D A) : Prop where
  easy {α : Type} {C : Ctx α} {s : α → Setting D} (hs : Runs .nc C s) :
    Recurrent.Easy C (fun x => R (C.n x) (s x))
  ok : ∀ᶠ n : ℕ in atTop, ∀ s c, ⌈k.mem * n⌉₊ ≤ c → (R n s).OK c
  emit : ∀ n s, (R n s).emit 0 = hatch
  specialize (valid : ℕ → Setting D → Prop) (w : ℕ → Setting D → List A)
      (index : ∀ {α : Type} {C : Ctx α} {s : α → Setting D}, Tendsto C.n C.l atTop →
        Runs .nc C s → (∀ᶠ x in C.l, (s x).Fits k (C.n x) ∧ valid (C.n x) (s x)) →
        Index (.rate k.symRate) C (fun x => w (C.n x) (s x))) :
    ∃ σ : ℕ, ∀ᶠ n in atTop, ∀ s : Setting D, s.Fits k n → valid n s →
      s.head.microcode = σ → (w n s).length = k.slots n →
        (R n s).Trace 0 (hatch :: (w n s).flatMap (k.frame n blank)) 0

def SequencerTheorem : Prop :=
  ∀ (D : Dim) (A : Type) [Finite A] [Encode A] (blank hatch : A),
    ∀ᶠ k in hierarchy, ∃ R : Sequencer D A, SequencerFor k blank hatch R

end OAI.MathematicalPhysics.NewtonianGravity.Three.CL

/-!
## Dispatching protected schedules

The hybrid pipeline:

* `VirtualFor` gets a reversible bit circuit (virtual program) from the setting.
* `PacketLayout` (`CJ`) produces the plan of gates, including padding to the exact
  pulse count.
* `Compiler` (`CH`) expands gates into letters.
* `SequencerFor` runs the resulting schedule (frames of masked-machine commands).

`DispatchTheorem`: we can dispatch all this by fixed microcode. Then we have
`Dispatched`, giving a discrete trajectory indexed at pulse boundaries.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CL

open Filter NC

variable {d : ℕ}

/-- Padding chosen by CL based only on lengths. -/
def PacketLayout.extra (P : PacketLayout d) (k : Knobs) (n : ℕ) : ℕ :=
  k.pulses n - k.virtualLen n * P.width n

/-- Letter boundary states for one gate. -/
structure Spell (k : Knobs) (n : ℕ) (R : Mask.Recurrent (Cmd d))
    (a : List (Letter d)) where
  state : ℕ → ℕ
  size : ∀ j, (state j).size ≤ ⌈k.mem * n⌉₊
  letter (j) (hj : j < a.length) :
    R.Trace (state j) (k.frame n Cmd.blank (.letter a[j])) (state (j + 1))

/-- Pulse plan and boundary states. -/
structure Script (k : Knobs) (n : ℕ) (F : CH.Compiler d)
    (R : Mask.Recurrent (Cmd d)) (plan : List (VGate d)) where
  state : ℕ → ℕ
  size : ∀ i, (state i).size ≤ ⌈k.mem * n⌉₊
  start : state 0 = R.fwd 0
  stop : state plan.length = 0
  spell (i) (hi : i < plan.length) : Spell k n R (F n i plan[i])
  left (i) (hi) : (spell i hi).state 0 = state i
  right (i) (hi) : (spell i hi).state (F n i plan[i]).length = state (i + 1)

structure Dispatched (k : Knobs) (n : ℕ) (F : CH.Compiler d)
    (R : Mask.Recurrent (Cmd d)) (plan : List (VGate d)) : Prop where
  length : plan.length = k.pulses n
  small : ∀ g ∈ plan, g.Small
  hatch : R.emit 0 = .hatch
  script : Nonempty (Script k n F R plan)

/-- A bound code whenever the two layouts have the required complexity
properties. We don't need their semantics for this. -/
def DispatchTheorem : Prop :=
  ∀ᶠ k in hierarchy,
  ∀ {D : Dim} {d : ℕ} {V : Virtual D} {P : PacketLayout d} {F : CH.Compiler d}
    {R : Sequencer D (Cmd d)},
    VirtualFor k V → P.Good → F.Easy k → SequencerFor k Cmd.blank .hatch R →
      ∃ σ : ℕ, ∀ᶠ n in atTop, ∀ s : Setting D, s.Fits k n → s.head.microcode = σ →
        (V n s).length ≤ 2 ^ n ∧ P.extra k n ≤ 2 ^ n ∧
        Dispatched k n F (R n s) (P.plan n (V n s) (P.extra k n))

end OAI.MathematicalPhysics.NewtonianGravity.Three.CL
