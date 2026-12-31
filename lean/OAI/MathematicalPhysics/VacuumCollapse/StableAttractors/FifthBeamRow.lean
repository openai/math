module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamCore
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Far.Row

/-!
# Monochrome beams

Bare operations. Drive a row with monochromatic inputs, one harmonic
on each leaf. By resonance the result at the designated harmonic is
complex-multilinear (in powers). We extend the operation from the
small-trace disk by multilinearity. Similarly for propagation through
a leg and for linear transfer through a relay gate driven by other
inputs that need not be monochromatic.

No calibration or price factors included. No conjugation:
`r.tone n a` may pick either sign on input.
These are definitions
and laws (under the solver, design, input quality hypotheses etc.).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

section
namespace Far.Row

open Fifth
open Ep (Feed)

/-- Input harmonic on a leaf, for the row feeding harmonic n.
Equivalently, the coefficient at `a` of `n • r.leaves`. -/
def tone (r : Row) (n : ℤ) (a : Addr) : ℤ :=
  ∑ j, if r.leaf j = a then sign j * n else 0

theorem WF.tone_leaf {r : Row} {ins outs : Finset Addr} (h : r.WF ins outs)
    (n : ℤ) (j : Fin r.n) : r.tone n (r.leaf j) = sign j * n := by
  simp [tone, h.inj.eq_iff]

theorem WF.tone_cases {r : Row} {ins outs : Finset Addr} (h : r.WF ins outs)
    {i : Addr} (hi : i ∈ r.inputs) (n : ℤ) :
    r.tone n i = n ∨ r.tone n i = -n := by
  obtain ⟨j, rfl⟩ := (r.mem_inputs _).mp hi
  rw [h.tone_leaf, sign]; split <;> simp

/-- Feed using only the row's input harmonics. -/
def load (r : Row) (n : ℤ) (u : Addr → Profile) : Feed :=
  fun a => if a ∈ r.inputs then pulse (r.tone n a) (u a) else 0

/-- Read the relevant input harmonics. -/
def read (r : Row) (n : ℤ) (u : Feed) (a : Addr) : Profile :=
  u a (r.tone n a)

/-- Load monochromatic signal on slot a and full inputs elsewhere. -/
def signal (r : Row) (a : Addr) (n : ℤ) (u : Feed) (v : Profile) : Feed :=
  Function.update u a (pulse (r.tone n a) v)

end Far.Row
end

namespace Fifth.Gate

/-- The row occurs. -/
def HasRow (g : Gate) (r : Far.Row) : Prop :=
  ∃ k ∈ g.recipe.keys, g.recipe.row k = r

/-- A one-row gate usable for linear-in-signal transmission, keeping
all corrections from other inputs. -/
structure IsRelay (g : Gate) (r : Far.Row) (a : Addr) : Prop where
  row : g.HasRow r
  only : ∀ r', g.HasRow r' → r' = r
  signal : a ∈ r.inputs
  strong : ∀ a' ∈ g.ins, a' ≠ a → (g.consumes a').strong = true

end Fifth.Gate

namespace Ep

open Fifth
open Far (Row)

def pingFeed (a : Addr) (n : ℤ) (v : Profile) : Feed :=
  fun b => if a = b then pulse n v else 0

variable [Epoch] [Cur]

namespace Cell

/-- Make a profile small before using multilinearity. -/
def shrink (c : Cell) (v : Profile) : ℝ :=
  (Real.exp (-mark (c.outEp - c.ep)) * K.val ^ (-20 : ℝ)) /
    (1 + ⨆ y, ‖v y‖)

/-- Raw single-input transfer at the given harmonic. -/
def pass (c : Cell) (f : LF) (a : Addr) (n : ℤ) (v : Profile) : Profile :=
  let s := c.shrink v
  s⁻¹ • c.give (c.raw f (pingFeed a n (s • v))) a n

/-- The propagated harmonic within the cell. -/
def response (c : Cell) (f : LF) (a : Addr) (n : ℤ) (v : Profile) :
    X 4 → ER.Ten ℂ :=
  let s := c.shrink v
  s⁻¹ • c.raw f (pingFeed a n (s • v)) (.harm (c.port a) n)

end Cell

/-- Transfer from launch to receipt. -/
def legOp (f : LF) (p : Port) (ep : ℤ) : ℤ → Profile → Profile :=
  (Cell.flight p ep).pass f p.label

/-- Bare row output at launch. -/
def rowOp (f : LF) (g : Gate) (ep : ℤ) (r : Row) (n : ℤ)
    (u : Addr → Profile) : Profile :=
  let c := Cell.gate g ep
  let s a := c.shrink (u a)
  (∏ a ∈ r.inputs, s a)⁻¹ •
    c.give (c.raw f (r.load n (fun a => s a • u a))) r.out n

/-- Bare row transfer through receipt. -/
def rowStep (f : LF) (g : Gate) (ep : ℤ) (r : Row) (n : ℤ)
    (u : Addr → Profile) : Profile :=
  legOp f (g.port r.out) ep n (rowOp f g ep r n u)

/-- Relay output at launch. -/
def relayOp (f : LF) (g : Gate) (ep : ℤ) (r : Row) (a : Addr) (n : ℤ)
    (u : Feed) (v : Profile) : Profile :=
  let c := Cell.gate g ep
  let s := c.shrink v
  s⁻¹ • c.give (c.raw f (r.signal a n u (s • v))) r.out n

/-- Relay transfer through receipt. -/
def relayStep (f : LF) (g : Gate) (ep : ℤ) (r : Row) (a : Addr) (n : ℤ)
    (u : Feed) (v : Profile) : Profile :=
  legOp f (g.port r.out) ep n (relayOp f g ep r a n u v)

end Ep

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
