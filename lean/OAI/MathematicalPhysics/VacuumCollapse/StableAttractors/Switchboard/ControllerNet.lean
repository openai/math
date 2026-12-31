module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Collapsed circuits

Definitions for [V] I5–6. `Net` is the real collapsed state-space system.
It advances a state and produces readings each period. It interacts
with *wiring*: a linear prescription of inputs per period based on the
readings in that period.

We use a variant with only retarded histories; our stability test
asks for sup estimates on arbitrary finite initial windows, including when the
updates are all subject to external forcing.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Switchboard

set_option autoImplicit false
set_option synthInstance.maxSize 512

@[expose] public section
noncomputable section

open scoped Accelerate FastAdditive

abbrev Vec (I : Type) := I → ℝ

/-- Unit vector number i. -/
def unit {I : Type} (i : I) : Vec I := by
  classical
  exact Pi.single i 1

/-- Column synthesis, also useful for matrices. -/
def cols {E J : Type} [Fintype J] [NormedAddCommGroup E] [NormedSpace ℝ E] (a : J → E) :
    Vec J →L[ℝ] E :=
  ∑ j, (ContinuousLinearMap.proj j).smulRight (a j)

/-- Matrix from bank `I` to bank `J`. -/
abbrev Wiring (I J : Type) [Fintype I] [Fintype J] :=
  Vec I →L[ℝ] Vec J

def diagonal {I : Type} [Fintype I] (g : I → ℝ) : Wiring I I :=
  ContinuousLinearMap.pi (fun i => g i • ContinuousLinearMap.proj i)

/-- The effective local gain for a pulse of integrated strength g,
in presence of the causal-side self coefficient k. -/
def gain (k g : ℝ) : ℝ := if k = 0 then g else (Real.exp (k * g) - 1) / k

/-- Sup norm stability on all initial windows, with uniform constant. -/
def Coercive {E : Type} [NormedAddCommGroup E] (err : (ℕ → E) → ℕ → E) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ z : ℕ → E, ∀ r : ℝ,
    (∀ k < n, ‖err z k‖ ≤ r) → ∀ k < n, ‖z k‖ ≤ C * r

/-- State `U`, receivers `I`, senders `J`. -/
structure Net (U I J : Type) [NormedAddCommGroup U] [NormedSpace ℝ U]
    [Fintype I] [Fintype J] where
  clock : U →L[ℝ] U
  send : Vec J →L[ℝ] U
  hear : U →L[ℝ] Vec I
  /-- Delay zero acts directly (and excludes self); positive delay
  uses the diffuse kernel. -/
  transfer : ℕ → Wiring J I

namespace Net

abbrev Point (U J : Type) := U × Vec J
abbrev Path (U J : Type) := ℕ → Point U J

variable {U I J : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [Fintype I] [Fintype J]
variable (n : Net U I J)

/-- Next state, from current state and sends. -/
def step (x : U) (u : Vec J) : U := n.clock (x + n.send u)

/-- Readings in period `k`, from current state and sends (including send history). -/
def output (z : Path U J) (k : ℕ) : Vec I :=
  n.hear (z k).1 + n.transfer 0 (z k).2 +
    ∑ i ∈ Finset.range k, n.transfer (k-i) (z i).2

/-- State prescribed (by preceding step or initial condition). -/
def arrived (z : Path U J) : ℕ → U
  | 0 => 0
  | k+1 => n.step (z k).1 (z k).2

/-- Mismatch in the state and send equations. Sends should equal `F`
applied to same-period readings. -/
def error (F : Wiring I J) (z : Path U J) : Path U J :=
  fun k => z k - (n.arrived z k, F (n.output z k))

/-- Our stability test: robustness against bounded mismatch. -/
def Success (F : Wiring I J) : Prop := Coercive (n.error F)

end Net

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Switchboard
