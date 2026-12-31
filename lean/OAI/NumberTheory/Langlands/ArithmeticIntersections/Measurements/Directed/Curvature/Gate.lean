module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Rat.Cast.Defs

/-!
# Gates used for curvature

Our bit gates are permutations (ultimately involutive); we define the matrix for any
function so we can use function composition on registers without carrying proofs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature

/-- Two-bit exchange. -/
def swap (x : Bool → Bool) (i : Bool) : Bool := x (!i)

lemma swap_involutive : Function.Involutive swap := by
  intro x
  ext i
  simp [swap]

/-- The star gate; center site indexed by `none`. -/
def starGate {ι : Type} (x : Option ι → Bool) : Option ι → Bool
  | none => x none
  | some i => x none ^^ x (some i)

lemma starGate_involutive {ι : Type} :
    Function.Involutive (starGate (ι := ι)) := by
  intro x
  ext (_|i) <;> simp [starGate]

abbrev Cells (ι J : Type) := ι → J → Bool

abbrev Gate (ι : Type) := (ι → Bool) → ι → Bool

variable {ι J : Type}

/-- Apply the gate in each position separately. -/
def copies (g : Gate ι) (x : Cells ι J) : Cells ι J :=
  fun i j => g (fun i' => x i' j) i

open Classical in
def permMatrix (f : J → J) : Matrix J J ℚ :=
  .of fun a b => if a = f b then 1 else 0

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature
