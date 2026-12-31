module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Data.Rat.Cast.OfScientific

/-!
# A decimal preprocessor for real arithmetic

This wrapper expands the has-decimal notation to ordinary numeral
expressions before passing to the real arithmetic tactic. Primarily for
small decimal constants occurring visibly: simplification won't look
through most definitions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DecArith

set_option autoImplicit false
@[expose] public section

section
open scoped RealArith

/-- Picks the usual numeral representation, including special cases zero and one. -/
noncomputable abbrev numeral (m : Nat) : OfNat ℝ m :=
  match m with
  | 0 => ⟨0⟩
  | 1 => ⟨1⟩
  | k + 2 => ⟨((k + 2 : Nat) : ℝ)⟩

private lemma coe_num (m : Nat) : (m : ℝ) = @OfNat.ofNat ℝ m (numeral m) := by
  cases m with
  | zero => exact Nat.cast_zero
  | succ m =>
    cases m with
    | zero => exact Nat.cast_one
    | succ => rfl

lemma scientific_div (m e : Nat) :
    (OfScientific.ofScientific m true e : ℝ) =
      @OfNat.ofNat ℝ m (numeral m) / 10 ^ (OfNat.ofNat e : Nat) := by
  simpa only [↓reduceIte, coe_num] using! Lean.Grind.LawfulOfScientific.ofScientific_def
    (α := ℝ) (m := m) (s := true) (e := e)

lemma scientific_mul (m e : Nat) :
    (OfScientific.ofScientific m false e : ℝ) =
      @OfNat.ofNat ℝ m (numeral m) * 10 ^ (OfNat.ofNat e : Nat) := by
  simpa only [Bool.false_eq_true, ↓reduceIte, coe_num] using!
    Lean.Grind.LawfulOfScientific.ofScientific_def (α := ℝ) (m := m) (s := false) (e := e)

/-- Like `rarith`, but first converting decimals in goal and hints via simp.
Hints are just proofs of equalities, inequalities etc. (no `rarith` product
syntax here). If there are no decimals, prefer `rarith`. -/
scoped syntax "darith" (" [" term,* "]")? : tactic

macro_rules
| `(tactic| darith $[[$hs,*]]?) => do
    let hints := (hs.map (·.getElems.toList)).getD []
    let h0 :: rest := hints.reverse
      | `(tactic| simp (failIfUnchanged := false) only [scientific_div, scientific_mul] <;> rarith)
    let h ← rest.foldlM (init := h0) (fun old new => `(And.intro $new $old))
    `(tactic| (
      have d := $h
      simp (failIfUnchanged := false) only [scientific_div, scientific_mul] at d ⊢
        <;> rarith [d]))

end

example {a b c : ℝ} (h : 0.1 < a) (e : b * 3.4 = c) (d : c * 1.04 < 0.11) :
    b < a := by
  darith [h, e, d]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DecArith
