module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Valise.ExtensionCore
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Diagonal.Diagonal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BackCut

/-!
# Cut return
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Valise

open Arith Set Filter Topology Cardinal
open scoped Ac

variable {U : UFrame ℕ} {R S : Arith} {p : Passage U (fun _ => R) S} {m : Map R S}
variable (δ : Diagonal p m) {κ} (b : ReturnFilter m κ)

def Link (A : R.Bundle) (X : ℕ → A.Cut) (x : Return m → A.Cut) : Prop :=
  ∃ Y, (δ.bridge A).Cut X Y ∧ ∀ᶠ r in b.l, r.backCut A Y = x r

theorem link_const (A : R.Bundle) (X : A.Cut) :
    Link δ b A (fun _ => X) (fun _ => X) :=
  ⟨_, δ.cut A X, b.backCut_sub _ _⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Valise
