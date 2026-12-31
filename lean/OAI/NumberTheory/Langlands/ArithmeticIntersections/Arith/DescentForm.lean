module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormPole
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DescentDefs

/-!
# Exact descent statement for balanced forms

Generalization of Paper 2 `fc:O7:descent` (first assertion).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac ENNReal

variable {R : Arith}

/-- Balanced modification through a spectator with base form `M`. -/
def ReplicaForm {P H : R.G} (M : Form H) (L : Form (P ⊗ₒ H)) : Prop :=
  (L.tensor M).reframe (spectatorSwap P H H) = L.tensor M

/-- Forms at finite distance descend through nonzero neutral spectators. -/
def DescendsForms (R : Arith) : Prop :=
  ∀ (A H : R.Bundle), H.Neutral → 0 < H.rank →
    ∀ L : Form (A.gen ⊗ₒ H.gen), edist L (A.form.tensor H.form) < ∞ → ReplicaForm H.form L →
      ∃ M, edist M A.form < ∞ ∧ M.tensor H.form = L

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
