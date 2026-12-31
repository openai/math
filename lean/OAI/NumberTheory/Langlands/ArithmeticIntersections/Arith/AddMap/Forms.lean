module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithForm

/-!
# Images of forms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R S : Arith}

/-- Image form. -/
def AddMap.form (m : AddMap R S) {X : R.G} (L : Form X) : Form (m.g X) :=
  (m.bundle L.rep).form

/-- Degree on objects carried affinely (new slope = a times old slope + b
if ranks preserved). -/
def AddMap.Affine (m : AddMap R S) (a b : ℝ) : Prop :=
  ∀ X : R.C, S.deg (m.c X) = a * R.deg X + b * R.rk X

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
