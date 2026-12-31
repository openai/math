module

/-! Comparison strengths for the growth tactic. -/

@[expose] public section

namespace OAI.Analysis.Langlands.Growth

/-- Strengths for linear inequalities `x ≤ y`, from weakest to strongest:

* loose: `x ≤ y + O(1)`
* faint: `x ≤ y + o(1)`
* weak: `x ≤ y`
* strict: `x < y`
* sep: `y - x` positive non-infinitesimal
* gap: `y - x` positive unlimited
-/
inductive Strength where
  | loose
  | faint
  | weak
  | strict
  | sep
  | gap
  deriving Inhabited, BEq

def Strength.rank : Strength → Nat
  | .loose => 0
  | .faint => 1
  | .weak => 2
  | .strict => 3
  | .sep => 4
  | .gap => 5

/-- Logical complement (along with switching sides). -/
def Strength.flip : Strength → Strength
  | .loose => .gap
  | .faint => .sep
  | .weak => .strict
  | .strict => .weak
  | .sep => .faint
  | .gap => .loose

/-- Result of adding two inequalities. -/
def Strength.combine : Strength → Strength → Strength
  | .loose, .gap => .gap
  | .loose, _ => .loose
  | .faint, .faint | .faint, .weak | .faint, .strict => .faint
  | .faint, s => s
  | .weak, s => s
  | .strict, .weak => .strict
  | .strict, s => s
  | .sep, .gap => .gap
  | .sep, .loose => .loose
  | .sep, _ => .sep
  | .gap, _ => .gap

end OAI.Analysis.Langlands.Growth
