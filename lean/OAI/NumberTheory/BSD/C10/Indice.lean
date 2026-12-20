module

public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Basic.Real.Basic

@[expose] public section

open Filter

namespace OAI.NumberTheory.BSD.C10

noncomputable section

/-- (spreading index, centering index) -/
abbrev Ind := ℕ × ℕ

/-- Fixed component free ultrafilter. -/
def free : Ultrafilter ℕ := Filter.hyperfilter ℕ

theorem free_le : (free : Filter ℕ) ≤ atTop :=
  Nat.hyperfilter_le_atTop

/-- Centering then spreading ultrafilter. -/
def indFilter : Ultrafilter Ind := free.bind fun n => free.map (Prod.mk n)

theorem eventually_indFilter {P : Ind → Prop} :
    (∀ᶠ i in indFilter, P i) ↔ (∀ᶠ n in free, ∀ᶠ w in free, P (n,w)) := Iff.rfl

/-- Number of vertices for each spread label. -/
def count (i : Ind) := i.1 + 1

/-- Window length. -/
def win (i : Ind) : ℝ := i.2 + 1

end

end OAI.NumberTheory.BSD.C10
