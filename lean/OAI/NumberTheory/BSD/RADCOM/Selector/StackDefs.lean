module
public import OAI.NumberTheory.BSD.RADCOM.Selector.SheetDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Matrix.End

/-!
Selectors and stacks, core constructions. See `OAI.NumberTheory.BSD.RADCOM.Selector.Stack`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet
open scoped Classical

variable {C : Sheet} {X : C.Ob} {α ι : Type*} [Finite ι]

namespace Selector

variable (R : Type*) [Ring R]

/-- Point selector. -/
def atPoint (a : α) : Selector R α where
  event s := if a ∈ s then 1 else 0
  event_univ := by simp
  event_compl s := by by_cases h : a ∈ s <;> simp [h]
  event_inter s t := by by_cases h : a ∈ s <;> simp [h]

theorem atPoint_event (a : α) (s : Set α) [Decidable (a ∈ s)] :
    atPoint R a s = if a ∈ s then 1 else 0 := by
  by_cases h : a ∈ s <;> simp [atPoint,h]

end Selector

namespace Sheet.Stack
variable (s : C.Stack ι)

/-- Selector on total by direct sum. -/
def diagSelector (P : ∀ i, Selector (s.part i).End α) : Selector s.total.End α where
  event e := s.diagEnd fun i => P i e
  event_univ := by simp only [Selector.event_univ]; exact map_one _
  event_compl e := by
    rw [← map_one s.diagEnd, ← map_sub]
    exact congrArg s.diagEnd (funext fun i => (P i).event_compl e)
  event_inter e e' := by
    rw [← map_mul]
    exact congrArg s.diagEnd (funext fun i => (P i).event_inter e e')

/-- Selector defined by parts (set-event projects to corresponding direct sum). -/
def selector : Selector s.total.End ι :=
  s.diagSelector fun i => .atPoint _ i

end Sheet.Stack

/-- Selector on columns, acting entrywise. -/
def Selector.cols (P : Selector X.End α) (ι : Type*) [Finite ι] :
    Selector (X.cols ι).End α :=
  P.post (X.endCols ι)

end OAI.NumberTheory.BSD.RADCOM
