module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.ConfigMore

/-!
# Further exceptions in the determinant construction

We allow date restrictions, and also any additional common condition
on configs (one satisfied with sufficiently enlarged finite exclusion).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay

open _root_.Filter

variable [Zenith]

def Approved (s : Set HalfDay) : Prop :=
  ∃ P : ∀ {F : Type} [Field F] [NumberField F], Config F → Prop,
    (∀ (F : Type) [Field F] [NumberField F], Commonly (P (F := F))) ∧
    ∀ᶠ t in season, P t.g → t ∈ s

theorem approved {s} (h : s ∈ season) : Approved s :=
  ⟨fun _ => True, fun _ _ _ _ => ⟨∅, fun _ _ => trivial⟩,
    mem_of_superset h fun _ h _ => h⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
