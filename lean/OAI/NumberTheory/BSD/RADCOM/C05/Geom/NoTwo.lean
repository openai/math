module

public import OAI.NumberTheory.BSD.RADCOM.Cat.Defs

/-!
# No two-torsion in sheet fibers
-/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet

/-- Doubling is injective on each object. -/
def NoTwo (C : Sheet) : Prop :=
  ∀ (X : C.Ob), ∀ x ∈ X.full, x + x = 0 → x = 0

/-- Sufficient criterion ignoring possible junk in the ambient group. -/
theorem noTwo_of_ambient {C : Sheet} (h : ∀ x : C.El, x + x = 0 → x = 0) :
    C.NoTwo := fun _ x _ => h x

end OAI.NumberTheory.BSD.RADCOM.Sheet
