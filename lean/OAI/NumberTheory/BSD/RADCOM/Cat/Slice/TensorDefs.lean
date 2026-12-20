module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Defs

/-!
# Tensor product of slices
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Slice
variable {C : Sheet} [C.Tensor]

def mul (s t : C.Slice) : C.Slice :=
  ⟨s.host * t.host, s.mid * t.mid, s.obj * t.obj, s.i * t.i, s.p * t.p⟩

instance : Monoid C.Slice where
  mul := mul
  one := ⟨1, 1, 1, 1, 1⟩
  mul_assoc s t u := by apply Slice.ext <;> exact mul_assoc _ _ _
  one_mul s := by apply Slice.ext <;> exact one_mul _
  mul_one s := by apply Slice.ext <;> exact mul_one _

end OAI.NumberTheory.BSD.RADCOM.Sheet.Slice
