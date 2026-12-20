module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Plus

/-! A choice of stack for every list of parts. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet

/-- A recipe for assembling parts into stacks. Use `StackShape.make`. -/
structure StackShape (C : Sheet) (ι : Type*) [Finite ι] where
  raw : (ι → C.Ob) → C.Stack ι
  part_raw (x) : (raw x).part = x

namespace StackShape

variable {C : Sheet} {ι κ : Type*} [Finite ι] [Finite κ]

/-- Apply the recipe. Parts definitionally the inputs. -/
def make (s : C.StackShape ι) (x : ι → C.Ob) : C.Stack ι :=
  (s.raw x).copy x (s.part_raw x)

@[simp] theorem part_make (s : C.StackShape ι) (x : ι → C.Ob) :
    (s.make x).part = x := rfl

theorem make_eq_raw (s : C.StackShape ι) (x : ι → C.Ob) :
    s.make x = s.raw x := by
  refine Stack.ext ?_ rfl rfl rfl
  exact (s.part_raw x).symm

/-- Canonical stacks. -/
def canon : C.StackShape ι :=
  ⟨stack, stack_part⟩

@[simp] theorem canon_make (x : ι → C.Ob) : canon.make x = stack x := rfl

/-- Empty stacks. -/
def zero : C.StackShape Empty :=
  ⟨fun _ => .zero C, fun _ => funext fun i => Empty.elim i⟩

theorem zero_make (x : Empty → C.Ob) :
    zero.make x = Stack.zero C := zero.make_eq_raw x


/-- Singleton stacks. -/
def single : C.StackShape Unit :=
  ⟨fun x => .single (x ()), fun _ => rfl⟩

theorem single_make (x : Unit → C.Ob) :
    single.make x = Stack.single (x ()) := rfl

/-- Binary sum of recipes. -/
def plus (s : C.StackShape ι) (t : C.StackShape κ) : C.StackShape (ι ⊕ κ) :=
  ⟨fun x => (s.make fun i => x (.inl i)).plus (t.make fun j => x (.inr j)),
    fun _ => funext fun | .inl _ => rfl | .inr _ => rfl⟩

theorem plus_make (s : C.StackShape ι) (t : C.StackShape κ)
    (x : (ι ⊕ κ) → C.Ob) :
    (s.plus t).make x =
    (s.make fun i => x (.inl i)).plus (t.make fun j => x (.inr j)) :=
  make_eq_raw _ _

end StackShape
end OAI.NumberTheory.BSD.RADCOM.Sheet
