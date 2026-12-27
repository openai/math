module
public import Mathlib.Algebra.Order.Nonneg.Basic
public import Mathlib.Algebra.Order.Monoid.Canonical.Defs
public import Mathlib.Algebra.Order.Group.Defs

/-!
# Cut

The type of nonnegative twists. Abbreviation for the type used in mathlib's Nonneg API.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

/-- Type of nonnegative elements, used for cuts in a twist space. -/
abbrev Cut (T : Type*) [Zero T] [LE T] := { x : T // 0 ≤ x }

variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]

namespace Cut

/-- Difference cut attached to an increase. -/
def ofLE {a b : T} (h : a ≤ b) : Cut T := ⟨b - a, sub_nonneg.mpr h⟩

@[simp] theorem coe_ofLE {a b : T} (h : a ≤ b) : (ofLE h : T) = b - a := rfl

/-- Difference of nested cuts. -/
def diff {u v : Cut T} (h : u ≤ v) : Cut T := ofLE (a := (u : T)) (b := (v : T)) h

@[simp] theorem coe_diff {u v : Cut T} (h : u ≤ v) : (diff h : T) = v - u := rfl

@[simp] theorem add_diff {u v : Cut T} (h : u ≤ v) : u + diff h = v :=
  Subtype.ext (add_sub_cancel _ _)

@[simp] theorem diff_add {u v : Cut T} (h : u ≤ v) : diff h + u = v :=
  Subtype.ext (sub_add_cancel _ _)

end Cut

-- Scoped since these are Prop instances on Nonneg's subtype; generalize mathlib/POrder.
scoped instance Cut.instOrdered : IsOrderedAddMonoid (Cut T) where
  add_le_add_left _ _ h c := add_le_add_left (α := T) h c

scoped instance Cut.instCanonical : CanonicallyOrderedAdd (Cut T) where
  le_add_self _ b := le_add_of_nonneg_left b.2
  le_self_add _ b := le_add_of_nonneg_right b.2
  exists_add_of_le h := ⟨_, (Cut.add_diff h).symm⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
