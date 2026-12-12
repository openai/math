module

public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Scalar costs

The values we're estimating e.g. on entries of matrices
will satisfy one of a small number of cost constraints, such as
subpower cost. Here is simple typeclass-based machinery for addition
and multiplication. It will also be used to carefully keep track
of which operations are supported by the various cost notions.

All credits as for the availability directory throughout.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

/-- Absolute value to V (typically internal reals). -/
class Readout (V : Type) (K : Type) [CommRing K] [Field V] [LinearOrder V]
    [IsStrictOrderedRing V] where
  magnitude : AbsoluteValue K V

variable {V : Type} [Field V] [LinearOrder V] [IsStrictOrderedRing V]

instance : Readout V V := ⟨AbsoluteValue.abs⟩

class AddCut (p : V → Prop) : Prop where
  zero : p 0
  mono {x y} : 0 ≤ x → x ≤ y → p y → p x
  add {x y} : 0 ≤ x → 0 ≤ y → p x → p y → p (x+y)

class OneCut (p : V → Prop) : Prop where
  one : p 1

class MulTo (p q : V → Prop) (r : outParam (V → Prop)) : Prop where
  mul {x y} : 0 ≤ x → 0 ≤ y → p x → q y → r (x*y)

class Alcove (p : V → Prop) : Prop extends AddCut p, OneCut p, MulTo p p p

variable {K : Type} [CommRing K] [Readout V K]

variable (V) in
abbrev abv : AbsoluteValue K V := Readout.magnitude

def Holds (p : V → Prop) (x : K) : Prop := p (abv V x)

/-- Compare costs on nonnegative inputs. -/
def BoundLE (p q : V → Prop) := ∀ ⦃x⦄, 0 ≤ x → p x → q x

namespace Holds

variable {p q r : V → Prop}
variable {x y : K}

lemma relax (h : Holds p x) (m : BoundLE p q) : Holds q x :=
  m ((abv V).nonneg _) h

lemma zero [AddCut p] : Holds p (0 : K) := by
  rw [Holds, map_zero]
  exact AddCut.zero

lemma one [Nontrivial K] [OneCut p] : Holds p (1 : K) := by
  rw [Holds,map_one]
  exact OneCut.one

lemma of_le [AddCut p] {c : V} (hc : p c) (hx : abv V x ≤ c) : Holds p x :=
  AddCut.mono (p := p) ((abv V).nonneg _) hx hc

lemma neg (h : Holds p x) : Holds p (-x) := by
  rw [Holds, AbsoluteValue.map_neg]
  exact h

lemma add [AddCut p] (h : Holds p x) (j : Holds p y) : Holds p (x+y) :=
  of_le (AddCut.add ((abv V).nonneg _) ((abv V).nonneg _) h j) ((abv V).add_le x y)

lemma sub [AddCut p] (h : Holds p x) (j : Holds p y) : Holds p (x-y) := by
  rw [sub_eq_add_neg]
  exact h.add j.neg

lemma mul [MulTo p q r] (h : Holds p x) (j : Holds q y) : Holds r (x*y) := by
  rw [Holds,map_mul]
  exact MulTo.mul (p := p) (q := q) ((abv V).nonneg _) ((abv V).nonneg _) h j

lemma mul' [MulTo q p r] (h : Holds p x) (j : Holds q y) : Holds r (x*y) := by
  rw [mul_comm]
  exact j.mul h

lemma sum {ι : Type*} {s : Finset ι} {x : ι → K} [AddCut p]
    (h : ∀ i ∈ s, Holds p (x i)) : Holds p (∑ i ∈ s, x i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

lemma prod {ι : Type*} {s : Finset ι} {x : ι → K} [Alcove p] [Nontrivial K]
    (h : ∀ i ∈ s, Holds p (x i)) : Holds p (∏ i ∈ s, x i) :=
  Finset.prod_induction _ _ (fun _ _ => mul) one h

lemma pow [Alcove p] [Nontrivial K] (h : Holds p x) (n : ℕ) : Holds p (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ _ ih => rw [pow_succ]; exact ih.mul h

end Holds

lemma abv_self (x : V) : abv V x = |x| := rfl
lemma holds_self {p : V → Prop} {x : V} : Holds p x ↔ p |x| := Iff.rfl

end OAI.AlgebraicGeometry.ZilberPink.Availability
