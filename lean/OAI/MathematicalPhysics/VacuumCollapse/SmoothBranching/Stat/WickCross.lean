module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Prod

/-!
# Explicit products of two Wick tensors

These are the contractions in the Wick product formula, grouped by remaining
degree. For example `cross12₁` is for the product of the Wick words of degrees
1 and 2, leaving degree 1: join the single slot to either slot of the second
word and sum on their common index.

Argument `h` is any kernel on the two words of labels, e.g. the result of
interacting the tensor coefficients, possibly already incorporating linear readout
operations. Contract one label at a time across (never within) the two words.
The remaining slots are labeled in their order (remaining left slots, then remaining
right slots). Wick evaluation on these remaining slots gives the corresponding
homogeneous Gaussian chaos, whether or not the kernel is symmetric.

`cross13₂` is split into two sums, head and rest. In applications the head (contraction
onto an isolated label) can require an exceptional estimate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat

set_option autoImplicit false

@[expose] public section

variable {K Z : Type}

/-! No contractions -/

def cross11₂ (h : K → K → Z) : K × K → Z :=
  fun k => h k.1 k.2

def cross12₃ (h : K → K × K → Z) : K × K × K → Z :=
  fun k => h k.1 k.2

def cross13₄ (h : K → K × K × K → Z) : K × K × K × K → Z :=
  fun k => h k.1 k.2

def cross23₅ (h : K × K → K × K × K → Z) : K × K × K × K × K → Z :=
  fun k => h (k.1, k.2.1) k.2.2

noncomputable section

variable [Fintype K] [AddCommMonoid Z]

/-! One contraction -/

def cross11₀ (h : K → K → Z) : Z :=
  ∑ i : K, h i i

def cross12₁ (h : K → K × K → Z) : K → Z :=
  fun k =>
    (∑ i : K, h i (i, k)) +
    (∑ i : K, h i (k, i))

def cross13₂head (h : K → K × K × K → Z) : K × K → Z :=
  fun k => ∑ i : K, h i (i, k)

def cross13₂rest (h : K → K × K × K → Z) : K × K → Z :=
  fun k =>
    (∑ i : K, h i (k.1, i, k.2)) +
    (∑ i : K, h i (k.1, k.2, i))

def cross23₃ (h : K × K → K × K × K → Z) : K × K × K → Z :=
  fun k =>
    (∑ i : K, h (i, k.1) (i, k.2)) +
    (∑ i : K, h (i, k.1) (k.2.1, i, k.2.2)) +
    (∑ i : K, h (i, k.1) (k.2.1, k.2.2, i)) +
    (∑ i : K, h (k.1, i) (i, k.2)) +
    (∑ i : K, h (k.1, i) (k.2.1, i, k.2.2)) +
    (∑ i : K, h (k.1, i) (k.2.1, k.2.2, i))

/-! Two contractions -/

def cross23₁ (h : K × K → K × K × K → Z) : K → Z :=
  fun k =>
    (∑ i : K × K, h i (i.1, i.2, k)) +
    (∑ i : K × K, h i (i.1, k, i.2)) +
    (∑ i : K × K, h i (i.2, i.1, k)) +
    (∑ i : K × K, h i (k, i.1, i.2)) +
    (∑ i : K × K, h i (i.2, k, i.1)) +
    (∑ i : K × K, h i (k, i.2, i.1))

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat
