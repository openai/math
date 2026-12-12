module

public import Mathlib.Data.Matrix.Basis

/-!
# Operator formulas

For the ERH high-digit upgrade, one must evaluate certain polarized slope-window
coefficients by *small computations*. These coefficients act on a vector indexed by a
finite type of angular cells. The elementary operations are integer linear combinations,
selection of component blocks, and application of a "letter" matrix.

This file defines formulas corresponding to computations, with a direct interpretation
as matrices over a ring (e.g. endomorphisms of an additive group). The data beyond the
matrix itself are important; in application the operations have to be performed over
algebraic integers, using fan splits that need not be linear. A formula is a tree, rather
than a DAG; the constructions will tolerate the cost of duplicating intermediate
computations, provided they are suitably balanced.

## Notation

* `Expr C L`: formulas for cells `C` and letter alphabet `L`.
* `Expr.eval T f`: matrix interpretation of `f` when the letters are matrices `T`.
* `Expr.mass`, `Expr.deg`, `Expr.leaves`: costs for widths and split counts.
* `Expr.Forces`: witness that every contributing path contains a block with a property.
* `Expr.Homogeneous`: witness of homogeneous weighted degree, with scaling lemma.

Comparison with paper ERH § "Evaluating windows on vectors":
here paths go from root **operation** to inputs when viewing an expression recursively,
but from input to output in the actual vector computation. More precisely, the paths
for tracking costs follow one branch at sums and **both** factors (right first) at
products. A leaf `block` applies just one matrix block (equivalently, restrict input
cell, apply letter, restrict output cell).
-/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

/-- A formula for computing on vectors indexed by cells `C`,
using letters from `L`. -/
inductive Expr (C L : Type)
  /-- Keep selected cells, zero the rest, multiply by `z`. -/
  | diag (z : ℤ) (keep : C → Bool)
  /-- Apply just the row `i`, column `j` block of letter `l`. -/
  | block (i j : C) (l : L)
  | add (f g : Expr C L)
  | mul (f g : Expr C L)

namespace Expr

variable {C L : Type}

/-- Evaluation in matrices. -/
def eval {R : Type*} [Ring R] [Fintype C] [DecidableEq C]
    (T : L → Matrix C C R) : Expr C L → Matrix C C R
  | diag z keep => Matrix.diagonal fun i => if keep i then z else 0
  | block i j l => Matrix.single i j (T l i j)
  | add f g => f.eval T + g.eval T
  | mul f g => f.eval T * g.eval T

/-- Number of (letter) leaves in the formula. In computation with signals, this
is the number of fan splits to charge for (excluding any initial split). -/
def leaves : Expr C L → ℕ
  | diag .. => 0
  | block .. => 1
  | add f g => f.leaves + g.leaves
  | mul f g => f.leaves + g.leaves

/-- Mass for propagating widths: additive at sums, multiplicative at products,
and always at least `1`. The latter condition is important because in signal
computations a fan split with input zero can still have output
blocks carrying nonzero signals. -/
def mass : Expr C L → ℕ
  | diag z _ => max 1 z.natAbs
  | block .. => 1
  | add f g => f.mass + g.mass
  | mul f g => f.mass * g.mass

theorem mass_pos (f : Expr C L) : 0 < f.mass := by
  induction f with
  | diag z _ => exact lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 z.natAbs)
  | block => exact Nat.zero_lt_one
  | add _ _ hf hg => exact Nat.add_pos_left hf _
  | mul _ _ hf hg => exact Nat.mul_pos hf hg

/-- Maximum degree along any path (including paths with zero coefficients). -/
def deg (w : L → ℕ) : Expr C L → ℕ
  | diag .. => 0
  | block _ _ l => w l
  | add f g => max (f.deg w) (g.deg w)
  | mul f g => f.deg w + g.deg w

/-- Syntactic witness that every contributing path contains a block satisfying `P`. -/
def Forces (P : C → C → L → Prop) : Expr C L → Prop
  | diag z _ => z = 0
  | block i j l => P i j l
  | add f g => f.Forces P ∧ g.Forces P
  | mul f g => f.Forces P ∨ g.Forces P

/-- Syntactic witness of homogeneity for the indicated letter weights.
For instance, `diag 0 keep` has every weighted degree under this definition. -/
def Homogeneous (w : L → ℕ) : Expr C L → ℕ → Prop
  | diag z _, n => z = 0 ∨ n = 0
  | block _ _ l, n => w l = n
  | add f g, n => f.Homogeneous w n ∧ g.Homogeneous w n
  | mul f g, n => ∃ n₁ n₂, n₁ + n₂ = n ∧ f.Homogeneous w n₁ ∧ g.Homogeneous w n₂

/-- Simultaneously scaling letters in a homogeneous formula. -/
theorem Homogeneous.eval_scale
    {R k : Type*} [Ring R] [CommSemiring k] [Algebra k R] [Fintype C] [DecidableEq C]
    {w : L → ℕ} {f : Expr C L} {n : ℕ} (h : f.Homogeneous w n)
    (T : L → Matrix C C R) (γ : k) :
    f.eval (fun l => γ ^ w l • T l) = γ ^ n • f.eval T := by
  induction f generalizing n with
  | diag z keep =>
    obtain rfl | rfl := h <;> simp [eval]
  | block i j l =>
    change w l = n at h
    simp [eval, h]
  | add _ _ hf hg =>
    rw [eval, eval, hf h.1, hg h.2, smul_add]
  | mul _ _ hf hg =>
    obtain ⟨_, _, rfl, h₁, h₂⟩ := h
    rw [eval, eval, hf h₁, hg h₂, smul_mul_smul_comm, pow_add]

end Expr

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
