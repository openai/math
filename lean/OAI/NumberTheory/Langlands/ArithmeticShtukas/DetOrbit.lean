module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Data.Fintype.Perm
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists

/-!
# Determinant orbit

Interface to cyclic Satake. `DetOrbit` abstracts the pieces of the orbit of the determinant
insertion needed downstream (see Paper 5).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

variable {n : ℕ} {Emb : Type}

/-- Satake roots on the standard or dual at a factor. Multiplicities *not* suppressed. -/
def Letter.root (roots : Emb → Fin n → ℂˣ) (a : Letter Emb) (j : Fin n) : ℂˣ :=
  if a.down then roots a.factor j else (roots a.factor j)⁻¹

namespace Lists

variable (d : Lists n Emb) (roots : Emb → Fin n → ℂˣ)

/-- Root list per block. -/
def root (b : d.Block) : Fin n → ℂˣ := (d.blocks.get b).root roots

/-- Assignment of roots by a tuple of permutations. -/
def assignment (τ : d.Block → Equiv.Perm (Fin n)) (i : d.High) : ℂˣ :=
  let b := (d.pos.symm i).1
  d.root roots b (τ b (d.pos.symm i).2)

/-- Alternation coefficient at the semisimple orbit: average over independent
uniform permutations of roots. -/
def average (k : d.High → ℤ) : ℂ :=
  (Fintype.card (d.Block → Equiv.Perm (Fin n)) : ℂ)⁻¹ *
    ∑ τ : d.Block → Equiv.Perm (Fin n), ∏ i, (d.assignment roots τ i : ℂ) ^ (k i)

end Lists

/-- Orbit of a determinant under turns of high legs.
Each unit of `move` means one **full orbit** around the factors;
at a split prime this is a single turn. `row` is normalized without `C_*`.
No semisimplicity is assumed on the operators. -/
structure DetOrbit (d : Lists n Emb) (roots : Emb → Fin n → ℂˣ) where
  V : Type
  [normedAddCommGroup : NormedAddCommGroup V]
  [normedSpace : NormedSpace ℂ V]
  [finiteDimensional : FiniteDimensional ℂ V]
  z : V
  move : (d.High → ℤ) → Module.End ℂ V
  row : V →ₗ[ℂ] ℂ
  move_zero : move 0 = 1
  move_add : ∀ k l, move (k + l) = move k * move l
  span : Submodule.span ℂ (Set.range fun k => move k z) = ⊤
  trace : ∀ (b : d.Block) (a : ℤ),
    ∑ i : Fin n, move (Pi.single (d.pos (b, i)) a) =
      (∑ j, (d.root roots b j : ℂ) ^ a) • (1 : Module.End ℂ V)
  move_whole : ∀ k : Emb → ℤ, move (fun i => k (d.highLetter i).factor) = 1
  row_move : ∀ k, row (move k z) = d.average roots k

attribute [instance]
  DetOrbit.normedAddCommGroup DetOrbit.normedSpace DetOrbit.finiteDimensional

end OAI.NumberTheory.Langlands.ArithmeticShtukas
