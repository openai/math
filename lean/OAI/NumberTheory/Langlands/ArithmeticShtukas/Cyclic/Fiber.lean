module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Coordinate
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Cycles

/-!
# Cyclic Satake action (cyc:main), algebraic statement

Given cycles with intertwiner-action and rotation, and the geometric
Hecke-loop calculation (`LoopEigen`) on `Φ`, one can generate cycles for
regular functions on the **scheme** Satake fiber, valued in any word.
This is functorial in the word and compatible with rotation.

We give an extension to all regular functions valued in the word (not
just the subspace of equivariant ones). To specialize to the equivariant
version: restrict the maps to those tensors; if `x` is conjugated by `g`
then `x_B` becomes `g_{θB} x_B g_B⁻¹`, so equivariance is preserved under
the operation on tensors in `T_rotate`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

open LatticeModifications Step

universe u

variable {n : ℕ} {E : Type} {θ : Equiv.Perm E}

/-- Base-change matrix entries. -/
def extend (R : Type) [CommRing R] [Algebra ℂ R] {A B : Word n E} (f : Mat A B ℂ) :
    Mat A B R :=
  f.map (algebraMap ℂ R)

/-- Generating cycles from tensors. `R` will be the coordinate ring of the
fiber of the Satake parameter, `x` the universal arrow tuple. -/
structure States (S : Cycles.{u} n E θ) (Φ : S.space [])
    {R : Type} [CommRing R] [Algebra ℂ R] (x : D n E R) where
  T (A) : Vec A R →ₗ[ℂ] S.space A
  T_one : T [] 1 = Φ
  T_mul {A B} {f : Mat A B ℂ} : Intertwines f →
    ∀ u, S.act f (T A u) = T B (extend R f * u)
  T_rotate (A B) (u) : S.rotate A B (T (A ++ B) u) =
    T (relabel θ B ++ A) (turn θ A B x * u)

/-- In particular, a constant invariant tensor acts by the original insertion. -/
lemma States.T_extend {S : Cycles.{u} n E θ} {Φ : S.space []} {R : Type}
    [CommRing R] [Algebra ℂ R] {x : D n E R} (t : States S Φ x)
    {A} {f : Vec A ℂ} (hf : Intertwines f) :
    t.T A (extend R f) = S.act f Φ := by
  have h := t.T_mul hf 1
  rw [t.T_one, Matrix.mul_one] at h
  exact h.symm

/-- Cyclic Satake existence theorem. -/
def SatakeAction : Prop :=
  ∀ (n : ℕ) [NeZero n] (E : Type) [Finite E] (θ : Equiv.Perm E)
    (S : Cycles.{u} n E θ) (Φ : S.space []) (s : D n E ℂ),
    S.LoopEigen Φ s → ∀ O : Coordinate n E, Nonempty (States S Φ (O.point θ s))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
