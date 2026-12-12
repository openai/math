module

public import OAI.LinearAlgebra.Unitriangular.Basic
public import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# Coordinates on the unitriangular group

The unitriangular group `G` and special elements `simple`, `central`
of Section 6, in terms of `OAI.LinearAlgebra.Unitriangular`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ABC.Decoder

open OAI.LinearAlgebra

variable {s : ℕ} {R : Type*} [CommRing R]

/-- Upper unitriangular group. -/
abbrev G (s : ℕ) (R : Type*) [CommRing R] := Unitriangular (s+1) R

/-- Upper triangular position, or positive root. -/
@[ext] structure Root (s : ℕ) where
  i : Fin (s+1)
  j : Fin (s+1)
  lt : i < j
  deriving DecidableEq

instance : Fintype (Root s) := Fintype.ofInjective
  (fun r => (r.i, r.j)) (fun _ _ h => Root.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

/-- First superdiagonal (simple root). -/
def Root.simple (i : Fin s) : Root s :=
  ⟨i.castSucc, i.succ, Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)⟩

/-- Top right corner (highest root). -/
def Root.top (s : ℕ) [NeZero s] : Root s :=
  ⟨0, Fin.last _, Fin.mk_lt_mk.mpr (NeZero.pos _)⟩

/-- Superdiagonal number (height of the root). -/
def Root.step (r : Root s) : ℕ := r.j.val - r.i.val

/-- Coordinate of a unitriangular matrix off diagonal. -/
def entry (g : G s R) (r : Root s) : R :=
  g r.i r.j

/-- Make a matrix by specifying upper triangular coordinates. -/
def G.ofEntry (f : Root s → R) : G s R :=
  Unitriangular.ofUpper fun ij => f ⟨ij.val.1, ij.val.2, ij.property⟩

/-- Upper unitriangular transvection. -/
def Root.elem (r : Root s) (x : R) : G s R where
  toMatrix := Matrix.transvection r.i r.j x
  diag_one i := by
    have h : ¬ (r.i = i ∧ r.j = i) := fun h => r.lt.ne (h.1.trans h.2.symm)
    rw [Matrix.transvection, Matrix.add_apply, Matrix.one_apply_eq,
      Matrix.single_apply, ite_eq_right h, add_zero]
  below_diag_zero {i j} l := by
    have h : ¬ (r.i = i ∧ r.j = j) := by
      rintro ⟨rfl, rfl⟩
      exact r.lt.not_gt l
    rw [Matrix.transvection, Matrix.add_apply, Matrix.one_apply_ne l.ne',
      Matrix.single_apply, ite_eq_right h, add_zero]

/-- Elementary move. -/
def simple (i : Fin s) (x : R) : G s R := (Root.simple i).elem x

/-- Central translation. -/
def central (s : ℕ) [NeZero s] (x : R) : G s R := (Root.top s).elem x

end OAI.NumberTheory.ABC.Decoder
