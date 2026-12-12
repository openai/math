module

public import OAI.NumberTheory.Transcendence.Groups.RSys.Matrix
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Regular
import all OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedTensorAlgebra

/-!
# Matrix formulas for tensoring regular data

We express the tensor connection by a Kronecker sum and bound its spectrum.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice

open Polynomial Matrix OAI.NumberTheory.Transcendence Groups
open scoped Kronecker

variable {m n : Type} [DecidableEq m] [DecidableEq n]

section

variable {A B : Type}

def tsumM [AddZeroClass A] (F : Matrix m m A) (G : Matrix n n A) :
    Matrix (m × n) (m × n) A :=
  Matrix.of fun i j =>
    (if i.2 = j.2 then F i.1 j.1 else 0) + (if i.1 = j.1 then G i.2 j.2 else 0)

lemma tsumM_apply [AddZeroClass A] (F : Matrix m m A) (G : Matrix n n A) (i j) :
    tsumM F G i j =
      (if i.2 = j.2 then F i.1 j.1 else 0) + (if i.1 = j.1 then G i.2 j.2 else 0) :=
  rfl

lemma tsumM_map [AddZeroClass A] [AddZeroClass B] (F : Matrix m m A) (G : Matrix n n A)
    {T : Type} [FunLike T A B] [AddMonoidHomClass T A B] (f : T) :
    (tsumM F G).map f = tsumM (F.map f) (G.map f) := by
  ext; simp [tsumM_apply, apply_ite f]

lemma tsumM_eq [Semiring A] (F : Matrix m m A) (G : Matrix n n A) :
    tsumM F G = F ⊗ₖ 1 + 1 ⊗ₖ G := by
  ext; simp [tsumM_apply, Matrix.one_apply, mul_ite, ite_mul]

lemma tsumM_smul [AddCommMonoid A] [DistribSMul B A] (F : Matrix m m A)
    (G : Matrix n n A) (c : B) :
    tsumM (c • F) (c • G) = c • tsumM F G := by
  ext; simp [tsumM_apply, smul_add, smul_ite]

lemma tsumM_add [AddCommMonoid A] (F F' : Matrix m m A) (G G' : Matrix n n A) :
    tsumM (F+F') (G+G') = tsumM F G + tsumM F' G' := by
  ext; simp only [tsumM_apply, Matrix.add_apply]; split_ifs <;> abel

lemma tsumM_sub [AddCommGroup A] (F F' : Matrix m m A) (G G' : Matrix n n A) :
    tsumM (F-F') (G-G') = tsumM F G - tsumM F' G' := by
  rw [eq_sub_iff_add_eq, ← tsumM_add, sub_add_cancel, sub_add_cancel]

lemma tsumM_diagonal [AddZeroClass A] (d : m → A) (e : n → A) :
    tsumM (diagonal d) (diagonal e) = diagonal (fun i => d i.1 + e i.2) := by
  ext ⟨i,j⟩ ⟨p,q⟩
  by_cases i = p <;> by_cases j = q <;> simp [tsumM_apply, *]

end

open OAI.NumberTheory.Transcendence.IteratedPeriods

variable [Fintype m] [Fintype n] {F : Matrix m m ℂ} {G : Matrix n n ℂ}

lemma tsumM_nilpotent (hf : IsNilpotent F) (hg : IsNilpotent G) :
    IsNilpotent (tsumM F G) := by rw [tsumM_eq]; exact isNilpotent_kroneckerSum hf hg

lemma tsumM_spectrum (hg : IsNilpotent G) :
    spectrum ℂ (tsumM F G) ⊆ spectrum ℂ F := by
  intro z
  contrapose
  rw [spectrum.notMem_iff, spectrum.notMem_iff,
    Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
  intro h
  have t := (hg.map (kroneckerRight m)).neg.isUnit_add_left_of_commute (h.map (kroneckerLeft n))
    (commute_kroneckerLeft_kroneckerRight ..).symm.neg_left
  rw [map_sub] at t
  change IsUnit (((z • (1 : Matrix m m ℂ)) ⊗ₖ (1 : Matrix n n ℂ) - F ⊗ₖ 1) + -(1 ⊗ₖ G)) at t
  rw [smul_kronecker, one_kronecker_one] at t
  rw [tsumM_eq, ← sub_sub, sub_eq_add_neg _ (1 ⊗ₖ G)]
  exact t

end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice
