module
public import OAI.NumberTheory.Langlands.OCRealization

public import OAI.NumberTheory.Langlands.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Scalar

import OAI.NumberTheory.Langlands.Base.Good
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
import OAI.NumberTheory.Langlands.LFieldCountable

import OAI.NumberTheory.Langlands.OC.Mat.BudgetSize

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Base

open ArithmeticIntersections Arith OC
open scoped Ac

private theorem fields (x y : AlgClosure ℚ) :
    ∃ (F : LField) (a b : F), F.emb a = x ∧ F.emb b = y := by
  obtain ⟨F,a,rfl⟩ := LField.exists_emb x
  obtain ⟨E,b,rfl⟩ := LField.exists_emb y
  exact ⟨F ⊔ E, LField.incl le_sup_left a, LField.incl le_sup_right b, by simp, by simp⟩

private theorem admissible (s : Scale) {F : LField} (x : F) :
    Mat.Admissible (.scalar (s := s) fun _ => x) := ⟨_, Mat.budget_scalar_const s x⟩

variable {B : Base}

theorem Ordinary.one_scalar (h : B.Ordinary) : B.scalar 1 = aid _ := by
  obtain ⟨s,⟨r⟩⟩ := h
  let F : LField := ⊥
  apply B.R.unit.map_injective B.R.unit
  rw (transparency := .instances) [Bundle.map_aid, ← map_one F.emb, ← r.scalar]
  have h : Mat.scalar (s := s) (fun _ => (1 : F)) = Mat.id _ := by
    ext i j k
    simp [Mat.id, Mat.scalar_apply, Mat.ofFn_apply, Subsingleton.elim k j]
  rw [h]
  exact (r.good F).id _

theorem Ordinary.add_scalar (h : B.Ordinary) (x y) : B.scalar (x+y) = B.scalar x + B.scalar y := by
  obtain ⟨s,⟨r⟩⟩ := h
  obtain ⟨F,a,b,rfl,rfl⟩ := fields x y
  apply B.R.unit.map_injective B.R.unit

  rw (transparency := .instances) [← map_add, Bundle.map_add, ← r.scalar, ← r.scalar, ← r.scalar]
  exact (r.good F).add (A := .one) (B := .one) (admissible s a) (admissible s b)

theorem Ordinary.mul_scalar (h : B.Ordinary) (x y) : B.scalar (x*y) = B.scalar x ≫ₐ B.scalar y := by
  obtain ⟨s,⟨r⟩⟩ := h
  obtain ⟨F,a,b,rfl,rfl⟩ := fields x y
  apply B.R.unit.map_injective B.R.unit
  rw (transparency := .instances) [← map_mul, Bundle.map_seq _ B.R.unit,
    ← r.scalar, ← r.scalar, ← r.scalar]
  have h : Mat.scalar (s := s) (fun _ => a*b) =
      (Mat.scalar (fun _ => a)).seq (.scalar (fun _ => b)) := by
    ext
    simp [Mat.seq, Matrix.mul_apply, Mat.scalar_apply, mul_comm]
  rw [h]
  exact (r.good F).seq (A := .one) (B := .one) (C := .one) (admissible s a) (admissible s b)

variable (B : Base) [B.Valid]

theorem scalar_one : B.scalar 1 = aid _ := B.ordinary.one_scalar
theorem scalar_add (x y) : B.scalar (x+y) = B.scalar x + B.scalar y := B.ordinary.add_scalar x y
theorem scalar_mul (x y) : B.scalar (x*y) = B.scalar x ≫ₐ B.scalar y := B.ordinary.mul_scalar x y

/-- Constant scalars as a field map. -/
def scalarHom : AlgClosure ℚ →+* B.R.k where
  toFun x := B.R.kEnd.symm (B.scalar x)
  map_one' := B.scalar_one
  map_zero' := by
    apply B.R.kEnd.injective
    rw [RingEquiv.apply_symm_apply, map_zero]
    exact (AddMonoidHom.mk' _ B.scalar_add).map_zero
  map_add' x y := B.scalar_add x y
  map_mul' x y := by rw [mul_comm x y]; exact B.scalar_mul y x

@[instance_reducible]
def scalarAlgebra : Algebra (AlgClosure ℚ) B.R.k := B.scalarHom.toAlgebra

class ScalarCompat (B : Base) [Algebra (AlgClosure ℚ) B.R.k] : Prop where
  compat (x) : B.R.kEnd (algebraMap (AlgClosure ℚ) B.R.k x) = B.scalar x

theorem scalarCompat : letI := B.scalarAlgebra; B.ScalarCompat := by
  let := B.scalarAlgebra
  exact ⟨fun _ => rfl⟩

end OAI.NumberTheory.Langlands.Base

