module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Basic.Real.Basic

/-! # Finite codes of masked gates -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature

open scoped symmDiff

/-- A finite list of masks and coefficients describing an operator on a register array. -/
structure Scheme (K : Type*) [Field K] (J : Type) where
  idx : Type
  [fin : Fintype idx]
  mask : idx → Finset J
  coeff : idx → K
  sign (i) : coeff i ^ 2 = 1

attribute [instance] Scheme.fin

namespace Scheme

variable {K : Type*} [Field K] {J X : Type}

/-- Operator specified using a family of masked operators. -/
def mat (c : Scheme K J) (S : Finset J → Matrix X X K) : Matrix X X K :=
  ∑ i, c.coeff i • S (c.mask i)

/-- Weight, counting terms with multiplicity. -/
def weight (c : Scheme K J) (t : ℝ) : ℝ :=
  ∑ i, t ^ (c.mask i).card

/-- Like weight with possibly different costs per mask. -/
def cost (c : Scheme K J) (f : Finset J → ℝ) : ℝ :=
  ∑ i, f (c.mask i)

/-- The empty scheme. -/
def empty : Scheme K J :=
  { idx := Empty, mask := Empty.elim, coeff := Empty.elim, sign i := i.elim }

/-- A single term. -/
def single (I : Finset J) : Scheme K J :=
  { idx := Unit, mask := fun _ => I, coeff := fun _ => 1, sign _ := one_pow _ }

/-- Substitute for each mask another scheme. -/
def bind (c : Scheme K J) (d : c.idx → Scheme K J) : Scheme K J where
  idx := Σ i, (d i).idx
  mask z := (d z.1).mask z.2
  coeff z := c.coeff z.1 * (d z.1).coeff z.2
  sign z := by rw [mul_pow, sign, sign, mul_one]

lemma weight_eq (c : Scheme K J) (t : ℝ) : c.weight t = c.cost (fun H => t ^ H.card) := rfl

variable (S : Finset J → Matrix X X K) (t : Finset J → ℝ)

set_option backward.isDefEq.respectTransparency.types false in
@[simp] lemma mat_empty : empty.mat S = 0 := by simp [mat, empty]
set_option backward.isDefEq.respectTransparency.types false in
@[simp] lemma mat_single (I : Finset J) : (single I).mat S = S I := by simp [mat, single]

set_option backward.isDefEq.respectTransparency.types false in
lemma mat_bind (c : Scheme K J) (d : c.idx → Scheme K J) :
    (c.bind d).mat S = ∑ i, c.coeff i • (d i).mat S := by
  change ∑ z : (Σ i, (d i).idx),
    (c.coeff z.1 * (d z.1).coeff z.2) • S ((d z.1).mask z.2) = _
  simp [mat, Fintype.sum_sigma, Finset.smul_sum, mul_smul]

set_option backward.isDefEq.respectTransparency.types false in
@[simp] lemma cost_empty : empty.cost (K := K) t = 0 := by simp [cost, empty]
set_option backward.isDefEq.respectTransparency.types false in
@[simp] lemma cost_single (I : Finset J) : (single (K := K) I).cost t = t I := by
  simp [cost, single]

set_option backward.isDefEq.respectTransparency.types false in
lemma cost_bind (c : Scheme K J) (d : c.idx → Scheme K J) :
    (c.bind d).cost t = ∑ i, (d i).cost t := by
  change ∑ z : (Σ i, (d i).idx), t ((d z.1).mask z.2) = _
  simp [cost, Fintype.sum_sigma]

variable [DecidableEq J]

/-- If a scheme approximates `S I`, add `a` times its shifted discrepancy. -/
def step (c : Scheme K J) (I H : Finset J) (a : K) (ha : a ^ 2 = 1) : Scheme K J where
  idx := c.idx ⊕ Option c.idx
  mask := Sum.elim c.mask fun i => (i.elim I c.mask) ∆ H
  coeff := Sum.elim c.coeff fun i => a * (i.elim (-1) c.coeff)
  sign := by
    rintro (i|(_|i))
    · exact c.sign i
    · change (a * -1) ^ 2 = _
      rw [mul_neg_one, neg_sq, ha]
    · change (a * c.coeff i) ^ 2 = _
      rw [mul_pow, ha, sign, mul_one]

lemma cost_step (c : Scheme K J) (I H : Finset J) (a : K) (ha : a ^ 2 = 1) :
    (c.step I H a ha).cost t =
      c.cost t + (t (I ∆ H) + ∑ i, t (c.mask i ∆ H)) := by
  change ∑ i : c.idx ⊕ Option c.idx, t ((c.step I H a ha).mask i) = _
  rw [Fintype.sum_sum_type, Fintype.sum_option]
  rfl

variable [Fintype X] (hS : ∀ I H, S (I ∆ H) = S I * S H)
include hS

lemma mul_mat (c : Scheme K J) (H : Finset J) : S H * c.mat S = c.mat S * S H := by
  unfold mat
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, ← hS, ← hS, symmDiff_comm]

lemma resid_step (c : Scheme K J) (I H : Finset J) (a : K) (ha : a ^ 2 = 1) :
    S I - (c.step I H a ha).mat S =
      (S I - c.mat S) + a • ((S I - c.mat S) * S H) := by
  change S I - (∑ i : c.idx ⊕ Option c.idx,
    (c.step I H a ha).coeff i • S ((c.step I H a ha).mask i)) = _
  rw [Fintype.sum_sum_type, Fintype.sum_option]
  change S I - (c.mat S + ((a * -1) • S (I ∆ H) +
    ∑ i, (a * c.coeff i) • S (c.mask i ∆ H))) = _
  simp only [mat, hS, mul_smul, sub_mul, Finset.sum_mul, smul_mul_assoc, smul_sub,
    Finset.smul_sum, neg_smul, smul_neg, one_smul]
  abel

end Scheme
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature
