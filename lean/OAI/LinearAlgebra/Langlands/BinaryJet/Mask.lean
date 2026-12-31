module

public import OAI.LinearAlgebra.Langlands.BinaryJet.Kron
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith

/-!
# A row-orthogonalizability condition
-/

@[expose] public section
namespace OAI.LinearAlgebra.Langlands.BinaryJet
open Matrix

variable {α : Type*} [Preorder α] [Fintype α] [DecidableEq α]

/-- For a basis and its inverse. There is an orthogonal matrix such that
the transition matrix in both directions is lower triangular for the
given order. -/
def Adapted (A B : Matrix α α ℝ) : Prop :=
  ∃ Q : Matrix α α ℝ, Q * Qᵀ = 1 ∧
    (∀ x y, (A * Qᵀ) x y ≠ 0 → y ≤ x) ∧
    (∀ x y, (Q * B) x y ≠ 0 → y ≤ x)

lemma adapted_kron {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → Type*}
    [∀ i, Preorder (m i)] [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    {A B : ∀ i, Matrix (m i) (m i) ℝ}
    (h : ∀ i, Adapted (A i) (B i)) : Adapted (kron A) (kron B) := by
  choose Q hQ hA hB using h
  refine ⟨kron Q, ?_, ?_, ?_⟩
  · simp_rw [← kron_transpose, ← kron_mul, hQ, kron_one]
  · rw [← kron_transpose, ← kron_mul]
    exact fun _ _ hn i => hA i _ _ (kron_nonzero hn i)
  · rw [← kron_mul]
    exact fun _ _ hn i => hB i _ _ (kron_nonzero hn i)

end OAI.LinearAlgebra.Langlands.BinaryJet

end

/-!
# Automatic orthogonalizability for linear orders
-/

namespace OAI.LinearAlgebra.Langlands.BinaryJet
open Matrix InnerProductSpace
open scoped RealInnerProductSpace
variable {α : Type*} [LinearOrder α] [Fintype α]

public lemma adapted_linear {A B : Matrix α α ℝ} (h : A * B = 1) : Adapted A B := by
  let : LocallyFiniteOrderBot α :=
    ⟨fun a => {x | x < a}, fun a => {x | x ≤ a}, by simp, by simp⟩
  let f : α → EuclideanSpace ℝ α := fun i => WithLp.toLp 2 (A i)
  have dim : Module.finrank ℝ (EuclideanSpace ℝ α) = Fintype.card α := by simp
  let v := gramSchmidtOrthonormalBasis dim f
  let Q : Matrix α α ℝ := .of (fun i j => v i j)
  have unit : Q * Qᵀ = 1 := by
    ext i j
    simpa [PiLp.inner_apply, Q, Matrix.mul_apply, Matrix.one_apply, mul_comm]
      using orthonormal_iff_ite.mp v.orthonormal i j
  have tr : (A * Qᵀ).BlockTriangular OrderDual.toDual := by
    intro i j he
    simpa [PiLp.inner_apply, Q, Matrix.mul_apply, f]
      using gramSchmidtOrthonormalBasis_inv_triangular dim f (show i < j from he)
  have eq : (A * Qᵀ) * (Q * B) = 1 := by
    rw [← mul_assoc, mul_assoc A, mul_eq_one_comm.mp unit, mul_one, h]
  let := (IsUnit.of_mul_eq_one _ eq).invertible
  have tr' := blockTriangular_inv_of_blockTriangular tr
  rw [inv_eq_right_inv eq] at tr'
  exact ⟨Q, unit, fun _ _ hn => le_of_not_gt (fun e => hn (tr e)),
    fun _ _ hn => le_of_not_gt (fun e => hn (tr' e))⟩

end OAI.LinearAlgebra.Langlands.BinaryJet

/-!
# Integral masks

Split a scalar in two integral operators with prescribed support
in row coordinates, preserving exponential archimedean size.
The support of each is allowed to extend triangularly from the
prescribed mask.

Use an orthogonalization respecting triangularity to make a
small archimedean solution, then round in the integral row basis.
Part of Paper 1 toric:add.
-/

namespace OAI.LinearAlgebra.Langlands.BinaryJet
open Matrix

variable {α : Type*}

@[expose] public def Small (c : ℝ) (M : Matrix α α ℝ) : Prop :=
  ∀ i j, |M i j| ≤ c

@[expose] public def Covers [Preorder α] {R : Type*} [Zero R]
    (s : Set α) (M : Matrix α α R) : Prop :=
  ∀ i j, M i j ≠ 0 → ∃ k ∈ s, k ≤ i ∧ j ≤ k

variable [Fintype α] {A B : Matrix α α ℝ}

private lemma mul {a b} (ha : Small a A) (hb : Small b B) :
    Small (Fintype.card α * (a * b)) (A * B) := by
  intro i j
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  trans ∑ _k : α, a * b
  · refine Finset.sum_le_sum fun k _ => ?_
    rw [abs_mul]
    exact mul_le_mul (ha i k) (hb k j) (abs_nonneg _) ((abs_nonneg _).trans (ha i k))
  · simp

variable [DecidableEq α]

private lemma orth {Q : Matrix α α ℝ} (h : Q * Qᵀ = 1) : Small 1 Q := by
  intro i j
  have e : ∑ k, Q i k * Q i k = 1 := by simpa [Matrix.mul_apply] using congrArg (· i i) h
  have : Q i j * Q i j ≤ 1 :=
    e ▸ Finset.single_le_sum (f := fun k => Q i k * Q i k)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j)
  rw [abs_le]
  constructor <;> nlinarith

variable [Preorder α]

private lemma realMasks (inv : A * B = 1) (h : Adapted A B) (s : Set α) (z : ℝ) :
    ∃ M N : Matrix α α ℝ, M + N = z • (1 : Matrix α α ℝ) ∧
      Covers s M ∧ Covers sᶜ N ∧
      Small ((Fintype.card α : ℝ)^2 * |z|) (B * M * A) ∧
      Small ((Fintype.card α : ℝ)^2 * |z|) (B * N * A) := by
  classical
  obtain ⟨Q, hQ, h₁, h₂⟩ := h
  let D (t : Set α) := diagonal (fun i => if i ∈ t then z else 0)
  let M (t : Set α) := A * Qᵀ * D t * (Q * B)
  have cov t : Covers t (M t) := by
    intro i j hn
    by_contra! he
    apply hn
    unfold M
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    unfold D
    rw [mul_diagonal]
    split_ifs with hk
    · rw [mul_eq_zero]
      by_cases ha : (A * Qᵀ) i k = 0
      · simp [ha]
      · exact .inr (Classical.byContradiction fun hb => he k hk (h₁ i k ha) (h₂ k j hb))
    · simp
  have bd t : Small ((Fintype.card α : ℝ)^2 * |z|) (B * M t * A) := by
    have ht : Small |z| (D t) := by
      intro i j
      by_cases e : i = j
      · subst j
        by_cases h : i ∈ t <;> simp [D, h]
      · simp [D, e]
    have f : B * M t * A = Qᵀ * D t * Q := by
      simp only [M, ← mul_assoc, mul_eq_one_comm.mp inv, one_mul]
      rw [mul_assoc, mul_eq_one_comm.mp inv, mul_one]
    rw [f]
    simpa [sq, mul_assoc] using mul (mul (orth (mul_eq_one_comm.mp hQ)) ht) (orth hQ)
  refine ⟨M s, M sᶜ, ?_, cov s, cov _, bd _, bd _⟩
  have e : D s + D sᶜ = z • (1 : Matrix α α ℝ) := by
    ext i j
    by_cases a : i = j
    · subst j
      by_cases b : i ∈ s <;> simp [D, b]
    · simp [D, a]
  unfold M
  rw [← add_mul, ← mul_add, e, mul_smul_comm, mul_one, smul_mul_assoc,
    ← mul_assoc, mul_assoc A, mul_eq_one_comm.mp hQ, mul_one, inv]

local notation "real" => Int.castRingHom ℝ

public theorem intMasks (inv : A * B = 1) (h : Adapted A B) (s : Set α) (z : ℤ)
    {a b : ℝ} (ha : Small a A) (hb : Small b B) :
    ∃ M N : Matrix α α ℤ, M + N = z • (1 : Matrix α α ℤ) ∧
      Covers s M ∧ Covers sᶜ N ∧
      Small ((Fintype.card α : ℝ)^2 * (|(z:ℝ)| + b*a)) (B * (M.map real) * A) ∧
      Small ((Fintype.card α : ℝ)^2 * (|(z:ℝ)| + b*a)) (B * (N.map real) * A) := by
  obtain ⟨X, Y, eq, hX, hY, hx, hy⟩ := realMasks inv h s z
  let M : Matrix α α ℤ := .of fun i j => ⌊X i j⌋
  let N : Matrix α α ℤ := .of fun i j => ⌈Y i j⌉
  have bd {Z : Matrix α α ℝ} {P : Matrix α α ℤ}
      (hz : Small ((Fintype.card α : ℝ)^2 * |(z:ℝ)|) (B * Z * A))
      (err : Small 1 (P.map real - Z)) :
      Small ((Fintype.card α : ℝ)^2 * (|(z:ℝ)| + b*a)) (B * (P.map real) * A) := by
    intro i j
    rw [← sub_add_cancel (P.map real) Z, mul_add, add_mul, Matrix.add_apply]
    apply ((abs_add_le ..).trans (add_le_add (mul (mul hb err) ha i j) (hz i j))).trans
    exact le_of_eq (by ring)
  refine ⟨M, N, ?_, fun i j hn => hX i j ?_, fun i j hn => hY i j ?_, bd hx ?_, bd hy ?_⟩
  · ext i j
    let u := (z • (1 : Matrix α α ℤ)) i j
    have e : X i j + Y i j = u := by
      simpa [u, Matrix.one_apply] using congrArg (· i j) eq
    change ⌊X i j⌋ + ⌈Y i j⌉ = u
    rw [show Y i j = u + -X i j by linarith, Int.ceil_intCast_add, Int.ceil_neg]
    omega
  · intro e; simp [M, e] at hn
  · intro e; simp [N, e] at hn
  · intro i j
    change |(⌊X i j⌋:ℝ) - X i j| ≤ 1
    rw [abs_le]
    constructor <;> linarith [Int.floor_le (X i j), Int.lt_floor_add_one (X i j)]
  · intro i j
    change |(⌈Y i j⌉:ℝ) - Y i j| ≤ 1
    rw [abs_le]
    constructor <;> linarith [Int.le_ceil (Y i j), Int.ceil_lt_add_one (Y i j)]

end OAI.LinearAlgebra.Langlands.BinaryJet
