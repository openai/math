module

public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
import OAI.NumberTheory.BSD.C04.Pivot

/-!
# Bounded factorization
-/

public section
namespace OAI.NumberTheory.BSD
open Matrix

variable {K : Type*} [Field K] {m n k : Type*} [Fintype m] [Fintype k]

/-- If for every x, the entries of Bx are bounded by the sup norm of Ax,
then B factors through A with all coefficients bounded by 1. -/
lemma bounded_factor (v : AbsoluteValue K ℝ) (A : Matrix m k K) (B : Matrix n k K)
    (h : ∀ x, ∀ b : ℝ, 0 ≤ b → (∀ i, v ((A *ᵥ x) i) ≤ b) → ∀ j, v ((B *ᵥ x) j) ≤ b) :
    ∃ C : Matrix n m K, B = C * A ∧ ∀ i j, v (C i j) ≤ 1 := by
  classical
  obtain ⟨M, hv, hm, he⟩ := exists_retraction (LinearMap.range A.toLin') v
  have (j : m) : ∃ x, A *ᵥ x = M.col j := by
    obtain ⟨x,hx⟩ := hm (Pi.single j 1)
    exact ⟨x, by simpa using hx⟩
  choose f hf using this
  let F : Matrix k m K := (of f)ᵀ
  have hF : A * F = M := ext fun i j => congrFun (hf j) i
  refine ⟨B * F, ?_, fun i j => h (f j) _ zero_le_one (by rw [hf]; exact hv · j) i⟩
  apply ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← sub_eq_zero, ← mulVec_sub]
  funext j
  apply of_not_not
  intro dne
  apply (v.pos dne).not_ge
  apply h _ _ le_rfl
  rw [mulVec_sub, mulVec_mulVec _ A F, hF, he (A *ᵥ Pi.single i 1) ⟨_,rfl⟩, sub_self]
  intro l
  exact (map_zero v).le

lemma bounded_factor_subfield (v : AbsoluteValue K ℝ) (F : Subfield K)
    (A : Matrix m k K) (B : Matrix n k K)
    (hA : ∀ i j, A i j ∈ F) (hB : ∀ i j, B i j ∈ F)
    (h : ∀ x, ∀ b : ℝ, 0 ≤ b → (∀ i, v ((A *ᵥ x) i) ≤ b) → ∀ j, v ((B *ᵥ x) j) ≤ b) :
    ∃ C : Matrix n m K, B = C * A ∧ (∀ i j, C i j ∈ F) ∧ ∀ i j, v (C i j) ≤ 1 := by
  let w : AbsoluteValue F ℝ :=
    { toFun := v ∘ F.subtype
      map_mul' := fun _ _ => v.map_mul ..
      nonneg' := fun _ => v.nonneg _
      eq_zero' := fun _ => v.eq_zero.trans (map_eq_zero F.subtype)
      add_le' := fun _ _ => v.add_le .. }
  let A' : Matrix m k F := of fun i j => ⟨_, hA i j⟩
  let B' : Matrix n k F := of fun i j => ⟨_, hB i j⟩
  obtain ⟨C,hC,hv⟩ := bounded_factor w A' B' (fun x b hb => by
    change (∀ i, v (F.subtype _) ≤ b) → ∀ j, v (F.subtype _) ≤ b
    simp_rw [RingHom.map_mulVec]
    exact h _ b hb)
  exact ⟨C.map F.subtype, (congrArg (·.map F.subtype) hC).trans Matrix.map_mul,
    fun i j => (C i j).property, hv⟩

end OAI.NumberTheory.BSD
