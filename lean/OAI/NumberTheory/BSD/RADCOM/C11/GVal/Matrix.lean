module

public import OAI.NumberTheory.BSD.RADCOM.C11.GVal.Defs

/-!
# Real and integral binary matrix helpers

In particular quadratic values on block diagonals.
-/

@[expose] public section

noncomputable section
open Matrix
namespace OAI.NumberTheory.BSD.RADCOM.C11

variable {ι κ α : Type*}

theorem realM_isSymm {A : Matrix ι ι ℤ} (h : A.IsSymm) : (realM A).IsSymm := by
  ext i j
  rw [transpose_apply, realM_apply, realM_apply, h.apply]

theorem realM_zero : realM (0 : Matrix ι κ ℤ) = 0 := by ext; simp

theorem realM_add (A B : Matrix ι κ ℤ) :
    realM (A + B) = realM A + realM B := by ext; simp

theorem realM_sum {τ : Type*} (s : Finset τ) (f : τ → Matrix ι κ ℤ) :
    realM (∑ t ∈ s, f t) = ∑ t ∈ s, realM (f t) := by
  ext
  simp [Matrix.sum_apply]

theorem realM_det [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ) :
    (realM A).det = (A.det : ℝ) := by
  exact ((Int.castRingHom ℝ).map_det A).symm

section Quad

variable [Fintype ι]

theorem quadM_realM (A : Matrix ι ι ℤ) (u : ι → ℤ) :
    quadM (realM A) (fun i => u i) = ((quadM A u : ℤ) : ℝ) := by
  simp [quadM, mulVec, dotProduct]

variable [CommSemiring α]

def quadL (u : ι → α) : Matrix ι ι α →ₗ[α] α where
  toFun A := quadM A u
  map_add' _ _ := by rw [quadM, quadM, quadM, add_mulVec, dotProduct_add]
  map_smul' _ _ := by rw [quadM, quadM, smul_mulVec, dotProduct_smul]; rfl

@[simp] theorem quadL_apply (A : Matrix ι ι α) (u : ι → α) :
    quadL u A = quadM A u := rfl

theorem quadM_sum {τ : Type*} (s : Finset τ) (f : τ → Matrix ι ι α) (u : ι → α) :
    quadM (∑ t ∈ s, f t) u = ∑ t ∈ s, quadM (f t) u :=
  map_sum (quadL u) f s

end Quad

variable [DecidableEq ι]

theorem blocks_isSymm [Zero α]
    {A : ι → Matrix κ κ α} (h : ∀ i, (A i).IsSymm) :
    (blocks A).IsSymm := by
  ext ⟨i,k⟩ ⟨j,l⟩
  by_cases e : i = j
  · simp [e, (h j).apply k l]
  · simp [e, Ne.symm e]

theorem realM_blocks (A : ι → Matrix κ κ ℤ) :
    realM (blocks A) = blocks (fun i => realM (A i)) := by
  ext p q
  by_cases e : p.1 = q.1 <;> simp [e]

variable [Semiring α]

def blocksL : (ι → Matrix κ κ α) →ₗ[α] Matrix (ι × κ) (ι × κ) α where
  toFun := blocks
  map_add' _ _ := by ext p q; by_cases e : p.1 = q.1 <;> simp [e]
  map_smul' _ _ := by ext p q; by_cases e : p.1 = q.1 <;> simp [e]

@[simp] theorem blocksL_apply (A : ι → Matrix κ κ α) : blocksL A = blocks A := rfl

variable [Fintype ι] [Fintype κ]

theorem blocks_mulVec (A : ι → Matrix κ κ α) (u : ι × κ → α) (i j) :
    (blocks A *ᵥ u) (i, j) = (A i *ᵥ fun k => u (i, k)) j := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type_right, ite_mul]

theorem quadM_blocks (A : ι → Matrix κ κ α) (u : ι × κ → α) :
    quadM (blocks A) u = ∑ i, quadM (A i) (fun k => u (i, k)) := by
  simp [quadM, dotProduct, Fintype.sum_prod_type, blocks_mulVec]

end OAI.NumberTheory.BSD.RADCOM.C11
