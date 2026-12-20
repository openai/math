module

public import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Ticket
import Mathlib.Tactic.FinCases

-- Integer columns on tickets.
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.CAL

open Matrix C11EC

theorem common_den {I : Type*} [Fintype I] (f : I → ℝ)
    (rational : ∀ i, ∃ z : ℚ, f i = z) (n : ℕ) :
    ∃ m > n, ∃ b : I → ℤ, ∀ i, (b i : ℝ) = m * f i := by
  choose q h using rational
  let m := (n+1) * ∏ i, (q i).den
  have mn : n < m := Nat.lt_of_succ_le (Nat.le_mul_of_pos_right _
    (Finset.prod_pos fun _ _ => Rat.den_pos _))
  have dvd (i) : (q i).den ∣ m :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun j => (q j).den) (Finset.mem_univ i)) _
  choose c hc using dvd
  refine ⟨m,mn,fun i => c i * (q i).num,fun i => ?_⟩
  rw [hc i, h i, Rat.cast_def]
  push_cast
  have nz : ((q i).den:ℝ) ≠ 0 := by positivity
  rw [mul_comm _ ((q i).num : ℝ), mul_right_comm, mul_comm _ (_ / _), div_mul_cancel₀ _ nz]

def liftW (w : BVec) : Axis := fun i => w i

lemma whole_liftW (w : BVec) : Whole (liftW w) := fun _ => ⟨_,rfl⟩

namespace Ticket
variable {C : Sheet} [C.Tensor] [C.Linear KB] [C.Length] [C.Complete]
  {D : Desk C} {p : Ticket D}

private theorem binary {T : BMat} (s : T.IsSymm) (z : ∀ w, qval T w = 0) : T = 0 := by
  have a (i) : T i i = 0 := by rw [← qval_single T i, z]
  have b : T 0 1 = 0 := by simpa [qval_fin_two s, a] using z 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [a, b, s.apply 0 1]

theorem Valid.cols (h : p.Valid) (n : ℕ) :
    ∃ m > n, ∃ b : Matrix D.I (Fin 2) ℤ,
      (∀ w i, ((b *ᵥ w) i : ℝ) = m * p.Y (liftW w) i) ∧
      ∀ l, bᵀ * p.atlas.T l * b = 0 := by
  have whole (j : Fin 2) : Whole (Pi.single j 1) := by
    intro i
    by_cases e : i = j
    · exact ⟨1, by simp [e]⟩
    · exact ⟨0, by simp [e]⟩
  obtain ⟨m,mn,B,bh⟩ :=
    common_den (fun ij : D.I × Fin 2 => p.Y (Pi.single ij.2 1) ij.1)
      (fun _ => h.rational _ (whole _) _) n
  let b := Matrix.of (fun i j => B (i,j))
  have apply (w i) : ((b *ᵥ w) i : ℝ) = m * p.Y (liftW w) i := by
    have decomp : liftW w = ∑ j, (w j : ℝ) • Pi.single j (1:ℝ) := by
      ext; simp [liftW, Pi.single_apply]
    rw [decomp, map_sum]
    simp [b, mulVec, dotProduct, bh, Fin.sum_univ_two]
    ring
  refine ⟨m,mn,b,apply,fun l => binary (isSymm_congr (p.atlas.symm l) b) fun w => ?_⟩
  rw [qval_congr]
  let y := (m:ℝ) • liftW w
  have e : (fun i => ((b *ᵥ w) i : ℝ)) = p.Y y := by ext; simp [y, apply]
  have flat := h.flat y l
  rw [test, Beta.sq_dot] at flat
  change p.atlas.width l (b *ᵥ w) = 0
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_zero, ← Atlas.l_ev, e]
  exact flat

end Ticket
end OAI.NumberTheory.BSD.RADCOM.C11.CAL
