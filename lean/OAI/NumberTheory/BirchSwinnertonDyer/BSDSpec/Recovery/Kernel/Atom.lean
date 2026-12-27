module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Kernel.Mask
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Rank-one spectral atoms on a line. -/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Kernel

open Matrix
open scoped ComplexConjugate InnerProductSpace

open Complex (I exp)
variable {ι : Type}

def atom (u : ι → ℝ) (z a : ℂ) : Mat ι :=
  of fun i j => exp (((u i : ℂ) - u j) * z) * a

def column (u : ι → ℝ) (z : ℂ) (i : ι) : ℂ :=
  exp ((u i : ℂ) * z)

theorem atom_rank (u : ι → ℝ) (z a : ℂ) (i j) :
    atom u z a i j = column u z i * (column u (-z) j * a) := by
  rw [atom, of_apply, column, column, ← mul_assoc, ← Complex.exp_add]
  ring_nf

theorem column_conj (u : ι → ℝ) (x : ℝ) (i : ι) :
    conj (column u (I*x) i) = column u (-(I*x)) i := by
  simp [column, ← Complex.exp_conj]

theorem column_norm (u : ι → ℝ) (x : ℝ) (i : ι) : ‖column u (I*x) i‖ = 1 := by
  simp [column, Complex.norm_exp]

theorem column_sub (u : ι → ℝ) (x y : ℝ) (i : ι) :
    ‖column u (I*x) i - column u (I*y) i‖ ≤ |u i| * |x-y| := by
  have eq : column u (I*x) i = column u (I*y) i * exp (I * ↑(u i * (x-y))) := by
    rw [column, column, ← Complex.exp_add]
    push_cast
    ring_nf
  rw [eq, ← mul_sub_one, norm_mul, column_norm, one_mul, ← abs_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

namespace Mask

variable [Fintype ι] [DecidableEq ι] (P : Mask ι) (u : ι → ℝ)

theorem atom_kill (z a : ℂ) (h : P.kills (column u z)) :
    P.peek (atom u z a) = 0 :=
  P.rank_kill _ (fun j => column u (-z) j * a) (atom_rank _ _ _) h

theorem atom_bound (x : ℝ) (a : ℂ) :
    ‖P.peek (atom u (I*x) a)‖ ≤ Fintype.card ι * ‖a‖ := by
  refine P.rank_bound _ (fun j => column u (-(I*x)) j * a) (atom_rank _ _ _) (fun i j => ?_)
  simp only [atom_rank, ← column_conj, norm_mul, RCLike.norm_conj, column_norm, one_mul, le_rfl]

/-- Weight of the mask tester. -/
def weight (x : ℝ) : ℝ :=
  (P.peek (atom u (I*x) 1)).re

private theorem peek_weight (x : ℝ) :
    P.peek (atom u (I*x) 1) = (P.weight u x : ℂ) ∧ 0 ≤ P.weight u x := by
  let v := column u (I*x)
  let a : Mat ι := atom u (I*x) 1
  have rank : ∀ i j, a i j = v i * (star v) j := by
    intro i j
    simpa only [Pi.star_apply, starRingEnd_apply, v, mul_one, ← column_conj] using atom_rank u (I*x) 1 i j
  obtain ⟨w, hw, eq⟩ : ∃ w : ℝ, 0 ≤ w ∧ P.peek a = w := by
    let b k := ⟪P.row k, WithLp.toLp 2 v⟫_ℂ
    refine ⟨∑ k, Complex.normSq (b k), Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _), ?_⟩
    rw [P.peek_rank _ _ rank, star_star, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun k _ => (mul_comm _ _).trans (Complex.mul_conj _)
  have he : P.weight u x = w := congrArg Complex.re eq
  rw [he]
  exact ⟨eq, hw⟩

theorem peek_atom (x : ℝ) (a : ℂ) : P.peek (atom u (I*x) a) = a * P.weight u x := by
  rw [← (P.peek_weight u x).1, ← smul_eq_mul a, ← map_smul]
  congr 1; ext
  simp [atom, mul_comm]

theorem weight_nonneg (x : ℝ) : 0 ≤ P.weight u x :=
  (P.peek_weight u x).2

theorem weight_le (x : ℝ) : P.weight u x ≤ Fintype.card ι :=
  (Complex.re_le_norm _).trans ((P.atom_bound u x 1).trans (by simp))

theorem weight_kill (x : ℝ) (h : P.kills (column u (I*x))) : P.weight u x = 0 := by
  rw [weight, P.atom_kill _ _ _ h]
  rfl

theorem weight_lip {w : ℝ} (hu : ∀ i, |u i| ≤ w) (x y : ℝ) :
    |P.weight u x - P.weight u y| ≤ Fintype.card ι * (2 * w * |x-y|) := by
  let v := column u (I*x)
  let b := column u (I*y)
  let A : Mat ι := of fun i j => (v i - b i) * conj (v j)
  let B : Mat ι := of fun i j => b i * conj (v j - b j)
  have eq : atom u (I*x) 1 - atom u (I*y) 1 = A + B := by
    ext
    simp only [Matrix.sub_apply, atom_rank, mul_one, ← column_conj, Matrix.add_apply,
      A, B, of_apply, v, b, map_sub]
    ring
  rw [weight, weight, ← Complex.sub_re, ← map_sub, eq, map_add]
  refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
  rw [two_mul, add_mul, mul_add]
  have diff (i) := (column_sub u x y i).trans
    (mul_le_mul_of_nonneg_right (hu i) (abs_nonneg _))
  apply add_le_add
  · refine P.rank_bound (A := A) (v-b) (fun j => conj (v j)) (fun _ _ => rfl) (fun i j => ?_)
    simp only [A, of_apply, v, norm_mul, RCLike.norm_conj, column_norm, mul_one]
    exact diff i
  · refine P.rank_bound (A := B) b (fun j => conj (v j - b j)) (fun _ _ => rfl) (fun i j => ?_)
    simp only [B, of_apply, b, norm_mul, RCLike.norm_conj, column_norm, one_mul]
    exact diff j

theorem atom_lip {w : ℝ} (hu : ∀ i, |u i| ≤ w) (x y : ℝ) (a b : ℂ) :
    ‖P.peek (atom u (I*x) a) - P.peek (atom u (I*y) b)‖ ≤
    Fintype.card ι * (‖a-b‖ + 2 * w * |x-y| * ‖b‖) := by
  rw [peek_atom, peek_atom]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (b * P.weight u x) _).trans ?_
  rw [← sub_mul, ← mul_sub, norm_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg (P.weight_nonneg u x), Real.norm_eq_abs]
  exact (add_le_add
    (mul_le_mul_of_nonneg_left (P.weight_le u x) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (P.weight_lip u hu x y) (norm_nonneg _))).trans
    (le_of_eq (by ring))

end Mask
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Kernel
