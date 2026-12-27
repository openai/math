module

public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Bit projectors

Binary expansions on an object of a preadditive category. The indexing
starts at zero, so `term i` uses mesh `1 / 2^(i+1)`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.P3.Vol

variable {C : Type*} [Category* C] [Preadditive C]

/-- Commuting bit projectors. -/
@[ext]
structure Bit (X : C) where
  bit : ℕ → End X
  idem : ∀ i, bit i * bit i = bit i
  commute : ∀ i j, Commute (bit i) (bit j)

namespace Bit

variable {X : C} (B : Bit X)

def trunc (n : ℕ) : Bit X where
  bit i := if i < n then B.bit i else 0
  idem i := by split <;> simp [B.idem]
  commute i j := by
    by_cases hi : i < n <;> by_cases hj : j < n <;> simp [hi, hj, B.commute]

def shift (n : ℕ) : Bit X where
  bit i := B.bit (n + i)
  idem _ := B.idem _
  commute _ _ := B.commute _ _

def mesh (n : ℕ) : ℝ := (2 ^ n)⁻¹

def digit (i : ℕ) (s : Bool) : End X := if s then B.bit i else 1 - B.bit i

def cell {n : ℕ} (s : Fin n → Bool) : End X :=
  (List.ofFn fun i => B.digit i.val (s i)).prod

variable {n : ℕ}

@[simp]
lemma bit_trunc (n i : ℕ) : (B.trunc n).bit i = if i < n then B.bit i else 0 := rfl

omit [Preadditive C] in
@[simp]
lemma bit_shift (n i : ℕ) : (B.shift n).bit i = B.bit (n + i) := rfl

@[simp]
lemma digit_true (i : ℕ) : B.digit i true = B.bit i := rfl

@[simp]
lemma digit_false (i : ℕ) : B.digit i false = 1 - B.bit i := rfl

@[simp]
lemma cell_zero (s : Fin 0 → Bool) : B.cell s = 1 := by simp [cell]

lemma cell_succ (s : Fin (n+1) → Bool) :
    B.cell s = B.cell (fun i => s i.castSucc) * B.digit n (s (Fin.last n)) := by
  rw [cell, List.ofFn_succ']; simp [cell]

lemma sum_cell (n : ℕ) : ∑ s : Fin n → Bool, B.cell s = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ => Bool)), Fintype.sum_prod_type]
    simp [-End.mul_def, -End.one_def, cell_succ, ← Finset.sum_mul, ih]

lemma bit_mul_digit (i : ℕ) (s : Bool) :
    B.bit i * B.digit i s = if s then B.digit i s else 0 := by
  cases s <;> simp [mul_sub, B.idem]

lemma commute_digit {x : End X} (h : ∀ i, Commute x (B.bit i)) (i : ℕ) (s : Bool) :
    Commute x (B.digit i s) := by
  unfold digit
  split
  · exact h i
  · exact (Commute.one_right _).sub_right (h i)

lemma commute_cell {x : End X} (h : ∀ i, Commute x (B.bit i)) (s : Fin n → Bool) :
    Commute x (B.cell s) := by
  apply Commute.list_prod_right
  intro _ ha
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  exact B.commute_digit h _ _

lemma bit_mul_cell (s : Fin n → Bool) (i : Fin n) :
    B.bit i * B.cell s = if s i then B.cell s else 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    induction i using Fin.lastCases with
    | last =>
      rw [cell_succ, ← mul_assoc, (B.commute_cell (B.commute _) _).eq, mul_assoc,
        Fin.val_last, bit_mul_digit, mul_ite, mul_zero]
    | cast i =>
      rw [cell_succ, ← mul_assoc, Fin.val_castSucc, ih, ite_mul, zero_mul]

lemma digit_mul_cell (s : Fin n → Bool) (i : Fin n) (d : Bool) :
    B.digit i d * B.cell s = if d = s i then B.cell s else 0 := by
  cases d <;> cases h : s i <;> simp [-End.mul_def, -End.one_def, sub_mul, bit_mul_cell, h]

lemma cell_orthogonal {s t : Fin n → Bool} (h : s ≠ t) :
    B.cell s * B.cell t = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  have hc (j : ℕ) : Commute (B.digit i (s i)) (B.bit j) :=
    (B.commute_digit (B.commute j) _ _).symm
  calc
    B.cell s * B.cell t = B.digit i (s i) * B.cell s * B.cell t := by
      rw [digit_mul_cell, _root_.ite_eq_left rfl]
    _ = 0 := by rw [(B.commute_cell hc _).eq, mul_assoc, digit_mul_cell, _root_.ite_eq_right hi, mul_zero]

lemma cell_idem (s : Fin n → Bool) : B.cell s * B.cell s = B.cell s := by
  have h : ∑ t, B.cell t * B.cell s = B.cell s * B.cell s :=
    Finset.sum_eq_single_of_mem s (Finset.mem_univ _) fun _ _ h => B.cell_orthogonal h
  rw [← h, ← Finset.sum_mul, B.sum_cell, one_mul]

@[simp] lemma mesh_zero : mesh 0 = 1 := by simp [mesh]

lemma mesh_pos (n : ℕ) : 0 < mesh n := by unfold mesh; positivity

lemma mesh_add (n m : ℕ) : mesh (n+m) = mesh n * mesh m := by simp [mesh, pow_add, mul_comm]

lemma mesh_succ (n : ℕ) : mesh (n+1) = mesh n / 2 := by rw [mesh_add]; simp [mesh, div_eq_mul_inv]

lemma mesh_exp (n : ℕ) : mesh n = Real.exp (-(Real.log 2 * n)) := by
  rw [mul_comm, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rfl

/-- The left endpoint. -/
def val (s : Fin n → Bool) : ℝ :=
  ∑ i, if s i then mesh (i.val + 1) else 0

lemma val_nonneg (s : Fin n → Bool) : 0 ≤ val s :=
  Finset.sum_nonneg fun _ _ => by split; exact (mesh_pos _).le; exact le_rfl

@[simp] lemma val_zero (s : Fin 0 → Bool) : val s = 0 := by simp [val]

lemma val_succ (s : Fin (n+1) → Bool) :
    val s = val (fun i => s i.castSucc) + (if s (Fin.last n) then mesh (n+1) else 0) := by
  rw [val, Fin.sum_univ_castSucc]; rfl

lemma val_add_mesh_le (s : Fin n → Bool) : val s + mesh n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [val_succ, mesh_succ]
    specialize ih (fun i => s i.castSucc)
    have := mesh_pos n
    split <;> linarith

lemma val_le_one (s : Fin n → Bool) : val s ≤ 1 :=
  le_trans (le_add_of_nonneg_right (mesh_pos _).le) (val_add_mesh_le s)

/-- Support condition: every prefix cell with nonzero projector has
its affine interval touching `[l,h]`. -/
def Touch (a b l h : ℝ) : Prop :=
  ∀ {n : ℕ} (s : Fin n → Bool), B.cell s ≠ 0 →
    ∃ x ∈ Set.Icc (val s) (val s + mesh n), a + b*x ∈ Set.Icc l h

lemma touch_unit : B.Touch 0 1 0 1 := by
  intro n s _
  refine ⟨_, ⟨le_rfl, le_add_of_nonneg_right (mesh_pos _).le⟩, ?_⟩
  rw [zero_add, one_mul]
  exact ⟨val_nonneg _, val_le_one _⟩

variable [Linear ℝ C]

def term (i : ℕ) : End X := mesh (i+1) • B.bit i

def pref (n : ℕ) : End X := ∑ i ∈ Finset.range n, B.term i

@[simp] lemma pref_zero : B.pref 0 = 0 := by simp [pref]

lemma pref_succ (n : ℕ) : B.pref (n+1) = B.pref n + B.term n :=
  Finset.sum_range_succ _ _

lemma pref_fin (n : ℕ) : B.pref n = ∑ i : Fin n, B.term i :=
  (Fin.sum_univ_eq_sum_range _ _).symm

lemma term_shift (n i : ℕ) : mesh n • (B.shift n).term i = B.term (n+i) := by
  rw [term, bit_shift, smul_smul, ← mesh_add, ← Nat.add_assoc, term]

lemma pref_add (n m : ℕ) :
    B.pref (n+m) = B.pref n + mesh n • (B.shift n).pref m := by
  simp only [pref, Finset.sum_range_add, Finset.smul_sum, term_shift]

lemma term_trunc (n i : ℕ) :
    (B.trunc n).term i = if i < n then B.term i else 0 := by
  simp [term]

lemma commute_pref {x : End X} (h : ∀ i, Commute x (B.bit i)) (n : ℕ) :
    Commute x (B.pref n) :=
  Commute.sum_right _ _ _ fun _ _ => (h _).smul_right _

lemma pref_mul_cell (s : Fin n → Bool) :
    B.pref n * B.cell s = val s • B.cell s := by
  rw [pref_fin, Finset.sum_mul, val, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [term, smul_mul_assoc, bit_mul_cell]
  split
  · rfl
  · rw [smul_zero, zero_smul]

open Polynomial

lemma aeval_mul {x e : End X} {t : ℝ} (h : x * e = t • e) (p : ℝ[X]) :
    aeval x p * e = p.eval t • e := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C, eval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  | add p q hp hq =>
    rw [map_add, add_mul, hp, hq, eval_add, add_smul]
  | monomial k a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, mul_assoc, h, mul_smul_comm, ih,
      smul_smul, mul_comm t]
    conv_rhs => rw [eval_mul, eval_X]

lemma aeval_affine_mul_cell (a b : ℝ) (p : ℝ[X]) (s : Fin n → Bool) :
    aeval (a • 1 + b • B.pref n) p * B.cell s = p.eval (a + b * val s) • B.cell s :=
  aeval_mul (by
    rw [add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, pref_mul_cell, smul_smul, add_smul]) p

lemma aeval_affine_pref (a b : ℝ) (n : ℕ) (p : ℝ[X]) :
    aeval (a • 1 + b • B.pref n) p =
      ∑ s : Fin n → Bool, p.eval (a + b * val s) • B.cell s := by
  conv_lhs =>
    rw [← mul_one (aeval _ p)]
    rhs
    rw [← B.sum_cell n]
  simp only [Finset.mul_sum, aeval_affine_mul_cell]

lemma aeval_pref (n : ℕ) (p : ℝ[X]) :
    aeval (B.pref n) p = ∑ s : Fin n → Bool, p.eval (val s) • B.cell s := by
  simpa only [zero_smul, one_smul, zero_add, one_mul] using B.aeval_affine_pref 0 1 n p

variable [TopologicalSpace (End X)]

def time : End X := ∑' i, B.term i

@[simp] lemma time_trunc (n : ℕ) : (B.trunc n).time = B.pref n := by
  unfold time pref
  rw [tsum_eq_sum (s := Finset.range n)]
  · exact Finset.sum_congr rfl fun i hi =>
      (B.term_trunc n i).trans (_root_.ite_eq_left (Finset.mem_range.mp hi))
  · exact fun i hi => (B.term_trunc n i).trans (_root_.ite_eq_right (mt Finset.mem_range.mpr hi))

end Bit

end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
