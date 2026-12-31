module

public import OAI.Combinatorics.Langlands.Crossing.OPlan
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.BoxAlg
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.RankCut
import OAI.NumberTheory.Langlands.FiniteArrowSums

/-!
# Finite two-wire plans, matrix and categorical forms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter Real
open scoped Ac Topology

namespace Overt

open Combinatorics.Langlands.Crossing OPlan

variable {W : Bool → Type} {u : Bool → ℕ}

abbrev Labels (W : Bool → Type) := W false × W true
abbrev Space (u : Bool → ℕ) := Fin (u false) × Fin (u true)

private abbrev pi (x : Labels W) : ∀ i, W i
| false => x.1
| true => x.2

abbrev mat (p : Bin W u) (s t : Fin p.k) (x y : Labels W) : Matrix (Space u) (Space u) ℚ :=
  (p.comp false s t x.1 y.1).kronecker (p.comp true s t x.2 y.2)

abbrev bad (p : Error W u) (x y : Labels W) : Matrix (Space u) (Space u) ℚ :=
  (p.comp false x.1 y.1).kronecker (p.comp true x.2 y.2)

lemma matrix_identity [∀ i, DecidableEq (W i)]
    {n z ε T R} (p : OPlan W n z ε T R) (x y : Labels W) :
    (if y = x then 1 else 0) =
      (∑ b, ∑ s, ∑ t, mat (p.bin b) s t x y) + ∑ e, bad (p.err e) x y := by
  apply Matrix.ext
  intro a d
  simp only [Matrix.add_apply,Matrix.sum_apply]
  refine Eq.trans ?_ ((p.identity (pi x) (pi y)
    (pi (W := fun i => Fin (p.u i)) a) (pi (W := fun i => Fin (p.u i)) d)).trans ?_)
  · simp only [Fintype.prod_bool, pi, ite_mul, one_mul, zero_mul, ← ite_and]
    rw [apply_ite (fun m : Matrix (Space p.u) (Space p.u) ℚ => m a d)]
    rw [Matrix.one_apply, Matrix.zero_apply, ← ite_and]
    simp only [eq_comm (a := y), Prod.ext_iff]
    congr 1
    apply propext
    tauto
  · simp only [Fintype.prod_bool]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => mul_comm ..)
      (Finset.sum_congr rfl fun _ _ => mul_comm ..)

abbrev space (n) := Box.model (Fin n)

variable (C : Ac.{0}) [Tensor C]

abbrev basis (u : Bool → ℕ) : Box.Model (Space u) :=
  (space (u false)).prod (space (u true))

abbrev obj (n : ℕ) := (space n).box.obj C

lemma card (n : ℕ) : Nat.card (space n).box.Ix = n :=
  (Nat.card_congr (space n).index).trans (Nat.card_fin ..)

lemma rank (k : Kit C) (n) : k.rank (obj C n) = n := by
  rw [obj,k.rank_box,card]

abbrev bath (u : Bool → ℕ) := obj C (u false) ⊗ₒ obj C (u true)

variable [QLinear C]

abbrev arr {n m} (M : Matrix (Fin m) (Fin n) ℚ) :=
  (space n).mat C (space m) M

lemma arr_mul {n m k} (M : Matrix (Fin k) (Fin m) ℚ) (N : Matrix (Fin m) (Fin n) ℚ) :
    arr C (M*N) = arr C N ≫ₐ arr C M := by
  unfold arr Box.Model.mat
  rw [← Box.mat_mul,Matrix.submatrix_mul_equiv]

def op (u) : Matrix (Space u) (Space u) ℚ →+ Mor (bath C u) (bath C u) :=
  .mk' ((basis u).mat C (basis u)) fun M N =>
    Box.mat_add C _ _ (M.submatrix _ _) (N.submatrix _ _)

lemma op_id (u) : op C u 1 = aid _ := by
  classical
  change (basis u).mat C _ 1 = _
  rw [Box.Model.mat,Matrix.submatrix_one_equiv,Box.mat_id]

lemma op_kr (M N) :
    op C u (Matrix.kronecker (α := ℚ) M N) = arr C M ⊗ₐ arr C N :=
  let A := space (u false)
  let B := space (u true)
  Box.mat_kronecker C A.box B.box A.box B.box (M.submatrix A.index A.index)
    (N.submatrix B.index B.index)

abbrev first (b : Bin W u) (x : Labels W) : Mor (bath C u) (bath C b.m) :=
  ∑ᶠ s, arr C (b.first false s x.1) ⊗ₐ arr C (b.first true s x.2)

abbrev second (b : Bin W u) (x : Labels W) : Mor (bath C b.m) (bath C u) :=
  ∑ᶠ t, arr C (b.second false t x.1) ⊗ₐ arr C (b.second true t x.2)

abbrev both (b : Bin W u) (x y : Labels W) :=
  first C b (if b.rev then y else x) ≫ₐ second C b (if b.rev then x else y)

lemma both_eq (b : Bin W u) (x y : Labels W) :
    ∑ s, ∑ t, op C u (mat b s t x y) = both C b x y := by
  simp only [mat,op_kr,Bin.comp,arr_mul,tMap_seq]
  rw [both,first,second,Mor.finsum_seq]
  simp only [Mor.seq_finsum]
  simp only [finsum_eq_sum_of_fintype]
  split_ifs <;> rfl

abbrev err [∀ i, DecidableEq (W i)]
    {n z ε T R} (p : OPlan W n z ε T R) (x y : Labels W) :=
  ∑ᶠ e, op C p.u (bad (p.err e) x y)

lemma identity [∀ i, DecidableEq (W i)]
    {n z ε T R} (p : OPlan W n z ε T R) (x y : Labels W) :
    (if y = x then aid _ else 0) =
      (∑ᶠ b, both C (p.bin b) x y) + err C p x y := by
  have k := congrArg (op C p.u) (matrix_identity p x y)
  rw [apply_ite (op C p.u), op_id, map_zero, map_add] at k
  simp only [map_sum,both_eq] at k
  simpa only [err,finsum_eq_sum_of_fintype] using k

variable {C} (k : Kit C)

lemma through_bad (e : Error W u) {loss : ℝ} (h : e.Small loss) (hu : ∀ i, 0 < u i)
    (x y : Labels W) :
    Through k (op C u (bad e x y)) (k.rank (bath C u) * exp (-loss)) := by
  obtain ⟨i,r,hr,le,f⟩ := h
  have cut (j l : W i) : Through k (arr C (e.comp i j l))
      (k.rank (obj C (u i)) * exp (-loss)) := by
    obtain ⟨A,B,h⟩ := f j l
    rw [h,arr_mul]
    refine (through_middle ..).mono ?_
    change k.rank (obj C r) ≤ _
    rw [rank,rank]
    simpa only [sub_eq_add_neg,exp_add, exp_log (Nat.cast_pos.mpr hr),
      exp_log (Nat.cast_pos.mpr (hu i))] using exp_le_exp.mpr le
  rw [bad,op_kr,show k.rank (bath C u) = _ from k.rank_tensor ..]
  cases i
  · rw [mul_right_comm]
    exact (cut ..).tensor (through_src ..)
  · rw [mul_assoc]
    exact (through_src ..).tensor (cut ..)

lemma through_err [∀ i, DecidableEq (W i)]
    {n z ε T R} (p : OPlan W n z ε (T+1) R) (x y : Labels W) :
    Through k (err C p x y) (k.rank (bath C p.u) * exp (-T*n)) := by
  refine (Through.finsum fun e => through_bad k _ (p.small e) p.u_pos x y).mono ?_
  rw [Nat.card_fin,mul_left_comm]
  refine mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right p.errors_le (exp_nonneg _)).trans ?_) (k.rank_nonneg _)
  rw [← exp_add, exp_le_exp]
  exact le_of_eq (by ring)

end Overt

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
