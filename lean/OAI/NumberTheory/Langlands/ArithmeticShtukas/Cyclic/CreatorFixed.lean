module

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Trace
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Slots

/-!
# Transformation of the creator

Exterior volume transforms by determinant in each high block; low leg
contractions and high determinants give a general formula.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

open Equiv
open scoped Matrix

variable {n : ℕ} {E R : Type} [CommRing R] (d : Lists n E)

section

variable (M : d.Leg → Sq n R) (V : d.Block → Sq n R)
variable (x : Colors d)

private def lo (i : d.Out) (j : Fin n) : R :=
  M (out d i) (x (out d i)) j * M (back d i) (x (back d i)) j

private def hi (b : d.Block) (τ : Perm (Fin n)) : R :=
  (∏ j, V b (x (high d b j)) (τ j)) * (Perm.sign τ : ℤ)

private lemma factor_at [NeZero n]
    (h : ∀ b j, M (high d b j) = V b)
    (c : Choices d) :
    slots[d] M (home d x) (home d (colors d c)) * (parity d c : ℤ) =
      (∏ i, lo d M x i (c.1 i)) * ∏ b, hi d V x b (c.2 b) := by
  rw [slots_apply, prod_legs]
  simp only [colors_out, colors_back, colors_high, h, parity, lo, hi]
  rw [mul_assoc]
  simp [Finset.prod_mul_distrib]

private lemma hi_sum (b : d.Block) :
    ∑ τ, hi d V x b τ = ((V b).submatrix (fun j => x (high d b j)) id).det := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  exact mul_comm _ _

private lemma hi_scale (b : d.Block) :
    ∑ τ, hi d V x b τ = (∑ τ, hi d (R := R) 1 x b τ) * (V b).det := by
  rw [hi_sum, hi_sum, ← Matrix.det_mul]
  have h : (V b).submatrix (fun j => x (high d b j)) id =
      (1 : Sq n R).submatrix (fun j => x (high d b j)) id * V b := by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply]
  rw [h]
  rfl

private lemma formula [NeZero n]
    (hl : ∀ i, M (out d i) * (M (back d i))ᵀ = 1)
    (hh : ∀ b j, M (high d b j) = V b) (j) :
    (slots[d] M * creator d R) (home d x) j =
      (∏ i, (1 : Sq n R) (x (out d i)) (x (back d i))) *
      ∏ b, ∑ τ, hi d V x b τ := by
  have h (i) : (1 : Sq n R) (x (out d i)) (x (back d i)) =
      ∑ k, lo d M x i k := by rw [← hl i]; rfl
  rw [mul_creator]
  simp only [factor_at d M V x hh, h, Fintype.prod_sum]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  simp only [Finset.mul_sum]

end

public lemma creator_transform [NeZero n]
    (M : d.Leg → Sq n R) (V : d.Block → Sq n R)
    (hl : ∀ i, M (out d i) * (M (back d i))ᵀ = 1)
    (hh : ∀ b j, M (high d b j) = V b) :
    slots[d] M * creator d R = (∏ b, (V b).det) • creator d R := by
  ext i j
  obtain ⟨x, rfl⟩ := (home d).surjective i
  have one := formula (R := R) d 1 1 x (fun _ => by simp) (fun _ _ => rfl) j
  rw [slots_one, Matrix.one_mul] at one
  rw [formula d M V x hl hh, Matrix.smul_apply, smul_eq_mul, one]
  simp only [hi_scale d V, Finset.prod_mul_distrib]
  rw [← mul_assoc, mul_comm]

/-- Dual pairing for low legs. -/
private lemma leg_dual (u : InvMat n R) (b : Bool) :
    leg b u * (leg (!b) u)ᵀ = 1 := by
  rw [leg_not, Matrix.transpose_transpose, ← leg_mul, mul_inv_cancel, leg_one]

private lemma rev_blocks : (d.blocks.map Letter.rev).Perm d.blocks := by
  classical
  refine List.perm_iff_count.mpr (fun a => ?_)
  have h := List.count_map_of_injective d.blocks Letter.rev Letter.rev_injective a.rev
  rw [Letter.rev_rev] at h
  rw [h, d.count_blocks, d.count_blocks]

public lemma prod_blocks_rev (f : Letter E → R) :
    ∏ b : d.Block, f ((d.blocks.get b).rev) = ∏ b : d.Block, f (d.blocks.get b) := by
  have h := ((rev_blocks d).map f).prod_eq
  rw [← List.ofFn_get d.blocks] at h
  simp only [List.map_ofFn, List.prod_ofFn] at h
  exact h

private lemma balanced (f : Letter E → R) (hf : ∀ a, f a * f a.rev = 1) :
    ∏ b : d.Block, f (d.blocks.get b) = 1 := by
  let u (a : Letter E) := if a.down then f a else 1
  let v (a : Letter E) := if a.down then 1 else f a
  have e (a) : f a = u a * v a := by cases h : a.down <;> simp [u, v, h]
  have k (a) : u a * v a.rev = 1 := by cases h : a.down <;> simp [u, v, h, hf]
  simp only [e, Finset.prod_mul_distrib]
  rw [← prod_blocks_rev d v, ← Finset.prod_mul_distrib]
  simp [k]

variable [NeZero n]

public lemma creator_fixed (g : D n E R) (M : d.Leg → Sq n R)
    (hl : ∀ i, M (out d i) * (M (back d i))ᵀ = 1)
    (hh : ∀ i, M (.inr i) = leg (d.highLetter i).down (g (d.highLetter i).factor)) :
    slots[d] M * creator d R = creator d R := by
  let f (a : Letter E) := leg a.down (g a.factor)
  have hf (a) : (f a).det * (f a.rev).det = 1 := by
    rw [← Matrix.det_transpose (f a.rev), ← Matrix.det_mul]
    simp only [f, Letter.rev_factor, Letter.rev_down, leg_dual, Matrix.det_one]
  let V (b : d.Block) := f (d.blocks.get b)
  have hv : ∏ b, (V b).det = 1 := balanced d (fun a => (f a).det) hf
  have hm (b j) : M (high d b j) = V b := by rw [high, hh, Lists.highLetter_pos]
  rw [creator_transform d M V hl hm, hv, one_smul]

public lemma intertwines_creator : Intertwines (creator d R) := by
  intro g
  rw [rho_nil, Matrix.mul_one, rho_slots]
  refine creator_fixed d g _ (fun i => ?_) (fun _ => rfl)
  rw [letter_out, letter_back]
  exact leg_dual _ _

/-! ### Linearization on a single block (lem:derivative) -/

open Polynomial

private lemma coeff_prod_one {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → R[X]) :
    (∏ i, f i).coeff 1 =
      ∑ i, (∏ j ∈ Finset.univ.erase i, (f j).coeff 0) * (f i).coeff 1 := by
  have h (p : R[X]) : p.coeff 1 = constantCoeff (derivative p) := by
    simp [coeff_derivative]
  simp only [h, derivative_prod_finset, map_sum, map_mul, map_prod]
  rfl

variable (b : d.Block)

private def blockSlots (M : Sq n R) (l : d.Leg) : Sq n R :=
  if ∃ j, high d b j = l then M else 1

private lemma block_transform (M : Sq n R) :
    slots[d] (blockSlots d b M) * creator d R = M.det • creator d R := by
  let V := fun b' => if b = b' then M else 1
  have hv : (∏ b', (V b').det) = M.det := by simp [V, apply_ite Matrix.det]
  rw [← hv]
  apply creator_transform
  · intro; simp [blockSlots, high, out, back]
  · intro b' j
    simp [blockSlots, V]

private def deform (M : Sq n R) : Sq n R[X] := 1 + (X : R[X]) • M.map C

private lemma linear_part (M : Sq n R) (i k) :
    (slots[d] (blockSlots d b (deform M)) i k).coeff 1 =
      ∑ j, slots[d] (fun l => if l = high d b j then M else 1) i k := by
  obtain ⟨x, rfl⟩ := (home d).surjective i
  obtain ⟨y, rfl⟩ := (home d).surjective k
  simp only [slots_apply]
  let f (l) := blockSlots d b (deform M) l (x l) (y l)
  have h0 (l) : (f l).coeff 0 = (1 : Sq n R) (x l) (y l) := by
    by_cases h : x l = y l <;> unfold f blockSlots <;>
      split <;> simp [deform, Matrix.one_apply, h]
  have h1 (j) : (f (high d b j)).coeff 1 = M (x (high d b j)) (y (high d b j)) := by
    have mem : ∃ j', high d b j' = high d b j := ⟨_, rfl⟩
    unfold f
    rw [blockSlots, ite_eq_left mem]
    simp [deform, Matrix.one_apply, apply_ite (fun p : R[X] => p.coeff 1), coeff_one]
  change (∏ l, f l).coeff 1 = _
  rw [coeff_prod_one]
  symm
  apply Fintype.sum_of_injective (high d b) (fun _ _ h => ((high_eq ..).mp h).2)
  · intro l hl
    change ¬ ∃ j, high d b j = l at hl
    have t : (f l).coeff 1 = 0 := by
      unfold f
      rw [blockSlots, ite_eq_right hl, Matrix.one_apply]
      split <;> simp [coeff_one]
    rw [t, mul_zero]
  · intro j
    rw [h1, ← Finset.prod_erase_mul _ _ (Finset.mem_univ (high d b j)), ite_eq_left rfl]
    congr 1
    exact Finset.prod_congr rfl (fun l hl => by rw [h0, ite_eq_right (Finset.mem_erase.mp hl).1])

/-- Sum of single-slot applications in a high block. -/
public lemma creator_trace (M : Sq n R) :
    (∑ j, slots[d] (fun l => if l = high d b j then M else 1)) * creator d R =
      M.trace • creator d R := by
  ext i j
  have h := block_transform d b (deform M)
  rw [← map_creator d C] at h
  have e := Matrix.ext_iff.mpr h i j
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at e
  apply_fun (fun p => p.coeff 1) at e
  have tr : (deform M).det.coeff 1 = M.trace := Matrix.coeff_det_one_add_X_smul_one M
  simpa only [finsetSum_coeff, Matrix.map_apply, coeff_mul_C, linear_part, tr,
    Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using e

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
