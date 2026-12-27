module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Rank


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Hankel

open Matrix

def block (f : ℕ → ℂ) (a b : ℕ) : Matrix (Fin b) (Fin b) ℂ :=
  of fun i j => f (a + (i.val + j.val))

section
variable {d : ℕ} (m l : Fin d → ℂ)

def seq (n : ℕ) : ℂ := ∑ i, m i * l i ^ n

private def v (b : ℕ) : Matrix (Fin d) (Fin b) ℂ :=
  of fun i j => l i ^ j.val
private def D (a : ℕ) := diagonal (fun i => m i * l i ^ a)

private theorem factor (a b : ℕ) :
    block (seq m l) a b = (v l b)ᵀ * D m l a * v l b := by
  ext i j : 2
  rw [block, of_apply, seq, mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [D,mul_diagonal,v,transpose_apply,of_apply,of_apply,pow_add,pow_add]
  ring

private theorem det_v (hl : Function.Injective l) : (v l d).det ≠ 0 :=
  det_vandermonde_ne_zero_iff.mpr hl

theorem det_ne (hl : Function.Injective l) (a : ℕ) (hm : ∀ i, m i * l i ^ a ≠ 0) :
    (block (seq m l) a d).det ≠ 0 := by
  rw [factor, det_mul, det_mul, det_transpose, D, det_diagonal]
  exact mul_ne_zero (mul_ne_zero (det_v _ hl) (Finset.prod_ne_zero_iff.mpr fun i _ => hm i)) (det_v _ hl)

theorem det_zero (a b : ℕ) (h : d < b) : (block (seq m l) a b).det = 0 := by
  by_contra hn
  have h₁ := Matrix.rank_of_isUnit _
    ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn))
  rw [factor] at h₁
  apply h.not_ge
  simpa using h₁.symm.le.trans ((rank_mul_le_right _ _).trans (rank_le_card_height _))

private def C := (v l d)⁻¹ * diagonal l * v l d

private theorem step (hl : Function.Injective l) (a : ℕ) :
    block (seq m l) a d * C l = block (seq m l) (a+1) d := by
  have id : D m l a * diagonal l = D m l (a+1) := by
    rw [D,D,diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun i => by rw [pow_succ,mul_assoc])
  rw [factor, C, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ (v l d),
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (det_v _ hl)), Matrix.mul_one,
    Matrix.mul_assoc _ (D m l a), id, factor]

private theorem iter (hl : Function.Injective l) (a j : ℕ) :
    block (seq m l) a d * C l ^ j = block (seq m l) (a+j) d := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, ← Matrix.mul_assoc, ih, step m l hl, add_assoc]

def move (a j : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ) :=
  let c := A⁻¹ * B
  A * c ^ j * (c ^ a)⁻¹

theorem move_eq (hl : Function.Injective l) (hm : ∀ i, m i ≠ 0) (hz : ∀ i, l i ≠ 0) (a j : ℕ) :
    move a j (block (seq m l) a d) (block (seq m l) (a+1) d) = block (seq m l) j d := by
  have hn b := det_ne m l hl b (fun i => mul_ne_zero (hm i) (pow_ne_zero _ (hz i)))
  have hj : IsUnit (C l ^ a).det := by
    have h := hn (j+a)
    rw [← iter m l hl, det_mul] at h
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul h)
  simp only [move]
  rw [← step m l hl, ← Matrix.mul_assoc _ _ (C l),
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hn a)), Matrix.one_mul, iter m l hl,
    add_comm, ← iter m l hl, Matrix.mul_assoc, mul_nonsing_inv _ hj, Matrix.mul_one]

end

section
variable {ι : Type} (s : Finset ι) (m l : ι → ℂ)

def values (f : ι → ℂ) (i : Fin s.card) : ℂ := f (s.equivFin.symm i)

theorem values_ne {f : ι → ℂ} (h : ∀ i ∈ s, f i ≠ 0) (i : Fin s.card) : values s f i ≠ 0 :=
  h _ (s.equivFin.symm i).property

theorem values_injective {f : ι → ℂ} (h : Set.InjOn f s) : Function.Injective (values s f) :=
  fun i r e => s.equivFin.symm.injective (Subtype.ext
    (h (s.equivFin.symm i).property (s.equivFin.symm r).property e))

theorem seq_values (n : ℕ) :
    seq (values s m) (values s l) n = ∑ a ∈ s, m a * l a ^ n := by
  rw [← Finset.sum_attach, Finset.attach_eq_univ]
  exact s.equivFin.symm.sum_comp (fun a => m a * l a ^ n)

theorem moment_det_ne_zero (hm : ∀ i ∈ s, m i ≠ 0) (hl : Set.InjOn l s) :
    (Matrix.of fun i j : Fin s.card => ∑ a ∈ s, m a * l a ^ (i.val+j.val)).det ≠ 0 := by
  simpa only [block,zero_add,seq_values] using
    det_ne (values s m) _ (values_injective s hl) 0 (by simpa using values_ne s hm)

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Hankel
