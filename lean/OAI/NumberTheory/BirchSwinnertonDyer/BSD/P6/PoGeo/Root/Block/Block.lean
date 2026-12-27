module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.U
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# Padding blocks, algebraic reductions of volume forms

The two blocks are
* `one`: nonvanishing of one variable
* `det`: nonvanishing of the two-by-two determinant, in split quadric coordinates

Reduce modulo images of partial derivatives by the Euler trick and
Griffiths relations.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Root.Block

open MvPolynomial
open U (diff inv Reg)

noncomputable section

@[expose] public def one (K : Type) [Field K] : Poly (Fin 1) K := Poly.of (X 0)

@[expose] public def det (K : Type) [Field K] : Poly (Fin 4) K :=
  Poly.of (X 0 * X 1 + X 2 * X 3)

variable {K : Type} [Field K] {d : ℕ}
variable {σ : Poly (Fin d) K}

private def euler (σ : Poly (Fin d) K) : Derivation K (Reg σ) (Reg σ) :=
  ∑ i, U.x σ i • diff σ i

private def Weight (w : ℤ) (y : Reg σ) := euler σ y = w * y

private lemma euler_apply (y : Reg σ) :
    euler σ y = ∑ i, U.x σ i * diff σ i y := by
  unfold euler
  induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

variable {w w' : ℤ} {y y' : Reg σ}

private lemma Weight.x (i) : Weight 1 (U.x σ i) := by
  simp [Weight, euler_apply, mul_ite]

private lemma Weight.add (h : Weight w y) (h' : Weight w y') : Weight w (y+y') := by
  rw [Weight, map_add, h, h', mul_add]

private lemma Weight.mul (h : Weight w y) (h' : Weight w' y') : Weight (w+w') (y*y') := by
  rw [Weight, Derivation.leibniz, h, h', Int.cast_add, smul_eq_mul, smul_eq_mul]
  ring

private lemma Weight.pow (h : Weight w y) (n : ℕ) : Weight (w*n) (y^n) := by
  induction n with
  | zero => simp [Weight]
  | succ n ih =>
    rw [Nat.cast_succ, mul_add, mul_one, pow_succ]
    exact ih.mul h

private lemma Weight.inv (h : Weight w (U.den σ)) : Weight (-w) (inv σ) := by
  have := congrArg (euler σ) (U.den_inv σ)
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, h, Derivation.map_one_eq_zero,
    add_eq_zero_iff_eq_neg] at this
  apply (U.isUnit_den σ).mul_left_cancel
  rw [this, Int.cast_neg]
  ring

variable [CharZero K]

private lemma Weight.mem (M : Submodule K (Reg σ))
    (ex : ∀ i z, diff σ i z ∈ M)
    (h : Weight w y) (hne : w+d ≠ 0) : y ∈ M := by
  have : ∑ i, (U.x σ i * diff σ i y + y) ∈ M :=
    M.sum_mem fun i _ => by
      simpa [Derivation.leibniz] using ex i (U.x σ i * y)
  rw [Finset.sum_add_distrib, ← euler_apply, h, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← add_mul] at this
  apply (M.smul_mem_iff (Int.cast_ne_zero (α:=K) |>.mpr hne)).mp
  rwa [Algebra.smul_def, map_intCast, Int.cast_add, Int.cast_natCast]

private lemma Weight.pos_mem (M : Submodule K (Reg σ))
    (ex : ∀ i z, diff σ i z ∈ M)
    (h : Weight w y) (hpos : 0 < w+d)
    (P : MvPolynomial (Fin d) K) : U.eval σ P * y ∈ M := by
  induction P using MvPolynomial.induction_on generalizing w y with
  | C =>
    rw [U.eval_C, ← Algebra.smul_def]
    exact M.smul_mem _ (h.mem M ex hpos.ne')
  | add _ _ a b =>
    rw [map_add, add_mul]
    exact M.add_mem (a h hpos) (b h hpos)
  | mul_X _ i ih =>
    rw [map_mul, mul_assoc, U.eval_X]
    exact ih ((Weight.x i).mul h) (by omega)

omit [CharZero K] in
public lemma degree_one : (one K).degree ≤ 1 := by simp [one, Poly.degree]

omit [CharZero K] in
private lemma den_one : U.den (one K) = U.x (one K) 0 := by rw [U.den, show (one K).val = X 0 by simp [one], U.eval_X]

public lemma one_top
    (M : Submodule K (Reg (one K)))
    (ex : ∀ i z, diff (one K) i z ∈ M)
    (gen : inv (one K) ∈ M) :
    M = ⊤ := by
  have hi : Weight (-1) (inv (one K)) := Weight.inv (by rw [den_one]; exact Weight.x _)
  refine top_unique fun y hy => ?_
  clear hy
  obtain ⟨n,P,rfl⟩ := U.fraction _ y
  induction n generalizing P with
  | zero => exact (hi.pow 0).pos_mem M ex (by decide) P
  | succ n ih =>
    induction P using MvPolynomial.induction_on with
    | C =>
      rw [U.eval_C, ← Algebra.smul_def]
      apply M.smul_mem
      by_cases e : n = 0
      · simpa [e]
      exact (hi.pow _).mem M ex (by omega)
    | add _ _ a b => rw [map_add, add_mul]; exact M.add_mem a b
    | mul_X _ i =>
      have : i = 0 := Subsingleton.elim ..
      subst i
      rw [map_mul, U.eval_X, mul_assoc, ← den_one, pow_succ', ← mul_assoc (U.den _),
        U.den_inv, one_mul]
      exact ih _

omit [CharZero K] in
private lemma griffiths (i : Fin d) (P : MvPolynomial (Fin d) K) (n : ℕ) :
    ((n+1:ℕ) : K) • (U.eval σ P * diff σ i (U.den σ) * inv σ ^ (n+2)) =
      U.eval σ (pderiv i P) * inv σ ^ (n+1) -
        diff σ i (U.eval σ P * inv σ ^ (n+1)) := by
  rw [Derivation.leibniz, Derivation.leibniz_pow, Nat.add_sub_cancel, U.diff_inv, U.diff_eval,
    Nat.cast_smul_eq_nsmul]
  simp only [smul_eq_mul, nsmul_eq_mul]
  ring

section
omit [CharZero K]

public lemma degree_det : (det K).degree ≤ 2 := by
  rw [Poly.degree, det, Poly.val_of]
  apply (totalDegree_add ..).trans
  rw [max_le_iff]
  constructor <;> exact (totalDegree_mul ..).trans (by simp)

public lemma den_det : U.den (det K) =
    U.x (det K) 0 * U.x (det K) 1 + U.x (det K) 2 * U.x (det K) 3 := by
  have : (det K).val = X 0 * X 1 + X 2 * X 3 := Poly.val_of _
  simp [U.den, this]

private lemma inv_weight : Weight (-2) (inv (det K)) := by
  apply Weight.inv
  rw [den_det]
  change Weight (1+1) _
  exact Weight.add ((Weight.x _).mul (Weight.x _)) ((Weight.x _).mul (Weight.x _))

private lemma det_diff (j : Fin 4) :
    ∃ i, diff (det K) i (U.den (det K)) = U.x (det K) j := by
  rw [den_det]
  fin_cases j
  · exact ⟨1, by simp [Derivation.leibniz]⟩
  · exact ⟨0, by simp [Derivation.leibniz]⟩
  · exact ⟨3, by simp [Derivation.leibniz]⟩
  · exact ⟨2, by simp [Derivation.leibniz]⟩
end

public lemma det_inv_mem (M : Submodule K (Reg (det K)))
    (ex : ∀ i z, diff (det K) i z ∈ M) :
    inv (det K) ∈ M :=
  inv_weight.mem M ex (by decide)

public lemma det_top (M : Submodule K (Reg (det K)))
    (ex : ∀ i z, diff (det K) i z ∈ M)
    (gen : inv (det K) ^ 2 ∈ M) :
    M = ⊤ := by
  refine top_unique fun y hy => ?_
  clear hy
  obtain ⟨n,P,rfl⟩ := U.fraction _ y
  induction n generalizing P with
  | zero => exact (inv_weight.pow 0).pos_mem M ex (by decide) P
  | succ n ih =>
    cases n with
    | zero => exact (inv_weight.pow 1).pos_mem M ex (by decide) P
    | succ n =>
      induction P using MvPolynomial.induction_on with
      | C =>
        rw [U.eval_C, ← Algebra.smul_def]
        apply M.smul_mem
        by_cases e : n = 0
        · simpa [e]
        exact (inv_weight.pow _).mem M ex (by omega)
      | add _ _ a b => rw [map_add, add_mul]; exact M.add_mem a b
      | mul_X P j =>
        obtain ⟨i,hi⟩ := det_diff (K:=K) j
        have h : ((n+1:ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [map_mul, U.eval_X, ← hi, ← M.smul_mem_iff h, griffiths]
        exact M.sub_mem (ih _) (ex ..)

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Root.Block
