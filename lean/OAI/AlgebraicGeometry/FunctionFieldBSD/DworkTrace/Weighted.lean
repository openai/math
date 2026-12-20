module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.DworkTrace.Poly
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LeadingCoefficient.DetSquare
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LFunctions.Det

/-!
# Weighted determinant bounds and adjugate
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Index

open Polynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma det_bound (A : Matrix ι ι ℚ_[p][X]) (w t : ι → ℤ)
    (h : ∀ i j, Bound (w j + t j - t i) (A i j)) :
    Bound (∑ j, w j) A.det := by
  rw [Matrix.det_apply]
  refine Bound.sum fun σ _ => ?_
  have c := Bound.prod (s:=Finset.univ) (fun j _ => h (σ j) j)
  rw [Finset.sum_sub_distrib,Equiv.sum_comp σ t,Finset.sum_add_distrib, add_sub_cancel_right] at c
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e
  · simpa [e]
  · simpa [e] using c.neg

lemma char_bound (A : Matrix ι ι ℚ_[p]) (w t : ι → ℤ)
    (w0 : ∀ j, w j ≤ 0)
    (h : ∀ i j, Prec (w j + t j - t i + 1) (A i j)) :
    Bound (∑ j, w j) A.charpolyRev := by
  refine det_bound _ w t fun i j => ?_
  rw [Matrix.sub_apply,Matrix.one_apply,Matrix.smul_apply,Matrix.map_apply,smul_eq_mul]
  refine Bound.sub ?_ ((Bound.var.mul (Bound.const (h i j))).weaken (by omega))
  split
  · subst i; exact Bound.one.weaken (by have := w0 j; omega)
  · exact Bound.zero

private lemma det_prec (A : Matrix ι ι ℤ_[p]) (w t : ι → ℤ)
    (h : ∀ i j, Prec (w j + t j - t i) (A i j : ℚ_[p])) :
    Prec (∑ j, w j) (A.det : ℚ_[p]) := by
  let f := C.comp (PadicInt.Coe.ringHom (p:=p))
  have c := det_bound (f.mapMatrix A) w t (fun i j => Bound.const (h i j))
  rw [← f.map_det] at c
  replace c := c 0
  change Prec (∑ j, w j) (PadicInt.Coe.ringHom A.det)
  simpa [f] using c

lemma weighted_inv (A : Matrix ι ι ℤ_[p]) (w t : ι → ℤ)
    {n : ℕ} {r : ℤ} (r0 : 0 ≤ r)
    (h : ∀ i j, Prec (w j + t j - t i) (A i j : ℚ_[p]))
    (cap : ∀ i j, w j + t j - t i ≤ r)
    (nz : A.det ≠ 0)
    (le : (A.det.valuation : ℤ) ≤ (∑ j, w j) - r + n) :
    InvCost A n := by
  have adj i j : Prec ((∑ j, w j) - r) (A.adjugate i j : ℚ_[p]) := by
    let w' l := w l - if l=i then r else 0
    have : (∑ l, w' l) = (∑ l, w l) - r := by simp [w', Finset.sum_sub_distrib]
    rw [← this, Matrix.adjugate_apply]
    refine det_prec _ w' t fun k l => ?_
    by_cases e : k=j
    · subst k
      rw [Matrix.updateRow_self, Pi.single_apply]
      split
      · subst l
        rw [PadicInt.coe_one]
        exact Prec.one.weaken (by simp [w']; have := cap j i; omega)
      · rw [PadicInt.coe_zero]; exact Prec.zero
    · rw [Matrix.updateRow_ne e]
      exact (h k l).weaken (by unfold w'; split <;> omega)
  have dvd i j : A.det ∣ (p:ℤ_[p])^n * A.adjugate i j := by
    refine (pow_associated nz).symm.dvd.trans ((Prec.coe_dvd ..).mp ?_)
    rw [PadicInt.coe_mul,PadicInt.coe_pow,PadicInt.coe_natCast]
    exact ((Prec.prime.pow n).mul (adj i j)).weaken (by omega)
  choose b hb using dvd
  let B := Matrix.of b
  have eq : A.det • B = (p^n : ℕ) • A.adjugate := by
    rw [← Nat.cast_smul_eq_nsmul ℤ_[p],Nat.cast_pow]
    exact Matrix.ext fun i j => (hb i j).symm
  refine ⟨B,smul_right_injective _ nz ?_,smul_right_injective _ nz ?_⟩
  all_goals dsimp only
  · rw [← mul_smul_comm,eq,mul_smul_comm,Matrix.mul_adjugate,smul_comm]
  · rw [← smul_mul_assoc,eq,smul_mul_assoc,Matrix.adjugate_mul,smul_comm]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Index
