module

public import OAI.RingTheory.Frobenius.Jacobian
public import OAI.RingTheory.LogValuation.Differential
public import OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame.Denominators
import Mathlib.Algebra.BigOperators.WithTop

/-!
# Cartier coefficients and Jacobian determinants

Bounds on partial derivatives give denominators and valuation bounds for
Cartier coefficients. Each derivative lowers the total degree of the
p-monomials in the expansion, so at most `card ι * (p - 1)` derivatives
suffice to recover a coefficient.

The change in logarithmic volume of a p-basis is additive under composition
by the Jacobian chain rule. A bound on the possible increase in volume
controls the loss of orthogonality of its Cartier expansion. In particular,
a p-basis maximizes logarithmic volume exactly when it is orthogonal.
-/

open OAI.RingTheory OAI.RingTheory.Frobenius

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame

open Finset Function

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharP K p]
  {k : Type*} [Field k] [Algebra k K] {A : Subalgebra k K}
  {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {x y z : ι → K}

/-! ## Jacobian determinant with arbitrary reference derivations -/

variable {D : ι → AbsoluteDerivation (RingHom.id K)}

/-- The `i`th row consists of derivatives of `x i`. -/
def jacobianDet (D : ι → AbsoluteDerivation (RingHom.id K)) (x : ι → K) : K :=
  (Matrix.of fun i j ↦ D j (x i)).det

lemma jacobianDet_chain (hx : IsPBasis p x) (y) :
    jacobianDet D y = (hx.jacobian y).det * jacobianDet D x := by
  rw [jacobianDet, jacobianDet, ← Matrix.det_mul]
  exact congrArg Matrix.det (Matrix.ext fun i j ↦ hx.absoluteDerivation_eq_sum (D j) (y i))

lemma isPBasis_of_jacobianDet_ne_zero (hx : IsPBasis p x) (h : jacobianDet D y ≠ 0) : IsPBasis p y := by
  rw [jacobianDet_chain hx] at h
  exact (hx.isPBasis_iff _).mpr (isUnit_iff_ne_zero.mpr (mul_ne_zero_iff.mp h).1)

lemma jacobianDet_mem (my : ∀ i, y i ∈ A) (mD : ∀ i ⦃f⦄, f ∈ A → D i f ∈ A) :
    jacobianDet D y ∈ A := by
  rw [jacobianDet, Matrix.det_apply']
  exact sum_mem fun _ _ ↦ mul_mem (intCast_mem _ _) (prod_mem fun _ _ ↦ mD _ (my _))

lemma jacobianDet_partialDerivative (hx : IsPBasis p x) (y) :
    jacobianDet hx.partialDerivative y = (hx.jacobian y).det := rfl

lemma det_jacobian_ne_zero (hx : IsPBasis p x) (hy : IsPBasis p y) :
    (hx.jacobian y).det ≠ 0 :=
  ((hx.isPBasis_iff _).mp hy).ne_zero

omit [DecidableEq ι] in
private lemma basis_ne_zero (hx : IsPBasis p x) (i : ι) : x i ≠ 0 := by
  intro h
  simpa [h] using hx.partialDerivative_self i

/-! ## Degree induction -/

private def HasDegreeBound (hx : IsPBasis p x) (f : K) (n : ℕ) : Prop :=
  ∀ e, hx.coeff f e ≠ 0 → ∑ i, (e i).val ≤ n

variable {hx : IsPBasis p x} {f : K} {n : ℕ}

omit [DecidableEq ι] [Fact p.Prime] [CharP K p] in
private lemma max_degree_bound (hx : IsPBasis p x) (f : K) :
    HasDegreeBound hx f (Fintype.card ι * (p - 1)) := by
  intro e _
  rw [← card_univ]
  exact sum_le_card_nsmul _ _ (p - 1) (fun i _ ↦ Nat.le_sub_one_of_lt (e i).isLt)

omit [DecidableEq ι] [Fact p.Prime] [CharP K p] in
private lemma degreeBound_pow_mul (hf : HasDegreeBound hx f n) (a : K) :
    HasDegreeBound hx (a ^ p * f) n := by
  intro e he
  rw [hx.coeff_pow_mul, Pi.smul_apply, smul_eq_mul] at he
  exact hf e (mul_ne_zero_iff.mp he).2

private lemma degreeBound_partialDerivative (hf : HasDegreeBound hx f (n + 1)) (i : ι) :
    HasDegreeBound hx (hx.partialDerivative i f) n := by
  intro e he
  rw [hx.coeff_partialDerivative] at he
  obtain ⟨hi, he⟩ := mul_ne_zero_iff.mp he
  apply Nat.le_of_lt_succ
  refine lt_of_lt_of_le ?_ (hf _ he)
  have : e i + 1 ≠ 0 := by rintro h; simp [h] at hi
  have hi' : (e i).val < ((e + Pi.single i 1 : ι → Fin p) i).val := by
    rw [Pi.add_apply, Pi.single_eq_same]
    have hn := Fin.val_ne_zero_iff.mpr this
    have hm := Fin.val_sub_one_of_ne_zero this
    rw [add_sub_cancel_right] at hm
    exact hm.trans_lt (Nat.sub_lt (Nat.pos_of_ne_zero hn) (by decide))
  refine sum_lt_sum ?_ ⟨i, mem_univ _, hi'⟩
  intro j _
  obtain rfl | h := eq_or_ne j i
  · exact hi'.le
  · rw [Pi.add_apply, Pi.single_eq_of_ne h, add_zero]

private lemma coeff_step (hf : HasDegreeBound hx f n) {e : ι → Fin p}
    (he : e ≠ 0) (hc : hx.coeff f e ≠ 0) :
    ∃ m i e', ∃ (u : ℤ),
      n = m + 1 ∧ HasDegreeBound hx (hx.partialDerivative i f) m ∧
      hx.coeff f e = u * hx.coeff (hx.partialDerivative i f) e' ∧
      pMonomial x e = x i * pMonomial x e' := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp he
  have hn : 0 < n := lt_of_lt_of_le
    (sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨i, mem_univ _, Nat.pos_of_ne_zero
      (Fin.val_ne_zero_iff.mpr hi)⟩) (hf _ hc)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨u, hu⟩ := exists_int_mul_fin_eq_one K hi
  refine ⟨m, i, e - Pi.single i 1, u, rfl, degreeBound_partialDerivative hf i, ?_, ?_⟩
  · rw [hx.coeff_partialDerivative, Pi.sub_apply, Pi.single_eq_same, sub_add_cancel, sub_add_cancel,
      ← mul_assoc, hu, one_mul]
  · calc
      _ = ((u : K) * (e i).val) * pMonomial x e := by rw [hu, one_mul]
      _ = x i * pMonomial x (e - Pi.single i 1) := by
        rw [mul_assoc, ← euler_pMonomial _ _ _ (hx.partialDerivative_x i),
          hx.partialDerivative_pMonomial,
          mul_left_comm (x i), ← mul_assoc, hu, one_mul]

omit [CharP K p] in
private lemma coeff_const (hx : IsPBasis p x) (f) :
    hx.coeff f 0 ^ p =
      f - ∑ e ∈ univ.erase 0, hx.coeff f e ^ p * pMonomial x e := by
  have h := hx.pSum_coeff f
  rw [pSum_eq, ← add_sum_erase _ _ (mem_univ 0), pMonomial_zero, mul_one] at h
  exact eq_sub_iff_add_eq.mpr h

/-! ## Algebraic estimate -/

variable {c d : K}

omit [Fact p.Prime] [CharP K p] [DecidableEq ι] in
private lemma pMonomial_mem (mx : ∀ i, x i ∈ A) (e : ι → Fin p) : pMonomial x e ∈ A := by
  rw [pMonomial_eq]
  exact prod_mem fun _ _ ↦ pow_mem (mx _) _

omit [DecidableEq ι] in
/-- The p-th power of a Cartier denominator clears all partial derivatives. -/
lemma IsDenominator.pow_mul_partialDerivative_mem (h : IsDenominator A hx d)
    (mx : ∀ i, x i ∈ A) (i) {f : K} (mf : f ∈ A) : d ^ p * hx.partialDerivative i f ∈ A := by
  classical
  rw [← hx.pSum_coeff f, pSum_eq, map_sum, mul_sum]
  apply sum_mem
  intro e _
  rw [AbsoluteDerivation.leibniz, AbsoluteDerivation.apply_pow_charP_eq_zero, zero_mul,
    add_zero, RingHom.id_apply, ← mul_assoc, ← mul_pow,
    hx.partialDerivative_pMonomial]
  exact mul_mem (pow_mem (h mf _) _) (mul_mem (natCast_mem _ _) (pMonomial_mem mx _))

omit [DecidableEq ι] in
private lemma coeff_pow_mem (mx : ∀ i, x i ∈ A) (md : d ∈ A)
    (mp : ∀ i ⦃g⦄, g ∈ A → d ^ p * hx.partialDerivative i g ∈ A)
    (hf : HasDegreeBound hx f n) (mf : f ∈ A) (e : ι → Fin p) :
    (d ^ n * hx.coeff f e) ^ p ∈ A := by
  classical
  induction n using Nat.strong_induction_on generalizing f e with
  | _ n ih =>
    have H (e) (he : e ≠ 0) : (d ^ n * hx.coeff f e) ^ p ∈ A := by
      by_cases hc : hx.coeff f e = 0
      · rw [hc, mul_zero]
        exact pow_mem (zero_mem _) _
      obtain ⟨m, i, e', u, rfl, hm, eq, -⟩ := coeff_step hf he hc
      have h := ih m (Nat.lt_succ_self _) (degreeBound_pow_mul hm d) (mp i mf) e'
      rw [hx.coeff_pow_mul, Pi.smul_apply, smul_eq_mul] at h
      rw [eq, mul_left_comm, pow_succ, mul_assoc (d ^ m), mul_pow]
      exact mul_mem (pow_mem (intCast_mem _ _) _) h
    by_cases he : e = 0
    · rw [he, mul_pow, coeff_const, mul_sub, mul_sum]
      refine sub_mem (mul_mem (pow_mem (pow_mem md _) _) mf) (sum_mem ?_)
      intro e he
      rw [← mul_assoc, ← mul_pow]
      exact mul_mem (H _ (mem_erase.mp he).1) (pMonomial_mem mx _)
    · exact H e he

omit [DecidableEq ι] in
lemma isDenominator_of_partialDerivative (mx : ∀ i, x i ∈ A) (md : d ∈ A)
    (mp : ∀ i ⦃f⦄, f ∈ A → d ^ p * hx.partialDerivative i f ∈ A)
    (cond : ∀ ⦃f⦄, f ^ p ∈ A → c * f ∈ A) :
    IsDenominator A hx (c * d ^ (Fintype.card ι * (p - 1))) := by
  intro f mf e
  rw [mul_assoc]
  exact cond (coeff_pow_mem mx md mp (max_degree_bound hx f) mf e)

/-- Clearing via a Jacobian determinant of derivations preserving the subalgebra,
and a conductor for purely inseparable roots in the field. -/
lemma isDenominator_of_jacobianDet (hx : IsPBasis p x) (mx : ∀ i, x i ∈ A)
    (mD : ∀ i ⦃f⦄, f ∈ A → D i f ∈ A)
    (cond : ∀ ⦃f⦄, f ^ p ∈ A → c * f ∈ A) :
    IsDenominator A hx (c * jacobianDet D x ^ (Fintype.card ι * (p - 1))) := by
  have mJ := jacobianDet_mem mx mD
  refine isDenominator_of_partialDerivative mx mJ ?_ cond
  intro i f mf
  have m : ∀ j, update x i f j ∈ A := by
    intro j
    obtain rfl | h := eq_or_ne j i
    · rw [update_self]; exact mf
    · rw [update_of_ne h]; exact mx _
  have h := jacobianDet_mem m mD
  rw [jacobianDet_chain hx, hx.det_jacobian_update, mul_comm] at h
  have hp : 1 ≤ p := Nat.pos_of_ne_zero (NeZero.ne p)
  have e : jacobianDet D x ^ (p - 1) * jacobianDet D x = jacobianDet D x ^ p := by
    rw [← pow_succ, Nat.sub_add_cancel hp]
  rw [← e, mul_assoc]
  exact mul_mem (pow_mem mJ _) h

/-- When changing from a p-basis that needs no denominators, a power of the
Jacobian determinant clears. -/
lemma IsDenominator.exists_pow_det_jacobian (h : IsDenominator A hx 1) (mx : ∀ i, x i ∈ A)
    (hy : IsPBasis p y) (my : ∀ i, y i ∈ A) :
    (hx.jacobian y).det ∈ A ∧ ∃ N : ℕ, IsDenominator A hy ((hx.jacobian y).det ^ N) := by
  have mD : ∀ i ⦃f⦄, f ∈ A → hx.partialDerivative i f ∈ A := by
    intro i f mf
    simpa only [one_pow, one_mul] using h.pow_mul_partialDerivative_mem mx i mf
  rw [← jacobianDet_partialDerivative]
  refine ⟨jacobianDet_mem my mD, Fintype.card ι * (p - 1), ?_⟩
  simpa only [one_mul] using isDenominator_of_jacobianDet hy my mD (fun _ ↦ h.mul_mem_of_pow_mem)

/-! ## Logarithmic volume under a change of basis -/

/-- Logarithmic volume of `y` relative to `x`. Use only with p-bases `y`. -/
def logVolumeChange (v : LogValuation K Γ) (hx : IsPBasis p x) (y : ι → K) : Γ :=
  v.value (hx.jacobian y).det + (∑ i, v.value (x i)) - ∑ i, v.value (y i)

lemma logVolumeChange_self (v : LogValuation K Γ) (hx : IsPBasis p x) :
    logVolumeChange v hx x = 0 := by
  rw [logVolumeChange, hx.jacobian_self, Matrix.det_one, v.value_one, zero_add, sub_self]

lemma logVolumeChange_add (v : LogValuation K Γ) (hx : IsPBasis p x) (hy : IsPBasis p y)
    (hz : IsPBasis p z) :
    logVolumeChange v hx y + logVolumeChange v hy z = logVolumeChange v hx z := by
  unfold logVolumeChange
  rw [hy.jacobian_chain hx z, Matrix.det_mul,
    v.value_mul (det_jacobian_ne_zero hy hz) (det_jacobian_ne_zero hx hy)]
  abel

/-- The logarithmic volume cannot increase by more than `b` on changing
from `x` to any other p-basis. -/
def LogVolumeBound (v : LogValuation K Γ) (hx : IsPBasis p x) (b : Γ) : Prop :=
  ∀ ⦃y⦄, IsPBasis p y → logVolumeChange v hx y ≤ b

variable {v : LogValuation K Γ} {hy : IsPBasis p y} {b b' : Γ}

lemma LogVolumeBound.nonneg (h : LogVolumeBound v hx b) : 0 ≤ b := by
  simpa only [logVolumeChange_self] using h hx

lemma LogVolumeBound.mono (h : LogVolumeBound v hx b) (hb : b ≤ b') : LogVolumeBound v hx b' :=
  fun _ hy ↦ (h hy).trans hb

lemma LogVolumeBound.of_basis_change (h : LogVolumeBound v hy b) (hx : IsPBasis p x) :
    LogVolumeBound v hx (logVolumeChange v hx y + b) := by
  intro z hz
  rw [← logVolumeChange_add v hx hy hz]
  exact add_le_add_right (h hz) _

lemma jacobianDet_le {w c : ι → Γ} (wx : ∀ i, v (x i) ≤ ↑(w i))
    (bound : ∀ i f, v (D i f) + ↑(c i) ≤ v f) :
    v (jacobianDet D x) ≤ ↑((∑ i, w i) - ∑ i, c i) := by
  rw [sub_eq_add_neg, ← sum_neg_distrib]
  apply v.det_le
  intro i j
  apply (WithBot.add_le_add_iff_right (z := c j) WithBot.coe_ne_bot).mp
  rw [← WithBot.coe_add, add_assoc, neg_add_cancel, add_zero]
  exact (bound _ _).trans (wx i)

/-- A lower bound on the determinant limits the possible increase in volume. -/
lemma logVolumeBound_of_jacobianDet (hx : IsPBasis p x)
    {w c : ι → Γ} (wx : ∀ i, v (x i) ≤ ↑(w i))
    (bound : ∀ i f, v (D i f) + ↑(c i) ≤ v f)
    (hit : ↑((∑ i, w i) - (∑ i, c i) - b) ≤ v (jacobianDet D x)) :
    LogVolumeBound v hx b := by
  intro y hy
  have hx' : (∑ i, v.value (x i)) ≤ ∑ i, w i := by
    refine sum_le_sum fun i _ ↦ WithBot.coe_le_coe.mp ?_
    rw [← v.eq_value (basis_ne_zero hx i)]
    exact wx _
  have hy' := jacobianDet_le (fun i ↦ v.le_value (y i)) bound
  rw [jacobianDet_chain hx, v.map_mul, v.eq_value (det_jacobian_ne_zero hx hy)] at hy'
  have h := (add_le_add_right hit _).trans hy'
  rw [← WithBot.coe_add, WithBot.coe_le_coe] at h
  unfold logVolumeChange
  grind only

lemma LogVolumeBound.partialDerivative_le (h : LogVolumeBound v hx b) (i) (f) :
    v (hx.partialDerivative i f) + v (x i) ≤ v f + ↑b := by
  by_cases hd : hx.partialDerivative i f = 0
  · simp [hd]
  have hf : f ≠ 0 := by rintro rfl; exact hd (map_zero _)
  rw [v.eq_value hd, v.eq_value (basis_ne_zero hx i), v.eq_value hf,
    ← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe]
  have hu := h ((hx.isPBasis_update_iff i f).mpr (isUnit_iff_ne_zero.mpr hd))
  have he : (∑ j ∈ univ.erase i, v.value (update x i f j)) =
      ∑ j ∈ univ.erase i, v.value (x j) := by
    exact sum_congr rfl fun j hj ↦ by rw [update_of_ne (mem_erase.mp hj).1]
  rw [logVolumeChange, hx.det_jacobian_update, ← add_sum_erase _ _ (mem_univ i),
    ← add_sum_erase _ _ (mem_univ i), he, update_self] at hu
  grind only

/-! ## Valuative estimate -/

private lemma term_le_of_degree_bound (h : LogVolumeBound v hx b) (hf : HasDegreeBound hx f n) (e) :
    v (hx.coeff f e ^ p * pMonomial x e) ≤ v f + ↑(n • b) := by
  induction n using Nat.strong_induction_on generalizing f e with
  | _ n ih =>
    have H (e) (he : e ≠ 0) : v (hx.coeff f e ^ p * pMonomial x e) ≤ v f + ↑(n • b) := by
      by_cases hc : hx.coeff f e = 0
      · simp [hc, NeZero.ne]
      obtain ⟨m, i, e', u, rfl, hm, eq, eq'⟩ := coeff_step hf he hc
      -- Estimate the lower-digit term by induction.
      rw [eq, eq', mul_pow, mul_assoc, v.map_mul, v.map_pow]
      apply (add_le_of_nonpos_left (nsmul_nonpos (v.intCast_nonpos _) _)).trans
      rw [mul_comm (x i), ← mul_assoc, v.map_mul]
      apply (add_le_add_left (ih m (Nat.lt_succ_self _) hm e') _).trans
      rw [add_right_comm, succ_nsmul', WithBot.coe_add, ← add_assoc]
      exact add_le_add_left (h.partialDerivative_le i f) _
    by_cases he : e = 0
    · rw [he, pMonomial_zero, mul_one, coeff_const]
      apply v.map_sub_le
      · exact le_add_of_nonneg_right (WithBot.coe_nonneg.mpr (nsmul_nonneg h.nonneg _))
      · exact v.map_sum_le fun e he ↦ H _ (mem_erase.mp he).1
    · exact H _ he

/-- Bound each Cartier term using the largest possible total degree of a p-monomial. -/
lemma LogVolumeBound.cartierTerm_le (h : LogVolumeBound v hx b) (f) (e) :
    v (hx.coeff f e ^ p * pMonomial x e) ≤
      v f + ↑((Fintype.card ι * (p - 1)) • b) :=
  term_le_of_degree_bound h (max_degree_bound hx f) e

/-- A p-basis maximizes logarithmic volume iff it is orthogonal. -/
lemma logVolumeBound_zero_iff (hx : IsPBasis p x) :
    LogVolumeBound v hx 0 ↔ v.OrthogonalPMonomials p x := by
  constructor
  · intro h
    apply LogValuation.OrthogonalPMonomials.of_coeff hx
    intro f e
    simpa only [smul_zero, WithBot.coe_zero, add_zero] using h.cartierTerm_le f e
  · intro h
    refine logVolumeBound_of_jacobianDet hx (D := hx.partialDerivative)
      (c := fun i ↦ v.value (x i)) (fun i ↦ v.le_value (x i)) ?_ ?_
    · intro i f
      rw [← v.eq_value (basis_ne_zero hx i)]
      exact h.partialDerivative_le hx i f
    · simp [jacobianDet_partialDerivative, hx.jacobian_self]

end OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame
