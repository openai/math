module
public import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Bounds
public import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Residual
public import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Mean
import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Hessian

/-!
# Additive Euler correction and coverage

A penalty given by pair mass plus squared mixed moments across sides
is bi-linear on Hermitian tests. Use the penalty to define an
additive correction. Using independence of matchings and deterministic
same-side moments, we obtain a lower bound on word raw Euler in terms
of this correction, up to the cost of a finite-rank residual.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Variation.PairData
open scoped Quaternion RealInnerProductSpace
open ContinuousLinearMap
noncomputable section

variable {R Λ I : Type} [Fintype R] {β : ℝ}

@[expose] public section

def transfer (x y : QCol (R × Bool)) (s t : Bool) : ℝ :=
  ∑ i, ∑ j, ⟪x (i,s) (), x (j,s) ()⟫ * ⟪y (i,t) (), y (j,t) ()⟫

def penalty (x y : QCol (R × Bool)) : ℝ :=
  mass x y + transfer x y false true + transfer x y true false

def matched (M : Match R Λ) (l : Λ) (x : QCol (R × Bool)) : QCol (R × Bool) :=
  QMat.select (M.place l) * x

end

public lemma matched_apply (M : Match R Λ) (l : Λ) (x : QCol (R × Bool)) (p : R × Bool) :
    matched M l x p () = x (M.place l p) () := QMat.select_mul_apply ..

omit [Fintype R] in
public lemma norm_slot (x : QCol (R × Bool)) (i : R) :
    ‖QMat.slot Bool i * x‖^2 = ‖x (i,false) ()‖^2 + ‖x (i,true) ()‖^2 := by
  rw [QMat.norm_sq_eq_sum (QMat.rows_univ _) (QMat.cols_univ _)]
  simp [QMat.slot, add_comm]

def entry (s : Bool) (i j : R) : HMat (R × Bool) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun X := (X (i,s) (j,s)).re
    map_add' := by simp
    map_smul' := by simp }

def diagSum (i : R) := entry false i i + entry true i i

lemma entry_cov (x : QCol (R × Bool)) (s : Bool) (i j : R) :
    entry s i j x.cov = ⟪x (i,s) (), x (j,s) ()⟫ := by
  change (x.cov (i,s) (j,s)).re = _
  simp [Quaternion.inner_def, QMat.mul_apply_fintype]

lemma diagSum_cov (x : QCol (R × Bool)) (i : R) :
    diagSum i x.cov = ‖QMat.slot Bool i * x‖^2 := by
  simp only [diagSum, add_apply, entry_cov, real_inner_self_eq_norm_sq, norm_slot]

def massForm : QEuler (R × Bool) :=
  ∑ i, (diagSum i).smulRight (diagSum i)

def transferForm (s t : Bool) : QEuler (R × Bool) :=
  ∑ i, ∑ j, (entry s i j).smulRight (entry t i j)

def penaltyForm : QEuler (R × Bool) :=
  massForm + transferForm false true + transferForm true false

lemma massForm_apply (X Y : HMat (R × Bool)) :
    massForm X Y = ∑ i, diagSum i X * diagSum i Y := by
  simp [massForm]

lemma transferForm_apply (X Y : HMat (R × Bool)) (s t : Bool) :
    transferForm s t X Y = ∑ i, ∑ j, entry s i j X * entry t i j Y := by
  simp [transferForm]

lemma penaltyForm_cov (x y : QCol (R × Bool)) :
    penaltyForm x.cov y.cov = penalty x y := by
  simp only [penaltyForm, add_apply, massForm_apply, diagSum_cov, transferForm_apply, entry_cov]
  rfl

lemma penaltyForm_symm : (penaltyForm (R := R)).IsSymm := by
  intro X Y
  simp only [penaltyForm, add_apply, massForm_apply, transferForm_apply, mul_comm]
  exact add_right_comm ..

/-- The additive correction. -/
public def corrected (P : PairData β) (M : Match R Λ) : QEuler (R × Bool) :=
  P.corr M - (2^18 * P.err) • av M.wt (fun l =>
    QEuler.pull (QMat.select (M.place l)) penaltyForm)

public lemma corrected_cov [Finite Λ] (P : PairData β) (M : Match R Λ)
    (x y : QCol (R × Bool)) :
    P.corrected M x.cov y.cov = P.corr M x.cov y.cov -
      2^18 * P.err * av M.wt (fun l => penalty (matched M l x) (matched M l y)) := by
  rw [corrected, sub_apply, sub_apply, smul_apply, smul_apply, smul_eq_mul, av_euler]
  simp only [QEuler.pull_cov, matched, penaltyForm_cov]

public lemma corrected_isSymm [Finite Λ] (P : PairData β) (M : Match R Λ) :
    (P.corrected M).IsSymm :=
  (P.corr_isSymm M).sub ((av_isSymm _ (fun _ => penaltyForm_symm.pull _)).smul _)

/-! ### Moments -/

omit [Fintype R] in
lemma comp_in (x : QCol (R × Bool)) (s : Bool) (i j : R) :
    ∑ a, comp x (s,a) i * comp x (s,a) j = ⟪x (i,s) (), x (j,s) ()⟫ := by
  simp only [comp, QMat.coord_apply]
  refine Eq.trans ?_ (qb.sum_inner_mul_inner ..)
  exact Finset.sum_congr rfl fun _ _ => by rw [real_inner_comm]

lemma transfer_tensor (x y : QCol (R × Bool)) (s t : Bool) :
    transfer x y s t = ∑ a, ∑ b, tensor x y (s,a) (t,b) ^ 2 := by
  simp only [transfer, ← comp_in, tensor, pow_two, Finset.sum_mul]
  simp only [Finset.mul_sum, Finset.sum_comm (γ := R) (α := Fin 4)]
  iterate 4 refine Finset.sum_congr rfl fun _ _ => ?_
  exact mul_mul_mul_comm ..

def crossSq (x y : QCol (R × Bool)) (a b : Side) : ℝ :=
  if a.1 = b.1 then 0 else tensor x y a b ^ 2

lemma penalty_split (x y : QCol (R × Bool)) :
    penalty x y = mass x y + ∑ a, ∑ b, crossSq x y a b := by
  simp [penalty, transfer_tensor, crossSq, Fintype.sum_prod_type]
  ring

public lemma penalty_nonneg (x y : QCol (R × Bool)) : 0 ≤ penalty x y := by
  unfold penalty mass
  rw [transfer_tensor, transfer_tensor]
  apply add_nonneg
  · exact add_nonneg
      (Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma tensor_same (M : Match R Λ) (l : Λ) (x y : QCol (R × Bool))
    {a b : Side} (h : a.1 = b.1) :
    tensor (matched M l x) (matched M l y) a b = tensor x y a b := by
  obtain ⟨s,a⟩ := a
  obtain ⟨t,b⟩ := b
  change s = t at h
  subst t
  simp only [tensor, comp, QMat.coord_apply, matched_apply]
  cases s
  · rfl
  · conv_rhs => rw [← Equiv.sum_comp (M.π l)]
    rfl

variable [Finite Λ]

def moment (M : Match R Λ) (l : Λ) (a b : Side) :
    QCol (R × Bool) →ₗ[ℝ] QCol (R × Bool) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => tensor (matched M l x) (matched M l y) a b)
    (by simp [matched, tensor, comp, QMat.mul_add, add_mul, Finset.sum_add_distrib])
    (by simp [matched, tensor, comp, mul_assoc, Finset.mul_sum])
    (by simp [matched, tensor, comp, QMat.mul_add, mul_add, Finset.sum_add_distrib])
    (by simp [matched, tensor, comp, mul_left_comm, Finset.mul_sum])

def residual (P : PairData β) (M : Match R Λ) : Residual (R × Bool) where
  ι := Side × Side
  tensor p := av M.wt fun l => moment M l p.1 p.2
  coeff := 2^18 * P.err

lemma moment_av (M : Match R Λ) (x y : QCol (R × Bool)) (a b : Side) :
    (av M.wt fun l => moment M l a b) x y =
      av M.wt (fun l => tensor (matched M l x) (matched M l y) a b) := by
  cases nonempty_fintype Λ
  simp only [av_eq_sum, LinearMap.sum_apply, LinearMap.smul_apply]
  rfl

variable [Fintype I] {M : Match R Λ}

local notation "WordVec" => QCol (I × R × Bool)
def part (x : WordVec) (i : I) := QMat.slot (R × Bool) i * x

omit [Finite Λ] in
lemma mass_word (M : Match R Λ) (x y : WordVec) (l : I → Λ) :
    mass (M.proj l * x) (M.proj l * y) =
      ∑ i, mass (matched M (l i) (part x i)) (matched M (l i) (part y i)) := by
  simp only [mass, Fintype.sum_prod_type, norm_slot, Match.proj, matched_apply,
    part, QMat.slot, QMat.select_mul_apply, Match.index_apply]

omit [Finite Λ] in
lemma tensor_word (M : Match R Λ) (x y : WordVec) (l : I → Λ) (a b : Side) :
    tensor (M.proj l * x) (M.proj l * y) a b =
      ∑ i, tensor (matched M (l i) (part x i)) (matched M (l i) (part y i)) a b := by
  simp only [tensor, Fintype.sum_prod_type, comp, QMat.coord_apply, Match.proj, matched_apply,
    part, QMat.slot, QMat.select_mul_apply, Match.index_apply]

omit [Fintype R] in
lemma av_sq (hm : M.Valid) (f : I → Λ → ℝ) :
    av M.weight (fun l => (∑ i, f i (l i))^2) =
      (∑ i, (av M.wt (fun l => f i l ^ 2) - (av M.wt (f i))^2)) +
      (∑ i, av M.wt (f i))^2 := by
  have := hm.av_bilinear (LinearMap.mul ℝ ℝ) f
  simp only [av_center _ hm.total] at this
  simp only [LinearMap.mul_apply', ← pow_two] at this
  exact sub_eq_iff_eq_add.mp this

lemma variance_le (hm : M.Valid) (x y : QCol (R × Bool)) (a b : Side) :
    av M.wt (fun l => tensor (matched M l x) (matched M l y) a b ^ 2) -
      (av M.wt (fun l => tensor (matched M l x) (matched M l y) a b)) ^ 2 ≤
    av M.wt (fun l => crossSq (matched M l x) (matched M l y) a b) := by
  by_cases h : a.1 = b.1
  · simp [crossSq, h, tensor_same _ _ _ _ h, hm.av_const]
  · simp only [crossSq, ite_eq_right h]
    exact sub_le_self _ (sq_nonneg _)

def pay (M : Match R Λ) (x y : WordVec) : ℝ :=
  ∑ i, av M.wt (fun l => penalty (matched M l (part x i)) (matched M l (part y i)))

def remainder (M : Match R Λ) (x y : WordVec) : ℝ :=
  ∑ a, ∑ b,
    (∑ i, av M.wt (fun l => tensor (matched M l (part x i)) (matched M l (part y i)) a b))^2

lemma cost_eq (P : PairData β) (M : Match R Λ) (x y : WordVec) :
    (residual P M).cost x y = 2^18 * P.err * remainder M x y := by
  simp only [Residual.cost, residual, moment_av, remainder, part]
  exact congrArg _ (Fintype.sum_prod_type _)

lemma cost_bound (hm : M.Valid) (x y : WordVec) :
    av M.weight (fun l : I → Λ => mass (M.proj l * x) (M.proj l * y)
      + charge (M.proj l * x) (M.proj l * y))
    ≤ pay M x y + remainder M x y := by
  simp only [pay, penalty_split, charge, av_add, Finset.sum_add_distrib, mass_word]
  rw [hm.av_seq (fun i l => mass (matched M l (part x i)) (matched M l (part y i)))]
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  simp only [av_sum, Finset.sum_comm (γ := I) (α := Side), remainder,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  simp only [tensor_word]
  rw [av_sq hm (fun i l => tensor (matched M l (part x i)) (matched M l (part y i)) a b)]
  exact add_le_add (Finset.sum_le_sum fun _ _ => variance_le hm ..) le_rfl

lemma corrected_word (P : PairData β) (M : Match R Λ) (x y : WordVec) :
    (P.corrected M).word I x.cov y.cov =
      (P.corr M).word I x.cov y.cov - 2^18 * P.err * pay M x y := by
  simp only [QEuler.word_cov, corrected_cov, pay, part, QMat.slot, Finset.sum_sub_distrib,
    Finset.mul_sum]

public theorem corrected_coverage [Nonempty R] {P : PairData β}
    (hp : P.Laws) (hc : P.Control) (hm : M.Valid) :
    ∃ r : Residual (R × Bool), ∀ J : Type, ∀ [Fintype J] [Nonempty J],
      r.Covers (P.corrected M) (P.raw M J) := by
  refine ⟨residual P M, ?_⟩
  intro J _ _ x y
  rw [raw_cov _ _ hm, corrected_word, cost_eq, sub_sub, ← mul_add, sub_eq_add_neg, ← neg_mul]
  refine add_le_add le_rfl ?_
  have h : 0 ≤ 2^18 * P.err := mul_nonneg (by norm_num) hp.err_nonneg
  refine (mul_le_mul_of_nonpos_left (cost_bound hm x y) (neg_nonpos.mpr h)).trans ?_
  rw [← av_mul]
  refine av_mono hm.weight_nonneg fun _ => ?_
  rw [neg_mul]
  exact (abs_le.mp (diff_bound hp hc _ _)).1

end
end OAI.NumberTheory.BSD.RADCOM.Variation.PairData
