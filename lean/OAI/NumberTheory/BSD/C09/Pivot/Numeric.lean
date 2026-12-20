module
public import OAI.NumberTheory.BSD.C09.Pivot.API
public import OAI.NumberTheory.BSD.C09.Derivative.API
public import OAI.NumberTheory.BSD.C09.Rigid.API
import OAI.NumberTheory.BSD.C09.Spread.Properties
import OAI.NumberTheory.BSD.C09.Center.Properties
import OAI.NumberTheory.BSD.C09.Quaternion.SchurDet
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import OAI.NumberTheory.RankCircuits.Cash

/-!
# From a probe-affinity law to exact pivot elimination
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Matrix Matrix.Norms.Frobenius Quaternion Topology

namespace OAI.NumberTheory.BSD.C09.Pivot

open Filter Set Function Sum QHerm

class Critical (N : Numerics) : Prop where
  formula (N) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
      (P : WGraph ι) (D : QHerm (ι ⊕ κ)) (x : QCol (ι ⊕ κ))
      (hint : ∀ i, 0 < N.width D (inr i))
      {b : ℝ} (hb : 0 < b)
      (hzero : N.V 0 (N.aug (D.submatrix inr) (x.submatrix inr id) b) = 0)
      (hpos : ∀ᶠ s : ℝ in atTop, 0 ≤ N.aug (D + (s • (1 : QHerm ι)).block 0 0) x b)
      {t : ℝ} (ht : b ≤ t) :
    N.V ((P.join 0).aug 0) (N.aug D x t) = (t - b) * N.V (P.join 0) D

variable {ι κ : Type}

private theorem euler {n : ℕ} (hn : 0 < n) (f g : ℝ → ℝ) (hc : Continuous g)
    (he : ∀ x : ℝ, 0 < x → f x = x ^ n * g x)
    (hd : ∀ x : ℝ, 0 < x → HasDerivWithinAt f (n / x * f x) (Iic x) x)
    {u : ℝ} (hu : 0 < u) : f u = u ^ n * g 0 := by
  have hg (x : ℝ) (hx : 0 < x) : HasDerivWithinAt g 0 (Iic x) x := by
    have h := (hd x hx).div (hasDerivAt_pow n x).hasDerivWithinAt (pow_ne_zero _ hx.ne')
    have e : (n / x * f x * x ^ n - f x * (n * x ^ (n - 1))) / (x ^ n)^2 = 0 := by
      have : x ^ n = x ^ (n - 1) * x := by rw [← pow_succ, Nat.sub_add_cancel hn]
      rw [this]; cash only [hx]
    rw [e] at h
    refine h.congr_of_eventuallyEq_of_mem ?_ (mem_Iic.mpr le_rfl)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hx)] with y hy
    change g y = f y / y ^ n
    rw [he y hy, mul_div_cancel_left₀ _ (pow_ne_zero _ (mem_Ioi.mp hy).ne')]
  have h (x) (hx : x ∈ Ico (-u) 0) :
      HasDerivWithinAt (g ∘ Neg.neg) 0 (Ici x) x := by
    simpa only [zero_mul] using HasDerivWithinAt.comp x
      (hg (-x) (neg_pos.mpr hx.2)) (hasDerivAt_neg x).hasDerivWithinAt
      (fun _ hy => neg_le_neg (mem_Ici.mp hy))
  have h0 := constant_of_has_deriv_right_zero (hc.comp continuous_neg).continuousOn h 0
    ⟨neg_nonpos.mpr hu.le, le_rfl⟩
  simp only [Function.comp_apply, neg_zero, neg_neg] at h0
  rw [he u hu, h0]

def shaft (κ : Type) (p : QCol ι) : QCol (ι ⊕ κ) :=
  Matrix.of (Sum.elim (fun i => p i) (fun _ _ => 1))

def X (κ : Type) (D : QHerm ι) (p : QCol ι) (u : ℝ) : QHerm (ι ⊕ κ) :=
  D.block 0 0 + u • rankOne (shaft κ p)

section

variable (κ) (D : QHerm ι) (p : QCol ι) (u : ℝ)

theorem X_ll (i j) :
    X κ D p u (inl i) (inl j) = D i j + u • rankOne p i j := by
  simp [-rankOne_m, X, rankOne_apply, shaft]

theorem X_lr (i j) : X κ D p u (inl i) (inr j) = u • p i () := by
  simp [-rankOne_m, X, rankOne_apply, shaft]

theorem X_rl (i j) : X κ D p u (inr i) (inl j) = u • star (p j ()) := by
  simp [-rankOne_m, X, rankOne_apply, shaft]

theorem X_rr (i j) : X κ D p u (inr i) (inr j) = (u : ℍ) := by
  simp [-rankOne_m, X, rankOne_apply, shaft]
  rw [Algebra.smul_def, mul_one]; rfl

theorem X_diag (i) : (X κ D p u).diag (inr i) = u := by
  rw [diag, X_rr]; rfl

theorem X_zero :
    X κ D 0 1 = D.block 0 (rankOne (QCol.ofFun (fun _ => 1))) := by
  apply QHerm.ext; apply Matrix.ext
  rintro (i|i) (j|j)
  all_goals simp [-rankOne_m, X_ll, X_lr, X_rl, X_rr, rankOne_apply]

variable {u}

theorem X_weight (hu : 0 ≤ u) :
    X κ D p u =
      (X κ D (Real.sqrt u • p) 1).weight (Sum.elim 1 (fun _ => Real.sqrt u)) := by
  apply QHerm.ext; apply Matrix.ext
  rintro (i|i) (j|j)
  all_goals simp [-rankOne_m, X_ll, X_lr, X_rl, X_rr, rankOne_smul,
    Real.sq_sqrt hu, smul_smul, Real.mul_self_sqrt hu]
  rw [Algebra.smul_def, mul_one]; rfl

variable [Fintype ι] [Fintype κ]

theorem continuous_X : Continuous (fun p => X κ D p 1) := by
  have h : Continuous (shaft (ι := ι) κ) := by
    apply continuous_matrix
    rintro (i|i) j
    · exact continuous_apply_apply _ _
    · exact continuous_const
  simp only [X, one_smul]
  exact continuous_const.add (continuous_rankOne.comp h)

variable (N : Numerics)

private theorem cost_id : N.a / u / (N.a : ℝ) = u⁻¹ := by
  rw [div_right_comm, div_self N.a_pos.ne', one_div]

theorem X_eventually [DecidableEq ι] (hu : 0 < u) :
    ∀ᶠ s : ℝ in atTop, 0 ≤
      N.aug (X κ D p u + (s • (1 : QHerm ι)).block 0 0) (shaft κ p) (N.a / u) := by
  filter_upwards [eventually_ge_atTop ‖-D‖] with s hs
  rw [Numerics.aug, cost_id, aug_nonneg_iff_right (inv_pos.mpr hu), inv_inv, X,
    add_right_comm, ← block_add, add_zero, add_zero, le_add_iff_nonneg_left,
    block_zero_nonneg]
  exact ⟨neg_le_iff_add_nonneg'.mp ((le_norm_smul (-D)).trans
    (smul_le_smul_of_nonneg_right hs zero_le_one)), le_rfl⟩

end

variable [Fintype ι] [Fintype κ]
variable (N : Numerics)

omit [Fintype ι] in
private theorem crit_zero [N.CenterBasic] [N.Rigid] (D : QHerm ι) (p : QCol ι)
    (hk : Fintype.card κ = N.a) {u : ℝ} (hu : 0 < u) :
    N.V 0 (N.aug ((X κ D p u).submatrix inr) ((shaft κ p).submatrix inr id) (N.a / u)) = 0 := by
  let w : κ ⊕ Unit → ℝ := Sum.elim (fun _ => Real.sqrt u) (fun _ => (Real.sqrt u)⁻¹)
  have hr := Real.sqrt_pos.mpr hu
  have hw (i) : 0 < w i := by cases i; exact hr; exact inv_pos.mpr hr
  rw [Numerics.aug, cost_id]
  have e :
      ((X κ D p u).submatrix inr).aug ((shaft κ p).submatrix inr id) u⁻¹ =
      (rankOne (QCol.ofFun (fun _ => 1))).weight w := by
    apply QHerm.ext; apply Matrix.ext
    rintro (i|i) (j|j)
    all_goals simp [-rankOne_m, X_rr, shaft, rankOne_apply, w, hr.ne',
      ← mul_inv, Real.mul_self_sqrt hu.le, -Quaternion.coe_inv]
    all_goals rw [Algebra.smul_def, mul_one]; rfl
  have hn : N.a < Fintype.card (κ ⊕ Unit) := by simp [hk]
  rw [e, N.V_weight _ _ hw (by intros; rfl), N.V_zero_ones, Nat.descFactorial_of_lt hn,
    Nat.cast_zero, mul_zero]

theorem crit_R [N.CenterBasic] [N.CenterLoss] [N.Rigid] [Critical N]
    (P : WGraph ι) (D : QHerm ι) (p : QCol ι)
    (hk : Fintype.card κ = N.a) {u : ℝ} (hu : 0 < u) :
    N.R (P.join 0) (X κ D p u) (shaft κ p) =
      N.a / u * N.V (P.join 0) (X κ D p u) := by
  classical
  refine tendsto_nhds_unique (N.Rt_tendsto ..) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop (N.a / u)] with t ht
  have hint (i) : 0 < N.width (X κ D p u) (inr i) := by
    rw [Numerics.width, X_diag]
    exact mul_pos N.a_pos hu
  rw [Numerics.Rt, Critical.formula N P _ _ hint (div_pos N.a_pos hu)
    (crit_zero N D p hk hu) (X_eventually κ D p N hu) ht, sub_mul, sub_sub_cancel]

class Single (N : Numerics) : Prop where
  volume (N) {ι : Type} [Fintype ι] (P : WGraph ι) (D : QHerm ι) (p : QCol ι)
      {u : ℝ} (hu : 0 < u) :
    N.V (P.join 0) (X (Fin N.a) D p u) =
      N.a.factorial * u ^ N.a * N.V P D

theorem single [N.Centered] [N.Varies] [N.Rigid] [Critical N] : Single N where
  volume {ι} _ P D p {u} hu := by
    let f (x : ℝ) := N.V (P.join 0) (X (Fin N.a) D p x)
    let g (x : ℝ) := N.V (P.join 0) (X (Fin N.a) D (Real.sqrt x • p) 1)
    have hz : g 0 = N.V P D * N.a.factorial := by
      dsimp only [g]
      rw [Real.sqrt_zero, zero_smul, X_zero, N.V_join, N.V_zero_ones,
        Fintype.card_fin, Nat.descFactorial_self]
    refine (euler N.pos f g ?_ ?_ ?_ hu).trans (by rw [hz]; ring)
    · exact (N.V_continuous _).comp ((continuous_X _ D).comp
        (Real.continuous_sqrt.smul continuous_const))
    · intro x hx
      dsimp only [f, g]
      rw [X_weight _ D p hx.le, N.V_weight]
      · simp [Fintype.prod_sum_type, Real.sq_sqrt hx.le]
      · rintro (i|i); exact zero_lt_one; exact Real.sqrt_pos.mpr hx
      · rintro (i|i) j h
        · exact (h rfl).elim
        · cases j <;> rfl
    · intro x hx
      dsimp only [f]
      rw [← crit_R N P D p (Fintype.card_fin _) hx]
      exact N.V_deriv ..

theorem eliminate [Single N] (P : WGraph ι) (D : QHerm ι) (p : QCol ι)
    {u : ℝ} (hu : 0 < u) (A : QHerm (ι ⊕ Fin N.a))
    (ll : ∀ i j, A (inl i) (inl j) = D i j)
    (lr : ∀ i j, A (inl i) (inr j) = p i ())
    (rr : ∀ i j, A (inr i) (inr j) = (u : ℍ)) :
    N.V (P.join 0) A =
      N.a.factorial * u ^ N.a * N.V P (D - u⁻¹ • rankOne p) := by
  have e : A = X (Fin N.a) (D - u⁻¹ • rankOne p) (u⁻¹ • p) u := by
    apply QHerm.ext; apply Matrix.ext
    rintro (i|i) (j|j)
    · rw [ll, X_ll, sub_m, Matrix.sub_apply, rankOne_smul]
      simp only [smul_m, Matrix.smul_apply, smul_smul,
        show u * u⁻¹ ^ 2 = u⁻¹ by cash only [hu], sub_add_cancel]
    · rw [lr, X_lr, Matrix.smul_apply, smul_smul, mul_inv_cancel₀ hu.ne', one_smul]
    · rw [← star_apply, lr, X_rl, Matrix.smul_apply, star_smul, star_trivial u⁻¹, smul_smul,
        mul_inv_cancel₀ hu.ne', one_smul]
    · rw [rr, X_rr]
  rw [e, Single.volume N P _ _ hu]

namespace Multi

section

variable {ι κ η : Type} (b : κ)

abbrev Rest := {i : κ // i ≠ b}

def head : Unit → κ := fun _ => b

theorem peel : Bijective (Sum.elim (head b) (Subtype.val : Rest b → κ)) := by
  constructor
  · rintro (_|i) (_|j) h
    · rfl
    · exact (j.property h.symm).elim
    · exact (i.property h).elim
    · exact congrArg _ (Subtype.ext h)
  · intro i; by_cases hi : i = b
    · exact ⟨inl (), hi.symm⟩
    · exact ⟨inr ⟨i,hi⟩, rfl⟩

def perm : (ι ⊕ (Rest b × η)) ⊕ η → ι ⊕ (κ × η) :=
  Sum.elim (Sum.map id (Prod.map Subtype.val id)) (fun j => inr (b, j))

theorem perm_bijective : Bijective (perm (ι := ι) (η := η) b) := by
  constructor
  · rintro ((i|⟨i,x⟩)|i) ((j|⟨j,y⟩)|j)
    all_goals simp [perm, Subtype.val_inj]
    · exact fun e => (i.property e).elim
    · exact fun e => (j.property e.symm).elim
  · rintro (i|⟨i,x⟩)
    · exact ⟨inl (inl i), rfl⟩
    · by_cases h : i = b
      · subst i; exact ⟨inr x, rfl⟩
      · exact ⟨inl (inr (⟨i,h⟩,x)), rfl⟩

end

omit [Fintype ι] [Fintype κ] in
def lift : ι ⊕ (κ × Fin N.a) → ι ⊕ κ := Sum.map id Prod.fst

def Goal (P : WGraph ι) (κ : Type) [Fintype κ] : Prop :=
  ∀ D : QHerm (ι ⊕ κ), N.V (P.join 0) (D.submatrix (lift N)) =
    (N.a.factorial : ℝ) ^ Fintype.card κ * N.mixedV P D

variable [N.CenterBasic] (P : WGraph ι)

theorem empty [IsEmpty κ] : Goal N P κ := by
  have hb : Bijective (inl : ι → ι ⊕ (κ × Fin N.a)) :=
    ⟨inl_injective, by rintro (i|j); exact ⟨i,rfl⟩; exact isEmptyElim j.1⟩
  intro D
  rw [Fintype.card_eq_zero, pow_zero, one_mul, N.mixedV_empty,
    ← N.V_reindex _ _ (Equiv.ofBijective _ hb)]
  rfl

variable [Single N]

theorem step [DecidableEq κ] (b : κ) (ih : Goal N P (Rest b)) :
    Goal N P κ := by
  intro D
  let u := D.diag (inr b)
  rcases le_or_gt u 0 with hu|hu
  · have hn : ¬ (D.submatrix inr).PD := fun h => hu.not_gt (h.diag_pos b)
    have hw : N.width (D.submatrix (lift N)) (inr (b, ⟨0,N.pos⟩)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos N.a_pos.le hu
    rw [N.V_eq_zero _ hw, N.mixedV_of_not_PD _ hn, mul_zero]
  let f : Unit → ι ⊕ κ := inr ∘ head b
  let g : ι ⊕ Rest b → ι ⊕ κ := Sum.map id Subtype.val
  let r := g ∘ lift N
  have ed : D.submatrix f = scalar u := eq_scalar _
  have hp : (D.submatrix f).PD := ed.symm ▸ scalar_pd.mpr hu
  rw [N.mixedV_schur P (peel b) hp, ed, det_scalar, abs_of_pos hu]
  let e := Equiv.ofBijective _ (perm_bijective (ι := ι) (η := Fin N.a) b)
  have bg : (P.join 0).sub e = (P.join 0).join 0 :=
    Edges.ext (by rintro ((i|i)|i) ((j|j)|j) <;> rfl)
  have lab : lift N ∘ e = Sum.elim r (fun _ => inr b) := by
    funext i
    rcases i with ((i|i)|i) <;> rfl
  rw [← N.V_reindex _ _ e, bg, submatrix_submatrix, lab,
    eliminate N _ (D.submatrix r) (D.off r f) hu _ (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => (coe_diag D _).symm)]
  have hs : (D.schur f g).submatrix (lift N) =
      D.submatrix r - u⁻¹ • rankOne (D.off r f) := by
    rw [submatrix_schur, schur_eq, ed, inv_scalar, cong_scalar]
  have count : Fintype.card κ = 1 + Fintype.card (Rest b) := by
    simpa using (Fintype.card_congr (Equiv.ofBijective _ (peel b))).symm
  rw [← hs, ih, count, pow_add, pow_one]
  unfold f g; ac_rfl

theorem goal : Goal N P κ := by
  classical
  induction h : Fintype.card κ using Nat.strong_induction_on generalizing κ with
  | h n ih =>
    rcases isEmpty_or_nonempty κ with hκ|hκ
    · exact empty N P
    obtain ⟨b⟩ := hκ
    apply step N P b
    have : Fintype.card (Rest b) < n := by
      rw [← h]; exact Fintype.card_subtype_lt (x := b) (fun h => h rfl)
    exact @ih _ this (Rest b) _ rfl

end Multi

theorem pivot [N.CenterBasic] [Single N] : N.Pivot where
  V_repeat P := Multi.goal N P

section
variable [N.Pivot] (P : WGraph ι)

omit [N.Pivot] in
private theorem coeff_pos (n : ℕ) : 0 < (N.a.factorial : ℝ) ^ n :=
  pow_pos (by exact_mod_cast Nat.factorial_pos N.a) _

theorem mono [N.Varies] : Monotone (N.mixedV (κ := κ) P) := by
  intro D E h
  rw [← mul_le_mul_iff_right₀ (coeff_pos N (Fintype.card κ)), ← N.V_repeat, ← N.V_repeat]
  exact N.V_mono _ (submatrix_le h _)

theorem lipschitz [N.CenterBasic] : LocallyLipschitz (N.mixedV (κ := κ) P) := by
  let lift : QHerm (ι ⊕ κ) →L[ℝ] QHerm (ι ⊕ (κ × Fin N.a)) :=
    { toFun := fun D => D.submatrix (Multi.lift N)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := continuous_submatrix _ }
  let adjust := ((N.a.factorial : ℝ) ^ Fintype.card κ)⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have e : N.mixedV P = adjust ∘ N.V (P.join 0) ∘ lift := by
    funext D
    change _ = _⁻¹ * N.V (P.join 0) (D.submatrix (Sum.map id (Prod.fst : κ × Fin N.a → κ)))
    rw [N.V_repeat, inv_mul_cancel_left₀ (coeff_pos N _).ne']
  rw [e]
  exact adjust.lipschitzWith.locallyLipschitz.comp
    ((N.V_locallyLipschitz _).comp lift.lipschitzWith.locallyLipschitz)

end

/-! ## Uniform finite-width estimate -/

namespace Wide

def sparse (ι κ : Type) : QCol (ι ⊕ κ) :=
  -shaft κ 0

def coin (p : QCol ι) : QCol (ι ⊕ Unit) :=
  Matrix.of (Sum.elim (fun i => p i) (fun _ _ => -1))

def swap (ι κ η : Type) : (ι ⊕ κ) ⊕ η ≃ (ι ⊕ η) ⊕ κ where
  toFun := Sum.elim (Sum.map inl id) (inl ∘ inr)
  invFun := Sum.elim (Sum.map inl id) (inl ∘ inr)
  left_inv := by rintro ((i|i)|i) <;> rfl
  right_inv := by rintro ((i|i)|i) <;> rfl

variable (P : WGraph ι) (D : QHerm ι) (p : QCol ι)

omit [Fintype ι] [Fintype κ] in
theorem aug_sparse (κ : Type) (t : ℝ) :
    (N.aug (X κ D p 1) (sparse ι κ) (t + N.a)).submatrix (swap ..) =
      X κ (N.aug D p t) (coin p) 1 := by
  have qt : (t + N.a) / N.a = t / N.a + 1 := by rw [add_div, div_self N.a_pos.ne']
  apply QHerm.ext; apply Matrix.ext
  rintro ((i|i)|i) ((j|j)|j)
  all_goals simp [swap, sparse, shaft, coin, X_ll, X_lr, X_rl, X_rr, qt, -rankOne_m, rankOne_apply]

theorem Rt_sparse [N.CenterBasic] [Single N] (t : ℝ) :
    N.Rt (P.join 0) (X (Fin N.a) D p 1) (sparse ι _) (t + N.a) =
      N.a.factorial * (N.a * N.V P D + N.Rt P D p t) := by
  have bg : ((P.join 0).aug 0).sub (swap ι Unit (Fin N.a)) = (P.aug 0).join 0 :=
    Edges.ext (by rintro ((i|i)|i) ((j|j)|j) <;> rfl)
  unfold Numerics.Rt
  rw [← N.V_reindex _ _ (swap ι Unit (Fin N.a)), bg, aug_sparse,
    Single.volume N _ _ _ one_pos, Single.volume N _ _ _ one_pos, one_pow]
  ring

theorem V_sparse [Single N] {h : ℝ} (hh : h < 1) :
    N.V (P.join 0) (X (Fin N.a) D p 1 - h • rankOne (sparse ι _)) =
      N.a.factorial * (1-h) ^ N.a * N.V P (D - (h / (1-h)) • rankOne p) := by
  have id : h / (1-h) = (1-h)⁻¹ - 1 := by cash only [hh]
  rw [eliminate N _ (D + rankOne p) p (sub_pos.mpr hh), id, sub_smul,
    one_smul, sub_sub_eq_add_sub]
  all_goals intro i j
  all_goals simp [-rankOne_m, rankOne_apply, sparse, shaft, X_ll, X_lr, X_rr]
  rw [Algebra.smul_def, mul_one]; rfl

def surcharge : ℝ :=
  N.M (0 : QHerm (Fin N.a)) * Real.exp ((N.a : ℝ)*N.a)

theorem M_X :
    N.M (X (Fin N.a) D p 1) =
      N.M (D + rankOne p) * surcharge N := by
  have v : ‖shaft (Fin N.a) p‖ ^ 2 = ‖p‖ ^ 2 + N.a := by
    rw [Matrix.frobenius_norm_sq, Matrix.frobenius_norm_sq, Fintype.sum_sum_type]
    simp [shaft]
  rw [X, one_smul, N.M_add, N.M_add, N.M_block, trace_rankOne, trace_rankOne, v, mul_add,
    Real.exp_add, surcharge]
  ac_rfl

theorem bound [N.CenterBasic] [N.Varies] :
    N.R P D p ≤ N.M (D + rankOne p) := by
  have h := (N.R_secant P D p zero_le_one).1
  rw [one_mul, one_smul] at h
  exact h.trans ((sub_le_self _ (N.V_nonneg ..)).trans (N.V_le_M ..))

theorem secant [N.Varies] {h : ℝ} (hh : 0 ≤ h) :
    N.V P D - N.V P (D - h • rankOne p) ∈
      Icc (h * N.R P (D - h • rankOne p) p) (h * N.R P D p) := by
  simpa only [sub_add_cancel] using N.R_secant P (D - h • rankOne p) p hh

variable [N.Centered] [N.Varies]

private theorem sparse_upper {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) (B : ℝ) (m : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ {ι : Type} [Fintype ι]
      (P : WGraph ι) (D : QHerm ι) (p : QCol ι) (S : Finset ι),
      S.card ≤ m → (∀ i ∉ S, p i () = 0) → (∀ i, ‖p i ()‖ ≤ 1) → N.M D ≤ B →
      N.V P D - N.V P (D - h • rankOne p) ≤ h * (N.Rt P D p t + ε) := by
  classical
  let C := N.a * Real.exp 1 * B * m
  obtain ⟨δ,hδ,hd⟩ : ∃ δ : ℝ, 0 < δ ∧ h * δ + C * δ ≤ h * ε := by
    exact ⟨h*ε/(h+|C|), by cash -zeta only [hh,hε], by cash -zeta only [hh,hε]⟩
  filter_upwards [N.R_le_shift hδ (max B 1) m] with t ht
  intro ι _ P D p S hn hs hp hb
  let d (i) := if i ∈ S then δ else 0
  have dn : 0 ≤ d := fun i => by change 0 ≤ d i; dsimp only [d]; split; exact hδ.le; exact le_rfl
  have sum : ∑ i, d i ≤ (m : ℝ) * δ := by
    simp [d]
    gcongr
  let E := D - diagonal d
  have v : N.V P D - N.V P E ≤ C*δ := by
    refine (N.V_sub_diagonal_le P D dn).trans ?_
    rw [show C*δ = N.a * Real.exp 1 * B * (m*δ) from mul_assoc ..]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity)) sum
      (Finset.sum_nonneg (fun i _ => dn i))
      (mul_nonneg (by positivity) ((N.M_pos D).le.trans hb))
  have back := N.V_mono P (sub_le_sub_right
    (show E ≤ D from sub_le_self D (diagonal_nonneg_iff.mpr dn)) (h • rankOne p))
  have hr : N.R P E p ≤ N.Rt P D p t + δ :=
    ht P D p S hn hs (le_max_of_le_left hb) (fun i => le_max_of_le_right (hp i))
  cash -zeta only [hh,v,back,(secant N P E p hh.le).2,hr,hd]

variable [Single N]

private theorem bern {h : ℝ} (hh : 0 < h) (h1 : h < 1) (n : ℕ) :
    (1 + n*h) * (1-h)^n ≤ 1 := by
  calc
    _ ≤ (1+h)^n * (1-h)^n :=
      mul_le_mul_of_nonneg_right (one_add_mul_le_pow (by linarith) n)
        (pow_nonneg (sub_nonneg.mpr h1.le) _)
    _ ≤ 1 := by
      rw [← mul_pow]; exact pow_le_one₀ (by cash) (by nlinarith)

private theorem sparse_lower {h : ℝ} (hh : 0 < h) (h1 : h < 1) :
    let A := X (Fin N.a) D p 1
    N.a.factorial * h * (N.a * N.V P D + N.R P (D - h • rankOne p) p) ≤
      (1 + N.a*h) *
      (N.V (P.join 0) A - N.V (P.join 0) (A - h • rankOne (sparse ι _))) := by
  dsimp only
  rw [V_sparse N P D p h1, Single.volume N P D p one_pos, one_pow, mul_one,
    mul_assoc, mul_assoc (N.a.factorial : ℝ), ← mul_sub, mul_left_comm (1 + _)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have mono : N.V P (D - (h / (1-h)) • rankOne p) ≤ N.V P (D - h • rankOne p) :=
    N.V_mono _ (sub_le_sub_left (smul_le_smul_of_nonneg_right
      (show h ≤ h / (1-h) by cash only [hh,h1]) (rankOne_nonneg _)) _)
  cash only [mono,N.V_nonneg P (D - (h / (1-h)) • rankOne p),
    bern hh h1 N.a,(secant N P D p hh.le).1]

private theorem one_width (B : ℝ) {h δ : ℝ} (hh : 0 < h) (h1 : h < 1) (hδ : 0 < δ) :
    ∀ᶠ t : ℝ in atTop, ∀ {ι : Type} [Fintype ι]
      (P : WGraph ι) (D : QHerm ι) (p : QCol ι), N.M (D + rankOne p) ≤ B →
      N.a * N.V P D + N.R P (D - h • rankOne p) p ≤
        (1 + N.a*h) * (N.a * N.V P D + N.Rt P D p t + δ) := by
  have f : 0 < (N.a.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N.a
  filter_upwards [(tendsto_atTop_add_const_right atTop (N.a : ℝ) tendsto_id).eventually
    (sparse_upper N (mul_pos f hδ) hh (B * surcharge N) N.a)] with t ht
  intro ι _ P D p hb
  let S : Finset (ι ⊕ Fin N.a) := Finset.univ.map ⟨inr, inr_injective⟩
  have hm : N.M (X (Fin N.a) D p 1) ≤ B * surcharge N := by
    rw [M_X]
    exact mul_le_mul_of_nonneg_right hb (mul_nonneg (N.M_pos _).le (Real.exp_pos _).le)
  have hs : ∀ i ∉ S, sparse ι _ i () = 0 := by
    rintro (i|i)
    · simp [sparse, shaft]
    · simp [S]
  have up := ht (P.join 0) _ (sparse ι _) S (by simp [S]) hs
    (by rintro (i|i) <;> simp [sparse, shaft]) hm
  rw [id_eq, Rt_sparse, ← mul_add] at up
  rw [← mul_le_mul_iff_right₀ (mul_pos f hh)]
  exact (sparse_lower N P D p hh h1).trans
    ((mul_le_mul_of_nonneg_left up (by positivity)).trans (by exact le_of_eq (by ac_rfl)))

theorem lower (B : ℝ) {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) :
    ∀ᶠ t : ℝ in atTop, ∀ {ι : Type} [Fintype ι]
      (P : WGraph ι) (D : QHerm ι) (p : QCol ι), N.M (D + rankOne p) ≤ B →
      N.R P (D - h • rankOne p) p ≤ N.Rt P D p t + ε := by
  obtain ⟨s,hs,sh,s1,small⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ h ∧ s < 1 ∧
      N.a * s * (N.a * B + B + ε/2) < ε/2 := by
    have lim : Tendsto (fun s : ℝ => N.a * s * (N.a * B + B + ε/2)) (𝓝[>] 0) (𝓝 0) := by
      have id0 : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa using (id0.const_mul (N.a : ℝ)).mul_const (N.a * B + B + ε/2)
    refine Filter.Eventually.exists (f := 𝓝[>] (0 : ℝ)) ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hh),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one),
      lim.eventually (gt_mem_nhds (half_pos hε))] with s hs sh s1 e
    exact ⟨hs,sh,s1,e⟩
  filter_upwards [one_width N B hs s1 (half_pos hε)] with t ht
  intro ι _ P D p hb
  refine le_trans (N.R_mono P p (sub_le_sub_left
    (smul_le_smul_of_nonneg_right sh (rankOne_nonneg p)) D)) ?_
  have vb := (N.V_le_M P D).trans ((N.M_mono (le_add_of_nonneg_right
    (rankOne_nonneg p))).trans hb)
  have rb := (N.Rt_le P D p t).trans ((bound N P D p).trans hb)
  have e : N.a*s*(N.a*N.V P D + N.Rt P D p t + ε/2) ≤ ε/2 := by
    refine le_trans ?_ small.le
    gcongr
  cash only [ht P D p hb,e]

end Wide
end OAI.NumberTheory.BSD.C09.Pivot
