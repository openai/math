module
public import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Match
import OAI.NumberTheory.BSD.RADCOM.HMat.Basic

/-!
# Finite weighted averages

Especially product weights (`Match.weight`) and independent sums of
quadratic forms.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Variation

variable {Λ α : Type*} {U V : Type*} [AddCommGroup U] [Module ℝ U]
  [AddCommGroup V] [Module ℝ V]

variable (w : Λ → ℝ)

def av (f : Λ → U) : U := ∑ᶠ l, w l • f l

lemma av_eq_sum [Fintype Λ] (f : Λ → U) : av w f = ∑ l, w l • f l :=
  finsum_eq_sum_of_fintype _

lemma av_eq_sum' [Fintype Λ] (f : Λ → ℝ) : av w f = ∑ l, w l * f l :=
  av_eq_sum w f

@[simp] lemma av_zero : av w (fun _ => (0 : U)) = 0 := by simp [av]

section
variable [Finite Λ]

lemma av_const (u : U) : av w (fun _ => u) = (∑ᶠ l, w l) • u := by
  cases nonempty_fintype Λ
  rw [av_eq_sum, finsum_eq_sum_of_fintype, Finset.sum_smul]

lemma av_map (T : U →ₗ[ℝ] V) (f : Λ → U) :
    av w (fun l => T (f l)) = T (av w f) := by
  cases nonempty_fintype Λ
  simp only [av_eq_sum, map_sum, map_smul]

lemma av_add (f g : Λ → U) :
    av w (fun l => f l + g l) = av w f + av w g := by
  cases nonempty_fintype Λ
  simp only [av_eq_sum, smul_add, Finset.sum_add_distrib]

lemma av_sub (f g : Λ → U) :
    av w (fun l => f l - g l) = av w f - av w g := by
  cases nonempty_fintype Λ
  simp only [av_eq_sum, smul_sub, Finset.sum_sub_distrib]

lemma av_smul (c : ℝ) (f : Λ → U) :
    av w (fun l => c • f l) = c • av w f := by
  cases nonempty_fintype Λ
  simp only [av_eq_sum, Finset.smul_sum, smul_comm c]

lemma av_mul (c : ℝ) (f : Λ → ℝ) :
    av w (fun l => c * f l) = c * av w f := av_smul w c f

lemma av_sum {s : Finset α} {f : Λ → α → U} :
    av w (fun l => ∑ i ∈ s, f l i) = ∑ i ∈ s, av w (fun l => f l i) := by
  cases nonempty_fintype Λ
  simp only [av_eq_sum, Finset.smul_sum]
  exact Finset.sum_comm

lemma av_map₂ (B : U →ₗ[ℝ] U →ₗ[ℝ] V) (f : Λ → U) (u : U) :
    av w (fun l => B (f l) u) = B (av w f) u :=
  av_map w (B.flip u) f

lemma av_center (hw : ∑ᶠ l, w l = 1) (B : U →ₗ[ℝ] U →ₗ[ℝ] V)
    (f : Λ → U) :
    av w (fun l => B (f l - av w f) (f l - av w f)) =
      av w (fun l => B (f l) (f l)) - B (av w f) (av w f) := by
  simp only [map_sub, LinearMap.sub_apply, av_sub, av_const, hw, one_smul]
  rw [av_map₂, av_map]
  abel

end

lemma av_mono [Finite Λ] {w : Λ → ℝ} (hw : ∀ l, 0 ≤ w l)
    {f g : Λ → ℝ} (h : ∀ l, f l ≤ g l) :
    av w f ≤ av w g := by
  cases nonempty_fintype Λ
  rw [av_eq_sum', av_eq_sum']
  exact Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (h l) (hw l)

lemma av_nonneg [Finite Λ] {w : Λ → ℝ} (hw : ∀ l, 0 ≤ w l)
    {f : Λ → ℝ} (h : ∀ l, 0 ≤ f l) :
    0 ≤ av w f :=
  (av_zero w).symm.trans_le (av_mono hw h)

lemma abs_av_le [Finite Λ] {w : Λ → ℝ} (hw : ∀ l, 0 ≤ w l) (f : Λ → ℝ) :
    |av w f| ≤ av w (fun l => |f l|) := by
  cases nonempty_fintype Λ
  rw [av_eq_sum', av_eq_sum']
  simpa only [abs_mul, abs_of_nonneg (hw _)] using
    Finset.abs_sum_le_sum_abs (fun l => w l * f l) Finset.univ

namespace Match

variable {I R Λ : Type}

lemma Valid.wt_sum [Fintype Λ] {M : Match R Λ} (h : M.Valid) : ∑ l, M.wt l = 1 := by
  rw [← finsum_eq_sum_of_fintype, h.total]

lemma Valid.av_const [Finite Λ] {M : Match R Λ} (h : M.Valid) (u : U) :
    av M.wt (fun _ => u) = u := by rw [Variation.av_const, h.total, one_smul]

lemma Valid.weight_nonneg [Finite I] {M : Match R Λ} (h : M.Valid) (l : I → Λ) :
    0 ≤ M.weight l := by
  cases nonempty_fintype I
  rw [weight_eq]
  exact Finset.prod_nonneg fun i _ => h.nonneg (l i)

lemma Valid.weight_sum [Fintype I] [Fintype Λ] [DecidableEq I]
    {M : Match R Λ} (h : M.Valid) : ∑ l : I → Λ, M.weight l = 1 := by
  simp only [weight_eq, ← Fintype.prod_sum (fun _ : I => M.wt), h.wt_sum, Finset.prod_const_one]

section
variable [Finite I] [Finite Λ]

lemma Valid.weight_total {M : Match R Λ} (h : M.Valid) :
    (∑ᶠ l : I → Λ, M.weight l) = 1 := by
  classical
  cases nonempty_fintype I
  cases nonempty_fintype Λ
  rw [finsum_eq_sum_of_fintype, h.weight_sum]

lemma Valid.av_weight_const {M : Match R Λ} (h : M.Valid) (u : U) :
    av M.weight (fun _ : I → Λ => u) = u := by
  rw [Variation.av_const, h.weight_total, one_smul]

lemma av_split [DecidableEq I] (M : Match R Λ) (f : (I → Λ) → U) (i : I) :
    av M.weight f =
      av M.wt (fun a => av M.weight (fun b => f ((Equiv.piSplitAt i _).symm (a, b)))) := by
  cases nonempty_fintype I
  cases nonempty_fintype Λ
  simp only [av_eq_sum, Finset.smul_sum, smul_smul]
  rw [← Equiv.sum_comp (Equiv.piSplitAt i _).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  congr 1
  rw [weight_eq, weight_eq, Fintype.prod_eq_mul_prod_subtype_ne _ i]
  simp only [Equiv.piSplitAt_symm_apply, dite_true]
  congr 1
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [dite_eq_right x.property]

lemma Valid.av_proj {M : Match R Λ} (h : M.Valid) (f : Λ → U) (i : I) :
    av M.weight (fun l => f (l i)) = av M.wt f := by
  classical
  rw [av_split _ _ i]
  simp [Equiv.piSplitAt_symm_apply, h.av_weight_const]

lemma Valid.av_pair {M : Match R Λ} (h : M.Valid) (f : Λ → Λ → U) {i j : I} (hij : i ≠ j) :
    av M.weight (fun l => f (l i) (l j)) =
      av M.wt (fun a => av M.wt (f a)) := by
  classical
  rw [av_split _ _ i]
  simp [Equiv.piSplitAt_symm_apply, Ne.symm hij, h.av_proj]

end

variable [Fintype I] [Finite Λ]

lemma Valid.av_seq {M : Match R Λ} (h : M.Valid) (f : I → Λ → U) :
    av M.weight (fun l => ∑ i, f i (l i)) = ∑ i, av M.wt (f i) := by
  simp only [av_sum, h.av_proj]

/-- Independence for centered summands. -/
lemma Valid.av_bill {M : Match R Λ} (h : M.Valid)
    (B : U →ₗ[ℝ] U →ₗ[ℝ] V) (f : I → Λ → U)
    (hz : ∀ i, av M.wt (f i) = 0) :
    av M.weight (fun l => B (∑ i, f i (l i)) (∑ i, f i (l i))) =
      ∑ i, av M.wt (fun a => B (f i a) (f i a)) := by
  simp only [map_sum, LinearMap.sum_apply, av_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · exact h.av_proj (fun a => B (f i a) (f i a)) i
  intro j _ hj
  rw [h.av_pair (fun a b => B (f j a) (f i b)) hj]
  simp [av_map, hz]

/-- Variance identity with abstract bilinear operations. -/
lemma Valid.av_bilinear {M : Match R Λ} (h : M.Valid)
    (B : U →ₗ[ℝ] U →ₗ[ℝ] V) (f : I → Λ → U) :
    av M.weight (fun l => B (∑ i, f i (l i)) (∑ i, f i (l i))) -
      B (∑ i, av M.wt (f i)) (∑ i, av M.wt (f i)) =
      ∑ i, av M.wt (fun a => B (f i a - av M.wt (f i)) (f i a - av M.wt (f i))) := by
  rw [← h.av_seq, ← av_center _ h.weight_total _ (fun l => ∑ i, f i (l i)),
      h.av_seq]
  simp only [← Finset.sum_sub_distrib]
  apply h.av_bill B (fun i a => f i a - av M.wt (f i))
  intro i
  rw [av_sub, h.av_const, sub_self]

end Match

open scoped Quaternion RealInnerProductSpace

namespace PairData

variable {R Λ I : Type} {β : ℝ} (P : PairData β) [Finite R]
  (M : Match R Λ)

theorem mean_eq_sum [Fintype Λ] :
    P.mean M = ∑ l, M.wt l • P.slope M l := finsum_eq_sum_of_fintype _

theorem mean_eq_av : P.mean M = av M.wt (P.slope M) := rfl

theorem wordSlope_eq_block [Finite I] (l : I → Λ) :
    P.wordSlope M l = HMat.blockDiag (fun i => P.slope M (l i)) := by
  cases nonempty_fintype R
  cases nonempty_fintype I
  simp only [wordSlope, slope, diag, HMat.blockDiag_eq_sum, HMat.sum_pull,
    ← HMat.pull_mul, QMat.slot, Match.proj, QMat.select_mul]
  rw [Fintype.sum_prod_type]
  rfl

private theorem av_pull [Finite Λ] {D E : Type} (w : Λ → ℝ) (A : QMat D E)
    (f : Λ → HMat D) :
    av w (fun l => (f l).pull A) = (av w f).pull A :=
  av_map w (HMat.pullL A).toLinearMap f

theorem wordMean_eq_av [Finite Λ] [Finite I] (h : M.Valid) :
    P.wordMean M I = av M.weight (P.wordSlope M) := by
  cases nonempty_fintype I
  simp_rw [wordMean, funext (P.wordSlope_eq_block M), HMat.blockDiag_eq_sum]

  rw [av_sum]
  simp only [av_pull, h.av_proj, mean_eq_av]

theorem wordMean_eq_sum [Fintype Λ] [Fintype I] [DecidableEq I] (h : M.Valid) :
    P.wordMean M I = ∑ l, M.weight l • P.wordSlope M l := by
  rw [wordMean_eq_av P M h, av_eq_sum]

theorem wordHess_eq_sum [Nonempty R] (I : Type)
    [Fintype Λ] [Fintype I] [DecidableEq I] [Nonempty I] :
    P.wordHess M I =
      ∑ l, M.weight l • QEuler.pull (M.proj l) (P.hess (I × R)) :=
  finsum_eq_sum_of_fintype _

/-- One-letter covariance. -/
def corr : QEuler (R × Bool) :=
  av M.wt (fun l => QEuler.corr β (P.centered M l))

theorem corr_eq_sum [Fintype Λ] :
    P.corr M = ∑ l, M.wt l • QEuler.corr β (P.centered M l) :=
  av_eq_sum ..

private def half {D : Type} (β : ℝ) (X Y : HMat D) :
    HMat D →ₗ[ℝ] HMat D →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun g h =>
    ⟪g,X⟫ * ⟪h,Y⟫ - β * (g.mat * X.mat * h.mat * Y.mat).tr)
    (by simp [inner_add_left, QMat.add_mul]; intros; ring)
    (by simp [real_inner_smul_left]; intros; ring)
    (by simp [inner_add_left, QMat.add_mul, QMat.mul_add]; intros; ring)
    (by simp [real_inner_smul_left]; intros; ring)

private theorem half_self {D : Type} (β : ℝ) (X Y g : HMat D) :
    half β X Y g g = QEuler.corr β g X Y := by rw [QEuler.corr_apply]; rfl

end PairData

theorem av_euler {D : Type} [Finite Λ] (f : Λ → QEuler D) (X Y : HMat D) :
    (av w f) X Y = av w (fun l => f l X Y) := by
  cases nonempty_fintype Λ
  simp [av_eq_sum]

theorem av_isSymm {D : Type} [Finite Λ] {f : Λ → QEuler D}
    (h : ∀ i, (f i).IsSymm) : (av w f).IsSymm := by
  cases nonempty_fintype Λ
  rw [av_eq_sum]
  exact QEuler.isSymm_sum (fun i _ => (h i).smul _)

namespace PairData

variable {R Λ I : Type} {β : ℝ} (P : PairData β) [Finite R]
  (M : Match R Λ) [Finite Λ]

theorem corr_apply (X Y : HMat (R × Bool)) :
    P.corr M X Y = av M.wt (fun l => QEuler.corr β (P.centered M l) X Y) :=
  av_euler ..

theorem corr_isSymm : (P.corr M).IsSymm :=
  av_isSymm _ (fun _ => QEuler.corr_isSymm _ _)

/-- Exact variance identity over words. -/
theorem variance [Fintype I] (h : M.Valid) :
    av M.weight (fun l => QEuler.corr β (P.wordSlope M l)) -
      QEuler.corr β (P.wordMean M I) =
        (P.corr M).word I := by
  apply QEuler.ext
  intro X Y
  have id := h.av_bilinear (half β X Y) (fun i l => (P.slope M l).pull (QMat.slot _ i))
  simp only [half_self, av_pull, ← HMat.sub_pull,
    ← HMat.blockDiag_eq_sum, ← wordSlope_eq_block,
    ← mean_eq_av] at id
  rw [sub_apply, sub_apply]
  rw [av_euler, wordMean, id, QEuler.word_apply]
  simp only [corr_apply, centered, ← QEuler.pull_corr, QEuler.pull_apply, QMat.slot, HMat.select]

variable [Nonempty R]

theorem raw_eq [Fintype I] [Nonempty I] (h : M.Valid) :
    P.raw M I = (P.corr M).word I +
      av M.weight (fun l => QEuler.pull (M.proj l) (P.diff (I × R))) := by
  rw [← variance P M h]
  unfold raw
  change av M.weight (fun l => QEuler.pull (M.proj l) (P.hess (I × R))) - _ = _
  have h' (l : I → Λ) : QEuler.pull (M.proj l) (P.diff (I × R)) =
      QEuler.pull (M.proj l) (P.hess (I × R)) - QEuler.corr β (P.wordSlope M l) := by
    rw [wordSlope, ← QEuler.pull_corr]
    exact QEuler.ext fun _ _ => rfl
  simp_rw [h', av_sub]
  refine QEuler.ext fun X Y => ?_
  rw [sub_apply, sub_apply, add_apply, add_apply, sub_apply, sub_apply, sub_apply, sub_apply,
      add_comm, sub_add_sub_cancel]

theorem raw_cov [Fintype I] [Nonempty I] (h : M.Valid) (x y : QCol (I × R × Bool)) :
    P.raw M I x.cov y.cov =
      (P.corr M).word I x.cov y.cov +
        av M.weight (fun l : I → Λ => P.diff (I × R) (M.proj l * x).cov (M.proj l * y).cov) := by
  rw [raw_eq _ _ h, add_apply, add_apply, av_euler]
  simp only [QEuler.pull_cov]

theorem raw_isSymm (hP : P.Laws) (I : Type) [Finite I] [Nonempty I] :
    (P.raw M I).IsSymm := by
  unfold raw wordHess
  exact (av_isSymm M.weight (fun l => (hP.symm (I×R)).pull (M.proj l))).sub (QEuler.corr_isSymm _ _)

end PairData
end OAI.NumberTheory.BSD.RADCOM.Variation
