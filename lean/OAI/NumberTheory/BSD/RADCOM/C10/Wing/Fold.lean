module

public import OAI.NumberTheory.BSD.RADCOM.C10.Wing.Loss
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Product
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.TenSheet

/-!
# Combining cylinder tests

Finset version of cylinder conjunction, with pairwise separate
external factors. Using a lower and upper test at each individual,
prove the cloud bounds.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Term
open Sheet Ob Finset
open scoped Classical

variable {s : Kit} {I : Type} [Fintype I] {P : Pins I} {K : Type} {X : HMat I}

private theorem amp_fin_inf {A B : s.N.Ob} (W : K → Term s P A) (S : Finset K) :
    (S.inf W).amp B = S.inf (fun i => (W i).amp B) := by
  induction S using Finset.induction with
  | empty => simp
  | insert i S _ ih => rw [inf_insert, inf_insert, amp_inf, ih]

private theorem cast_fin_inf {A B : s.N.Ob} (W : K → Term s P A) (S : Finset K) (e : A = B) :
    (S.inf W).cast e = S.inf (fun i => (W i).cast e) := by cases e; rfl

variable {B : K → s.N.Ob}
variable (h : Pairwise (fun i j => (B i).Apart (B j)))
variable (W : ∀ i, Term s P (B i))

include h in
theorem mask_eq (S : Finset K) {i : K} (hi : i ∈ S) :
    B i * (S.erase i).ten B = S.ten B := by
  conv_rhs => rw [← insert_erase hi]
  exact (ten_insert (notMem_erase _ _) (fun _ _ _ _ e => (h e).commute)).symm

include h in
private theorem apart_last {S : Finset K} {j : K} (hj : j ∉ S) :
    (B j).Apart (S.ten B) :=
  apart_ten (fun _ hi => h (fun e => hj (e ▸ hi)))

include h in
theorem split_last {S : Finset K} {j : K} (hj : j ∉ S) :
    S.ten B * B j = (insert j S).ten B :=
  (apart_last h hj).eq.symm.trans (ten_insert hj (fun _ _ _ _ e => (h e).commute)).symm

def mask (S : Finset K) (i : K) : Term s P (S.ten B) :=
  if hi : i ∈ S then
    ((W i).amp ((S.erase i).ten B)).cast (mask_eq h S hi)
  else ⊤

theorem mask_def {S : Finset K} {i : K} (hi : i ∈ S) :
    mask h W S i =
      ((W i).amp ((S.erase i).ten B)).cast (mask_eq h S hi) := dite_eq_left hi

private theorem mask_last {S : Finset K} {j : K} (hj : j ∉ S) :
    mask h W (insert j S) j =
      ((W j).lamp (S.ten B)).cast (split_last h hj) := by
  rw [mask_def h W (mem_insert_self _ _), lamp_apart _ (apart_last h hj)]
  rw [amp_congr_arg _ (congrArg (fun T => T.ten B) (erase_insert hj)), cast_cast, cast_cast]

private theorem mask_insert {S : Finset K} {i j : K} (hj : j ∉ S) (hi : i ∈ S) :
    mask h W (insert j S) i =
      ((mask h W S i).amp (B j)).cast (split_last h hj) := by
  have e : ((insert j S).erase i).ten B = (S.erase i).ten B * B j := by
    have hne : i ≠ j := fun eq => hj (eq ▸ hi)
    rw [erase_insert_of_ne hne.symm]
    exact (split_last h (fun hj' => hj (mem_of_mem_erase hj'))).symm
  rw [mask_def h W (mem_insert_of_mem hi), mask_def h W hi, amp_cast,
    amp_amp, amp_congr_arg (W i) e, cast_cast, cast_cast, cast_cast]

/-- Combine the terms with indices in S. -/
def folds (S : Finset K) : Term s P (S.ten B) :=
  S.inf (mask h W S)

theorem le_folds {S : Finset K} {U : Term s P (S.ten B)}
    (hu : ∀ i ∈ S, U ≤ mask h W S i) : U ≤ folds h W S :=
  Finset.le_inf hu

theorem folds_empty : folds h W ∅ = ⊤ := by simp [folds]

theorem folds_insert {S : Finset K} {j : K} (hj : j ∉ S) :
    folds h W (insert j S) =
      ((folds h W S).zip (W j)).cast (split_last h hj) := by
  rw [folds, inf_insert, mask_last h W hj, folds, zip, cast_inf, inf_comm, amp_fin_inf,
    cast_fin_inf, Finset.inf_congr rfl (fun _ hi => mask_insert h W hj hi)]

variable {A : s.N.Ob} (U : Term s P A)

theorem loss_folds_empty (X : HMat I) : loss X U (folds h W ∅) = 0 := by
  rw [loss, folds_empty, zip_top, U.amp_congr_arg (ten_empty _), rk_cast, amp_one,
    rk_cast, sub_self]

theorem loss_folds_insert (X : HMat I) {S : Finset K} {j : K} (hj : j ∉ S) :
    loss X U (folds h W (insert j S)) =
      loss X U (folds h W S) + loss X (U.zip (folds h W S)) (W j) := by
  rw [folds_insert h W hj, ← loss_zip]
  exact loss_cast X U _ rfl _

variable [s.PPRank] (hx : P.Legal X)
include hx

theorem readable_folds (hr : ∀ i, (W i).Readable X) (S : Finset K) :
    (folds h W S).Readable X := by
  induction S using Finset.induction with
  | empty =>
    rw [folds_empty, ten_empty]
    exact readable_one _ _
  | insert j S hj ih =>
    rw [folds_insert h W hj]
    exact (ih.zip hx (hr _)).cast _

/-- Accumulated bounds in terms of single-step lower/upper tests,
with summed feedback costs. -/
structure Accumulated (S : Finset K) (l u : K → ℝ) (t L b : ℝ) : Prop where
  lower : ∑ i ∈ S, l i ≤ b + S.card * t * b
  upper : b ≤ L * ∑ i ∈ S, u i - (L - 1) * ∑ i ∈ S, l i + S.card * t * b

variable {l u : K → ℝ} {t L : ℝ}

omit hx in
private theorem Accumulated.step {S : Finset K} {j : K} (hj : j ∉ S) {b d : ℝ}
    (h : Accumulated S l u t L b)
    (ht : 0 ≤ t) (hd : 0 ≤ d) (hl : l j - t * b ≤ d)
    (hu : d ≤ L * u j - (L - 1) * l j + t * b) :
    Accumulated (insert j S) l u t L (b + d) := by
  have q : 0 ≤ ((S.card : ℝ) + 1) * t * d := by positivity
  constructor
  · rw [sum_insert hj, card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one]
    linarith only [q, h.lower, hl]
  · rw [sum_insert hj, sum_insert hj, card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one]
    linarith only [q, h.upper, hu]

theorem accumulate_folds (ht : 0 ≤ t)
    (hr : ∀ i, (W i).Readable X)
    (hr' : ∀ i, 1 ≤ (B i).rk)
    (test : ∀ i, Tests X U (W i) (l i) t)
    (up : ∀ i, loss X U (W i) ≤ u i)
    (S : Finset K) (hL : (S.ten B).rk ≤ L) (hs : 1 ≤ (folds h W S).rk X) :
    Accumulated S l u t L (loss X U (folds h W S)) := by
  induction S using Finset.induction with
  | empty =>
    rw [loss_folds_empty]; constructor <;> simp
  | insert j S hj ih =>
    rw [folds_insert h W hj, rk_cast] at hs
    have rs := readable_folds h W hx hr S
    have hs' := rk_one_of_zip hx rs (hr j) hs
    have np : 0 ≤ (S.ten B).rk := Ob.rk_nonneg _
    rw [← split_last h hj, s.rk_mul] at hL
    have hL' := (le_mul_of_one_le_right np (hr' j)).trans hL
    rw [loss_folds_insert h W U _ hj]
    refine Accumulated.step hj (ih hL' hs'.ge) ht (loss_nonneg hx _ (hr j))
      ((test j).step_lower hx rs (hr j)) ?_
    apply ((test j).step_upper hx rs (hr j) hs).trans
    apply add_le_add _ le_rfl
    linarith only [
      mul_le_mul_of_nonneg_left (up j) np,
      mul_le_mul_of_nonneg_right hL' (sub_nonneg.mpr (((test j).le_loss hx).trans (up j)))]

/-- Apply to any total term of full rank lying below each cylinder. -/
theorem accumulate (ht : 0 ≤ t)
    (hr : ∀ i, (W i).Readable X)
    (hr' : ∀ i, 1 ≤ (B i).rk)
    (test : ∀ i, Tests X U (W i) (l i) t)
    (up : ∀ i, loss X U (W i) ≤ u i)
    (S : Finset K) (hL : (S.ten B).rk ≤ L)
    (V : Term s P (S.ten B)) (hv : ∀ i ∈ S, V ≤ mask h W S i)
    (hv' : 1 ≤ V.rk X) :
    Accumulated S l u t L (loss X U V) := by
  have vle := le_folds h W hv
  have lo := rk_mono hx vle
  have hi := (readable_folds h W hx hr S).rk_le_one hx
  rw [loss_eq_right hx vle (le_antisymm lo (hi.trans hv'))]
  exact accumulate_folds h W U hx ht hr hr' test up S hL (hv'.trans lo)

omit hx in
/-- Decode feedback when small. `lo`, `hi` are costs times
the attempted shift; `r` its realized fraction. -/
theorem Accumulated.decode {S : Finset K} {b lo hi c r : ℝ}
    (h : Accumulated S l u t L b)
    (hb : 0 ≤ b)
    (hl : ∑ i ∈ S, l i = r * lo) (hu : ∑ i ∈ S, u i = r * hi)
    (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hr : 1 - c / 4 ≤ r) (hr1 : r ≤ 1)
    (small : S.card * t ≤ c / 4) :
    (1 - c) * lo ≤ b ∧ b ≤ (1 + c) * (L * hi - (L - 1) * lo) := by
  have rp : 0 < r := by linarith
  have lb : r * lo ≤ (1 + c / 4) * b := by
    linarith only [hl, h.lower, mul_le_mul_of_nonneg_right small hb]
  have ub : (1 - c / 4) * b ≤ r * (L * hi - (L - 1) * lo) := by
    have upper := h.upper
    rw [hl, hu] at upper
    linarith only [upper, mul_le_mul_of_nonneg_right small hb]
  constructor
  · have m : (1 - c) * (1 + c / 4) ≤ r := by linarith [sq_nonneg c]
    apply le_of_mul_le_mul_left _ rp
    linarith only [mul_le_mul_of_nonneg_left lb (sub_nonneg.mpr hc1),
      mul_le_mul_of_nonneg_right m hb]

  · have m : r ≤ (1 + c) * (1 - c / 4) := by
      linarith [mul_le_mul_of_nonneg_left hc1 hc]
    apply le_of_mul_le_mul_left _ rp
    linarith only [mul_le_mul_of_nonneg_left ub (add_nonneg zero_le_one hc),
      mul_le_mul_of_nonneg_right m hb]

end OAI.NumberTheory.BSD.RADCOM.C10.Term
