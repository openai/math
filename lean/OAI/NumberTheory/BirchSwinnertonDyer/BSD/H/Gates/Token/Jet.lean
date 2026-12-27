module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Fan

@[expose] public section
noncomputable section

/-!
# Taylor coefficients and convolution

Integral coefficient calculus used in the token recursion. View
`c : ℕ → W` as a polynomial through degree s; substitute (1+t)/D and
multiply by D^s. The resulting coefficient of t^j is `jet D s j c`.
For trilinear forms the jet of a convolution is again a convolution,
even when clearing at larger scale.
 -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Token
open Finset Polynomial

variable {R S : Type} [AddCommGroup R] [AddCommGroup S]

def weight (D s j n : ℕ) : ℤ := n.choose j * (D:ℤ)^(s-n)

def jet (D s j : ℕ) (c : ℕ → R) : R :=
  ∑ n ∈ Iic s, weight D s j n • c n

lemma map_jet {F} [FunLike F R S] [AddMonoidHomClass F R S]
    (f : F) (D s j : ℕ) (c : ℕ → R) :
    f (jet D s j c) = jet D s j (fun n => f (c n)) := by
  simp only [jet,map_sum,map_zsmul]

lemma jet_congr {c d : ℕ → R} {D s j} (e : ∀ n ≤ s, c n = d n) :
    jet D s j c = jet D s j d := by
  apply sum_congr rfl
  intro n hn
  rw [e n (mem_Iic.mp hn)]

lemma jet_sum {ι : Type*} (D s j) (A : Finset ι) (c : ι → ℕ → R) :
    jet D s j (fun n => ∑ i ∈ A, c i n) = ∑ i ∈ A, jet D s j (c i) := by
  simp only [jet,smul_sum]
  rw [sum_comm]

private lemma binom {s n} (hn : n ≤ s) :
    (X + 1 : ℤ[X])^n = ∑ k ∈ Iic s, C (n.choose k : ℤ) * X^k := by
  ext k
  simp only [coeff_X_add_one_pow,finsetSum_coeff,coeff_C_mul_X_pow]
  by_cases e : k ≤ s
  · simp [e]
  · simp [e, Nat.choose_eq_zero_of_lt (show n < k by omega)]

private lemma binom_alt {s n} (hn : n ≤ s) :
    ∑ k ∈ Iic s, (-1:ℤ)^k * n.choose k = (0:ℤ)^n := by
  have e := congrArg (eval (-1)) (binom hn)
  simp only [eval_pow,eval_add,eval_X,eval_one,neg_add_cancel,eval_finsetSum,
    eval_mul,eval_C] at e
  rw [e]
  exact sum_congr rfl fun _ _ => mul_comm _ _

lemma sum_jet (D s : ℕ) (c : ℕ → R) :
    ∑ j ∈ Iic s, ((-1:ℤ)^j) • jet D s j c = ((D:ℤ)^s) • c 0 := by
  simp only [jet, smul_sum]
  rw [sum_comm]
  simp only [weight,smul_smul, ← sum_smul, ← mul_assoc, ← sum_mul]
  rw [sum_eq_single 0]
  · rw [binom_alt (Nat.zero_le _),pow_zero,one_mul,tsub_zero]
  · intro n hn en
    rw [binom_alt (mem_Iic.mp hn),zero_pow en,zero_mul,zero_smul]
  · simp

/-- Truncation evaluated back at -1, i.e. approximating the
constant term. -/
def trunc (D s m : ℕ) (c : ℕ → R) :=
  ∑ j ∈ range m, ((-1:ℤ)^j) • jet D s j c

lemma trunc_sub (D : ℕ) {s m} (hm : m ≤ s) (c : ℕ → R) :
    trunc D s m c - ((D:ℤ)^s) • c 0 =
      - ∑ j ∈ Icc m s, ((-1:ℤ)^j) • jet D s j c := by
  rw [trunc,← sum_jet]
  have e : Iic s = range m ∪ Icc m s := by ext; simp; omega
  rw [e,sum_union]
  · abel
  · rw [disjoint_left]; simp; omega

/-- Multiindices bounded by u. -/
def box (u : Triple ℕ) := Fintype.piFinset fun i => Iic (u i)

/-- Multiindices of fixed sum. -/
def group (u : Triple ℕ) (n : ℕ) := {m ∈ box u | ∑ i, m i = n}

lemma mem_box {u m : Triple ℕ} : m ∈ box u ↔ ∀ i, m i ≤ u i := by
  simp [box]

lemma mem_group {u m : Triple ℕ} {n} :
    m ∈ group u n ↔ (∀ i, m i ≤ u i) ∧ ∑ i, m i = n := by
  simp [group,mem_box]

@[simp] lemma group_zero (u) : group u 0 = {0} := by
  ext m
  simp [mem_group,sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _),funext_iff]
  exact fun h i => by simp [h]

lemma card_group (u) (n) : (group u n).card ≤ ∏ i, (u i+1) := by
  refine (card_filter_le ..).trans ?_
  simp [box]

private lemma vandermonde {u n : Triple ℕ} (h : ∀ i, n i ≤ u i) (j : ℕ) :
    ((∑ i, n i).choose j : ℤ) = ∑ k ∈ group u j, ∏ i, ((n i).choose (k i) : ℤ) := by
  rw [← coeff_X_add_one_pow, ← prod_pow_eq_pow_sum]
  simp only [fun i => binom (h i)]
  rw [prod_univ_sum,finsetSum_coeff]
  simp only [prod_mul_distrib, ← map_prod, prod_pow_eq_pow_sum,
    coeff_C_mul_X_pow]
  simp only [group,sum_filter,eq_comm (a := j)]
  rfl

private lemma weight_conv {s u} (hu : ∑ i, u i ≤ s)
    {n : Triple ℕ} (hn : n ∈ box u) (D j) :
    weight D s j (∑ i, n i) = ∑ k ∈ group u j,
      (D:ℤ)^(s-∑ i, u i) * ∏ i, weight D (u i) (k i) (n i) := by
  have h := mem_box.mp hn
  have he : s-(∑ i, n i) = (s-∑ i, u i)+∑ i, (u i - n i) := by
    have a : ∑ i, n i ≤ ∑ i, u i := sum_le_sum (fun i _ => h i)
    rw [sum_tsub_distrib _ (fun i _ => h i)]
    omega
  rw [weight,vandermonde h,sum_mul,he,pow_add]
  refine sum_congr rfl fun k _ => ?_
  simp only [weight,prod_mul_distrib,prod_pow_eq_pow_sum]
  exact mul_left_comm ..

private lemma jet_group {s u} (hu : ∑ i, u i ≤ s)
    (v : Triple ℕ → R) (D j) :
    jet D s j (fun t => ∑ n ∈ group u t, v n) =
      ∑ n ∈ box u, weight D s j (∑ i, n i) • v n := by
  simp only [jet,group,smul_sum,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  have h : ∑ i, n i ≤ s :=
    le_trans (sum_le_sum (fun i _ => mem_box.mp hn i)) hu
  simp [h]

private lemma jet_form (u : Triple ℕ) (F : Tri R) (v : Slot → ℕ → R) (D) (k : Triple ℕ) :
    F (fun i => jet D (u i) (k i) (v i)) =
      ∑ n ∈ box u, (∏ i, weight D (u i) (k i) (n i)) • F (fun i => v i (n i)) := by
  simp only [jet]
  rw [F.map_sum_finset (fun i j => weight D (u i) (k i) j • v i j)]
  exact sum_congr rfl fun _ _ => F.map_smul_univ _ _

lemma jet_conv {s u} (hu : ∑ i, u i ≤ s)
    (F : Tri R) (v : Slot → ℕ → R) (D j) :
    jet D s j (fun t => ∑ n ∈ group u t, F (fun i => v i (n i))) =
      ((D:ℤ)^(s-∑ i, u i)) •
        ∑ k ∈ group u j, F (fun i => jet D (u i) (k i) (v i)) := by
  rw [jet_group hu (fun n => F (fun i => v i (n i)))]
  simp only [jet_form, smul_sum,smul_smul]
  rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  rw [weight_conv hu hn,sum_smul]

/-! Archimedean estimate. -/

variable {W : Type} [CommRing W] [Shop W]

private lemma small_sign {x : W} {B} (hx : Small x B) (j : ℕ) :
    Small (((-1:ℤ)^j) • x) B := by
  induction j with
  | zero => simpa
  | succ j ih => rw [pow_succ,mul_neg_one,neg_smul]; exact ih.neg

private lemma small_weight {x : W} {B} (hb : 0 ≤ B) (hx : Small x B)
    {D s m j n : ℕ} (hd : 1 ≤ (D:ℝ)) (hj : m ≤ j) (hn : n ≤ s) :
    Small (weight D s j n • x) (2^s * (D:ℝ)^(s-m) * B) := by
  by_cases e : n < j
  · rw [weight,Nat.choose_eq_zero_of_lt e,Nat.cast_zero,zero_mul,zero_smul]
    exact Shop.zero.mono (by positivity)
  rw [weight, ← Nat.cast_pow, ← Nat.cast_mul,zsmul_eq_mul,Int.cast_natCast]
  refine (hx.natCast_mul _).mono (mul_le_mul_of_nonneg_right ?_ hb)
  rw [Nat.cast_mul,Nat.cast_pow]
  have h : (n.choose j : ℝ) ≤ 2^n := by exact_mod_cast Nat.choose_le_two_pow n j
  exact mul_le_mul (h.trans (pow_le_pow_right₀ one_le_two hn))
    (pow_le_pow_right₀ hd (by omega)) (by positivity) (by positivity)

lemma small_sum {ι : Type*} {f : ι → W} {A : Finset ι} {B N : ℝ}
    (hb : 0 ≤ B) (hc : A.card ≤ N) (h : ∀ i ∈ A, Small (f i) B) :
    Small (∑ i ∈ A, f i) (N*B) := by
  refine (Shop.Small.sum h).mono ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc hb

lemma small_trunc {D s m : ℕ} (hd : 1 ≤ (D:ℝ)) (hm : m ≤ s)
    {c : ℕ → W} {B} (hb : 0 ≤ B) (hc : ∀ n, Small (c n) B) :
    Small (trunc D s m c - (D:W)^s * c 0) (8^s * (D:ℝ)^(s-m) * B) := by
  have h : (#(Iic s) : ℝ) ≤ 2^s := by
    rw [Nat.card_Iic]; exact_mod_cast (show s+1 ≤ 2^s from Nat.lt_two_pow_self)
  have k : (#(Icc m s) : ℝ) ≤ 2^s :=
    le_trans (Nat.cast_le.mpr (card_le_card fun _ e => mem_Iic.mpr (mem_Icc.mp e).2)) h
  rw [show (D:W)^s * c 0 = ((D:ℤ)^s) • c 0 by simp,trunc_sub D hm,
    show (8:ℝ)^s * (D:ℝ)^(s-m) * B = 2^s * (2^s * (2^s * (D:ℝ)^(s-m) * B)) by
      simp only [show (8:ℝ)=2*2*2 by norm_num,mul_pow,mul_assoc]]
  exact (small_sum (by positivity) k fun j hj =>
    small_sign (small_sum (by positivity) h fun n hn =>
      small_weight hb (hc n) hd (mem_Icc.mp hj).1 (mem_Iic.mp hn)) j).neg

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Token
