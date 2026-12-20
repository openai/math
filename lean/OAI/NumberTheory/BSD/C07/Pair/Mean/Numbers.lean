module
public import OAI.NumberTheory.BSD.C07.Pair.Base
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Fee
public import OAI.NumberTheory.BSD.C07.Pair.Mean.Multiplier
public import OAI.NumberTheory.BSD.C07.Pair.Mean.Auction

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC
open Real

namespace OAI.NumberTheory.BSD.C07.Mean

lemma upper_le (I : Band) : I.upper ≤ 3*I.lower := by
  have h : 1-I.ell ≤ Real.exp (-I.ell) := by
    simpa only [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-I.ell)
  rw [Real.exp_neg, I.exp_ell, inv_div] at h
  cash [I.upper_pos, I.ell_le]

/-- Age prefix allowance. -/
def ageFee (B : Box) (K : ℝ) : ℝ :=
  (3 + 6*K) * (B.band.lower * B.h / B.band.ell)

lemma ageFee_nn (B : Box) {K : ℝ} (hK : 0 ≤ K) : 0 ≤ ageFee B K :=
  mul_nonneg (by positivity)
    (div_pos (mul_pos B.band.lower_pos B.pos) B.band.ell_pos).le

lemma ageFee_bound {B b : Box} {K : ℝ}
    (hK : 0 ≤ K) (hband : b.band = B.band) (hb : b.h ≤ B.h) :
    b.M * (B.m + K * b.h * log (2 / b.band.ell)) ≤ B.m * ageFee B K := by
  rw [hband]
  have hm := B.m_pos
  have hl := B.band.lower_pos
  have hh := b.pos
  have hh' := B.pos
  have hell := B.band.ell_pos
  have hb' : b ≤ B := ⟨hband.le, hb⟩
  have hM : b.M ≤ B.m * (3 * B.band.lower) :=
    ((Box.M_mono hb').trans B.m_mul_upper).trans
      (mul_le_mul_of_nonneg_left (upper_le B.band) hm.le)
  have hmass : B.m ≤ B.h / B.band.ell := by
    have : B.band.ell ≤ 1 := by cash [B.band.ell_le]
    unfold Box.m
    cash
  have hlog := B.band.log_pos
  calc
    _ ≤ B.m * (3 * B.band.lower) *
        (B.h / B.band.ell + K * B.h * (2 / B.band.ell)) := by
      gcongr
      exact log_le_self (by positivity)
    _ = _ := by unfold ageFee; ring

variable {ι : Type*} {B : Box} {a a' c : ι → ℝ} {D K : ℝ}

/-- Vertical widening range. -/
structure Wide (B : Box) (a c a' : ι → ℝ) : Prop where
  lo (i : ι) : a i + c i / B.band.lower ≤ a' i
  hi (i : ι) : a' i ≤ a i + 2 * c i / B.band.lower

lemma Wide.gt (hw : Wide B a c a') (hc : ∀ i, 0 < c i) (i : ι) : a i < a' i :=
  (lt_add_of_pos_right _ (div_pos (hc i) B.band.lower_pos)).trans_le (hw.lo i)

lemma exists_wide (B : Box) (a : ι → ℝ) (hc : ∀ i, 0 < c i) :
    ∃ a' : ι → ℚ, Wide B a c (fun i => a' i) := by
  choose a' hlo hhi using fun i =>
    exists_rat_btwn (show a i + c i / B.band.lower < a i + 2 * c i / B.band.lower from
      add_lt_add_right ((div_lt_div_iff_of_pos_right B.band.lower_pos).mpr
        (by cash [hc i])) (a i))
  exact ⟨a', fun i => (hlo i).le, fun i => (hhi i).le⟩

variable [Fintype ι]

def stretch (B : Box) (a c : ι → ℝ) : ℝ :=
  ∏ i, (1 + 2 * c i / (B.band.lower * a i))

def size (B : Box) (a c : ι → ℝ) : ℝ :=
  ∑ i, (B.band.lower * a i + c i)

def slack (B : Box) (a c : ι → ℝ) (D : ℝ) : ℝ :=
  coneSlack B D (size B a c)

structure Regime (B : Box) (a c : ι → ℝ) (D : ℝ) : Prop where
  ha (i : ι) : 0 < a i
  hc (i : ι) : 0 < c i
  pos : 0 < D
  small (i : ι) : D ≤ harm (B.band.lower * a i) (c i) / 4

namespace Regime

variable (h : Regime B a c D)
include h

lemma stretch_pos : 0 < stretch B a c :=
  Finset.prod_pos fun i _ =>
    add_pos zero_lt_one (div_pos (mul_pos (by norm_num) (h.hc i))
      (mul_pos B.band.lower_pos (h.ha i)))

omit [Fintype ι] in
lemma ha' (hw : Wide B a c a') (i : ι) : 0 < a' i :=
  (h.ha i).trans (hw.gt h.hc i)

lemma stretch_bound (hw : Wide B a c a') :
    (∏ i, (a' i / a i)) ≤ stretch B a c := by
  apply Finset.prod_le_prod₀ (fun i _ => (div_pos (h.ha' hw i) (h.ha i)).le)
  intro i _
  apply le_trans (div_le_div_of_nonneg_right (hw.hi i) (h.ha i).le)
  rw [add_div, div_self (h.ha i).ne', div_div]

lemma width_sum (hw : Wide B a c a') :
    (∑ i, B.band.upper * a' i) ≤ 6 * size B a c := by
  rw [size, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  cash only [B.band.lower_pos, upper_le B.band,
    hw.hi i, h.ha' hw i, h.ha i]

variable [Nonempty ι]

lemma le_size : D ≤ size B a c := by
  let i : ι := Classical.ofNonempty
  have ha i := mul_pos B.band.lower_pos (h.ha i)
  have := harm_le_left (ha i) (h.hc i)
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => B.band.lower * a i + c i)
    (fun i _ => (add_pos (ha i) (h.hc i)).le) (Finset.mem_univ i))
  cash [ha i, h.hc i, h.small i]

lemma log_nonneg : 0 ≤ log (size B a c / D) :=
  Real.log_nonneg ((one_le_div h.pos).mpr h.le_size)

lemma slack_pos : 0 < slack B a c D :=
  coneSlack_pos B h.pos h.le_size

lemma slack_bound : B.band.lower * B.h / B.band.ell ≤ slack B a c D := by
  have := div_pos (mul_pos B.band.lower_pos B.pos) B.band.ell_pos
  unfold slack coneSlack
  cash [h.pos, h.log_nonneg]

lemma ageFee_le (hK : 0 ≤ K) :
    ageFee B K ≤ (3 + 6*K) * slack B a c D :=
  mul_le_mul_of_nonneg_left h.slack_bound (by positivity)

lemma auction_bound (E : Geo) (hK : 0 ≤ K) {F r r' : ℝ} (hF : 0 ≤ F)
    (hr : 0 ≤ r) (hr' : r' ≤ r * stretch B a c) :
    5 * (r' * (ageFee B K + (1 + max (AG.jetCost E) 0)*F)) +
      28 * (r' * (K * slack B a c D)) ≤
        r * meanMul E K * coneFee B a c D F := by
  let J := max (AG.jetCost E) 0
  let S := slack B a c D
  have hJ : 0 ≤ J := le_max_right ..
  have hS : 0 < S := h.slack_pos
  have ha := ageFee_nn B hK
  have hub :
      5 * (ageFee B K + (1 + J)*F) + 28 * (K * S) ≤ meanMul E K * (F + S) := by
    rw [meanMul, max_eq_left hK]
    have : ageFee B K ≤ (3+6*K)*S := h.ageFee_le hK
    change _ ≤ 1000 * (1 + K + J) * (F + S)
    cash -zeta only [hF, hK, hJ, hS, this]
  calc
    _ = r' * (5 * (ageFee B K + (1 + J)*F) + 28 * (K * S)) := by unfold J S; ring
    _ ≤ _ := mul_le_mul hr' hub (by positivity)
      (mul_nonneg hr h.stretch_pos.le)
    _ = r * meanMul E K * (stretch B a c * (F + S)) := by ring

end Regime

private lemma grid_scale {S : ℝ} (hD : 0 < D) (hS : D ≤ S) (n : ℕ) :
    ∃ k : ℕ, 0 < k ∧ 6*S / 4^k ≤ Auction.scale D n / 4 ∧
      (k : ℝ) ≤ (8+n) * (1 + log (S/D)) := by
  have hn := log_nonneg ((one_le_div hD).mpr hS)
  let j := ⌈2 * log (S/D)⌉₊
  refine ⟨3+j+n, by omega, ?_, ?_⟩
  · have hl : (1:ℝ) / 2 ≤ log 4 := by
      have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4⁻¹)
      rw [log_inv] at h
      cash only [h]
    have hj : 2 * log (S/D) ≤ (j : ℝ) := Nat.le_ceil _
    have hp : S ≤ 4^j * D := by
      rw [← div_le_iff₀ hD, ← log_le_log_iff
        (div_pos (hD.trans_le hS) hD) (by positivity), log_pow]
      cash only [hj, hl]
    rw [Auction.scale, div_div, pow_add, pow_add,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have : (2:ℝ)^n ≤ 4^n := by gcongr; norm_num
    cash only [hp, this, hD]
  · have hj : (j : ℝ) < 2 * log (S/D) + 1 := Nat.ceil_lt_add_one (by positivity)
    push_cast
    cash only [hn, hj]

structure Grid (B : Box) (a c d : ι → ℝ) (k : ℕ) (δ : ℝ) : Prop where
  k_pos : 0 < k
  pos (i : ι) : 0 < d i
  fine (i : ι) : B.band.upper * d i ≤ harm (B.band.lower * a i) (c i) / 4
  size (i : ι) : a i + c i / B.band.lower ≤ 4^k * d i
  bound : (∑ i, B.band.upper * d i) ≤ δ

lemma Regime.grid [Nonempty ι] (h : Regime B a c D) (hw : Wide B a c a')
    (hK : 0 ≤ K) (n : ℕ) :
    ∃ k : ℕ, Grid B a c (fun i => a' i / 4^k) k (Auction.scale D n / 4) ∧
      K * B.band.lower * k * (B.h / B.band.ell + ∑ i, a' i / 4^k) ≤
        (8+n) * (K * slack B a c D) := by
  obtain ⟨k, hk, hkS, hk'⟩ := grid_scale h.pos h.le_size n
  have hp : 0 < (4:ℝ)^k := by positivity
  have hd i := div_pos (h.ha' hw i) hp
  have hs : Auction.scale D n / 4 ≤ D := by cash only [h.pos, Auction.scale_le h.pos n]
  have hsum : (∑ i, B.band.upper * (a' i / 4^k)) ≤ Auction.scale D n / 4 := by
    simp_rw [← mul_div_assoc, ← Finset.sum_div]
    exact (div_le_div_of_nonneg_right (h.width_sum hw) hp.le).trans hkS
  refine ⟨k, ⟨hk, hd, ?_, ?_, hsum⟩, ?_⟩
  · intro i
    refine le_trans ?_ ((hsum.trans hs).trans (h.small i))
    exact Finset.single_le_sum (f := fun i => B.band.upper * (a' i / 4^k))
      (fun i _ => mul_nonneg B.band.upper_pos.le (hd i).le) (Finset.mem_univ i)
  · intro i
    rw [mul_div_cancel₀ _ hp.ne']
    exact hw.lo i
  · have hle :
        B.band.lower * (B.h / B.band.ell + ∑ i, a' i / 4^k) ≤
          B.band.lower * B.h / B.band.ell + D := by
      rw [mul_add, ← mul_div_assoc, Finset.mul_sum]
      exact add_le_add le_rfl ((Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right B.band.lower_lt_upper.le (hd i).le).trans (hsum.trans hs))
    calc
      _ = K * (k * (B.band.lower * (B.h / B.band.ell + ∑ i, a' i / 4^k))) := by ring
      _ ≤ K * (((8+n)*(1+ log (size B a c / D))) *
          (B.band.lower * B.h / B.band.ell + D)) :=
        mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg k)).trans
          (mul_le_mul_of_nonneg_right hk' (add_nonneg
            (div_nonneg (mul_nonneg B.band.lower_pos.le B.pos.le) B.band.ell_pos.le)
            h.pos.le))) hK
      _ = _ := by unfold slack coneSlack; ring

/-- To estimate a single vertical packet of depth `t` at width `w`,
put it on a grid after increasing width to `4^k * t`. The cost
dependence on k is moderated by weighting the length, which is `t/w`
times the original ambient length. -/
lemma one_scale {t w : ℝ} (ht : 0 < t) (hw : t ≤ w) (n : ℕ) :
    ∃ k : ℕ, 0 < k ∧ n ≤ k ∧ w < 4^k * t ∧ t / w * k ≤ n + 2 := by
  obtain ⟨j, hlo, hhi⟩ :=
    exists_nat_pow_near ((one_le_div ht).mpr hw) (by norm_num : (1:ℝ) < 4)
  refine ⟨j+1+n, by omega, by omega, ?_, ?_⟩
  · rw [← div_lt_iff₀ ht]
    exact hhi.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
  · have h := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 3) j
    norm_num at h
    have hj : (j : ℝ) + 1 ≤ w / t := by cash only [h, hlo]
    push_cast
    rw [div_mul_eq_mul_div, div_le_iff₀ (ht.trans_le hw)]
    rw [le_div_iff₀ ht] at hj
    cash only [hj, ht, hw]

end OAI.NumberTheory.BSD.C07.Mean
