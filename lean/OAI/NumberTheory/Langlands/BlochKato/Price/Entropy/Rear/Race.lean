module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Rear.Quantile
import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Rear.Balance

/-!
# Optimal rearrangement exponent
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Rear

open MeasureTheory Filter Set Topology Real Quantile

def powerBill (μ : Measure unitInterval) (p : ℝ) (a : unitInterval) :=
  (a : ℝ) ^ (p - 1) * bill μ a

def root (n : ℕ) (x : ℝ) : ℝ := x ^ ((n : ℝ)⁻¹)


def choices (F G : ℝ → ℝ) : Set ℝ :=
  {r | ∃ p q : ℝ, p.HolderConjugate q ∧ r = F p ^ (p⁻¹) * G q ^ (q⁻¹)}

lemma choices_ne (F G) : (choices F G).Nonempty :=
  ⟨_, 2, 2, by rw [Real.holderConjugate_iff]; norm_num, rfl⟩

private lemma bill_nn μ a : 0 ≤ bill μ a := integral_nonneg fun _ => hinge_nn ..

private lemma moment_nn (μ : Measure unitInterval) (p : ℝ) :
    0 ≤ ∫ z : unitInterval, (z : ℝ) ^ p ∂μ :=
  integral_nonneg fun z => Real.rpow_nonneg z.2.1 _

private lemma factor (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (a b : ℝ) :
    root n (x ^ a * y ^ b) = root n x ^ a * root n y ^ b := by
  unfold root
  rw [Real.mul_rpow (Real.rpow_nonneg hx _) (Real.rpow_nonneg hy _),
    ← Real.rpow_mul hx, ← Real.rpow_mul hy, ← Real.rpow_mul hx, ← Real.rpow_mul hy,
    mul_comm a, mul_comm b]


structure Lane (μ : ℕ → Measure unitInterval) (cost : ℝ → ℝ) (cap : ℝ) : Prop where
  pos : 0 < cap
  bd (n : ℕ) (hn : 0 < n) a : bill (μ n) a ≤ cap ^ n
  append (n m : ℕ) (hn : 0 < n) (hm : 0 < m) a b :
    bill (μ n) a * bill (μ m) b ≤ bill (μ (n + m)) (a * b)
  low p (hp : 1 < p) : ∃ a : ℕ → unitInterval,
    Tendsto (fun n => root n (powerBill (μ n) p (a n))) atTop (𝓝 (cost p))
  high p (hp : 1 < p) :
    Tendsto (fun n => root n (∫ z : unitInterval, (z : ℝ) ^ p ∂(μ n))) atTop (𝓝 (cost p))

namespace Lane
variable {μ ν : ℕ → Measure unitInterval} {F G : ℝ → ℝ} {c e : ℝ}

lemma nonneg (h : Lane μ F c) {p : ℝ} (hp : 1 < p) : 0 ≤ F p :=
  ge_of_tendsto' (h.high p hp) (fun _ => Real.rpow_nonneg (moment_nn ..) _)

lemma choices_bdd (h : Lane μ F c) (k : Lane ν G e) : BddBelow (choices F G) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨p, q, pq, rfl⟩
  exact mul_nonneg
    (Real.rpow_nonneg (h.nonneg (Real.holderConjugate_iff.mp pq).1) _)
    (Real.rpow_nonneg (k.nonneg (Real.holderConjugate_iff.mp pq.symm).1) _)

private def trial (μ ν : ℕ → Measure unitInterval) (d : ℝ) (n : ℕ) (x y : ℝ) : Prop :=
  0 < n ∧ ∃ a b : unitInterval, Real.exp (n * d + x) ≤ (b : ℝ) * bill (μ n) a ∧
    Real.exp (n * d + y) ≤ (a : ℝ) * bill (ν n) b

private lemma cap (h : Lane μ F c) {d x : ℝ} {n : ℕ} (hn : 0 < n)
    {a b : unitInterval} (hx : Real.exp (n * d + x) ≤ (b : ℝ) * bill (μ n) a) :
    x ≤ n * (log c - d) := by
  have le : Real.exp (n * d + x) ≤ c ^ n :=
    hx.trans ((mul_le_of_le_one_left (bill_nn ..) b.2.2).trans (h.bd _ hn _))
  have t := Real.log_le_log (Real.exp_pos _) le
  rw [Real.log_exp, Real.log_pow] at t
  linarith

private lemma add (h : Lane μ F c) {d x z : ℝ} {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {a b i j : unitInterval} (hx : Real.exp (n * d + x) ≤ (b : ℝ) * bill (μ n) a)
    (hz : Real.exp (m * d + z) ≤ (j : ℝ) * bill (μ m) i) :
    Real.exp (((n + m : ℕ) : ℝ) * d + (x + z)) ≤ ((b : ℝ) * j) * bill (μ (n + m)) (a * i) := by
  rw [Nat.cast_add, add_mul, add_add_add_comm, Real.exp_add]
  refine (mul_le_mul hx hz (Real.exp_pos _).le ((Real.exp_pos _).le.trans hx)).trans ?_
  rw [mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_left (h.append _ _ hn hm a i) (mul_nonneg b.2.1 j.2.1)

private lemma mix (μ ν) (i j : unitInterval) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ab : a + b=1) :
    powerBill μ (a⁻¹) i ^ a * powerBill ν (b⁻¹) j ^ b =
      ((j : ℝ) * bill μ i) ^ a * ((i : ℝ) * bill ν j) ^ b := by
  rw [powerBill, powerBill, Real.mul_rpow (Real.rpow_nonneg i.2.1 _) (bill_nn ..),
    Real.mul_rpow (Real.rpow_nonneg j.2.1 _) (bill_nn ..),
    Real.mul_rpow j.2.1 (bill_nn ..), Real.mul_rpow i.2.1 (bill_nn ..),
    ← Real.rpow_mul i.2.1, ← Real.rpow_mul j.2.1, sub_mul, sub_mul,
    inv_mul_cancel₀ ha.ne', inv_mul_cancel₀ hb.ne', one_mul, one_mul,
    show 1 - a=b by linarith, show 1 - b=a by linarith]
  ring

private lemma high_log {x y a b t : ℝ} {n : ℕ} (hn : 0 < n)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 < a) (hb : 0 < b)
    (h : Real.exp t < root n (x ^ a * y ^ b)) :
    0 < x ∧ 0 < y ∧ n * t < a * log x + b * log y := by
  have z := pow_lt_pow_left₀ h (Real.exp_pos _).le hn.ne'
  rw [root, Real.rpow_inv_natCast_pow
    (mul_nonneg (Real.rpow_nonneg hx _) (Real.rpow_nonneg hy _)) hn.ne'] at z
  have pos := (pow_pos (Real.exp_pos _) n).trans z
  rcases hx.eq_or_lt with rfl|px
  · rw [Real.zero_rpow ha.ne', zero_mul] at pos; exact absurd pos (lt_irrefl _)
  rcases hy.eq_or_lt with rfl|py
  · rw [Real.zero_rpow hb.ne', mul_zero] at pos; exact absurd pos (lt_irrefl _)
  have k := Real.log_lt_log (pow_pos (Real.exp_pos _) _) z
  rw [Real.log_pow, Real.log_exp, Real.log_mul (Real.rpow_pos_of_pos px _).ne'
    (Real.rpow_pos_of_pos py _).ne', Real.log_rpow px, Real.log_rpow py] at k
  exact ⟨px, py, k⟩

private lemma balance (h : Lane μ F c) (k : Lane ν G e) {d : ℝ}
    (hd : Real.exp d < sInf (choices F G)) :
    Balance (trial μ ν d) (max (log c - d) (log e - d)) where
  pos g := g.1
  add := by
    rintro n x y m z w ⟨hn, a, b, hx, hy⟩ ⟨hm, i, j, hz, hw⟩
    exact ⟨Nat.add_pos_left hn _, a * i, b * j, h.add hn hm hx hz, k.add hn hm hy hw⟩
  cap := by
    rintro n x y ⟨hn, a, b, hx, hy⟩
    exact ⟨(h.cap hn hx).trans (mul_le_mul_of_nonneg_left (le_max_left ..) (Nat.cast_nonneg _)),
      (k.cap hn hy).trans (mul_le_mul_of_nonneg_left (le_max_right ..) (Nat.cast_nonneg _))⟩
  good := by
    obtain ⟨r, hr, rlt⟩ := exists_between hd
    have pr := (Real.exp_pos _).trans hr
    refine ⟨log r - d, sub_pos.mpr (by simpa using Real.log_lt_log (Real.exp_pos _) hr), ?_⟩
    rintro a ⟨ha, al⟩
    have hb := sub_pos.mpr al
    have p : 1 < a⁻¹ := (one_lt_inv₀ ha).mpr al
    have q : 1 < (1 - a)⁻¹ := (one_lt_inv₀ hb).mpr (sub_lt_self _ ha)
    have mem : F (a⁻¹) ^ a * G ((1 - a)⁻¹) ^ (1 - a) ∈ choices F G :=
      ⟨_, (1 - a)⁻¹, Real.holderConjugate_iff.mpr ⟨p, by rw [inv_inv, inv_inv, add_sub_cancel]⟩,
        by rw [inv_inv, inv_inv]⟩
    have lt := rlt.trans_le (csInf_le (h.choices_bdd k) mem)
    obtain ⟨i, hi⟩ := h.low _ p
    obtain ⟨j, hj⟩ := k.low _ q
    have l := (hi.rpow_const (Or.inr ha.le)).mul (hj.rpow_const (Or.inr hb.le))
    filter_upwards [l.eventually (lt_mem_nhds lt), eventually_gt_atTop 0] with n hn pn
    let X := (j n : ℝ) * bill (μ n) (i n)
    let Y := (i n : ℝ) * bill (ν n) (j n)
    have high : Real.exp (log r) < root n (X ^ a * Y ^ (1 - a)) := by
      unfold X Y
      rw [Real.exp_log pr, ← mix _ _ _ _ ha hb (by ring),
        powerBill, powerBill, factor n (mul_nonneg (Real.rpow_nonneg (i n).2.1 _) (bill_nn ..))
          (mul_nonneg (Real.rpow_nonneg (j n).2.1 _) (bill_nn ..))]
      exact hn
    obtain ⟨px, py, gap⟩ := high_log pn (mul_nonneg (j n).2.1 (bill_nn ..))
      (mul_nonneg (i n).2.1 (bill_nn ..)) ha hb high
    refine ⟨log X - n * d, log Y - n * d, ⟨pn, i n, j n, ?_, ?_⟩, ?_⟩
    · rw [add_sub_cancel, Real.exp_log px]
    · rw [add_sub_cancel, Real.exp_log py]
    · change n * log r < a * log X + (1 - a) * log Y at gap
      linarith only [gap]

theorem optimum (h : Lane μ F c) (k : Lane ν G e)
    {D : ℕ → ℝ} {x y : ℕ → ℝ → unitInterval}
    (hx : ∀ n, 0 < n → Quantile (D n) (μ n) (x n))
    (hy : ∀ n, 0 < n → Quantile (D n) (ν n) (y n)) :
    Tendsto (fun n => root n (∫ t, (x n t : ℝ) * (y n t : ℝ) ∂(base (D n))))
      atTop (𝓝 (sInf (choices F G))) := by
  let W n := ∫ t, (x n t : ℝ) * (y n t : ℝ) ∂(base (D n))
  have nn n : 0 ≤ W n :=
    integral_nonneg (fun t => mul_nonneg (x n t).2.1 (y n t).2.1)
  rw [tendsto_order]
  constructor
  · intro z hz
    rcases lt_or_ge z 0 with neg|nonneg
    · exact Eventually.of_forall fun n => neg.trans_le (Real.rpow_nonneg (nn n) _)
    obtain ⟨r, zr, lt⟩ := exists_between hz
    have pos := nonneg.trans_lt zr
    rw [← Real.exp_log pos] at lt
    filter_upwards [(h.balance k lt).eventually_win] with n ht
    obtain ⟨s, t, ⟨hn, a, b, g, j⟩, ps, pt⟩ := ht
    have le : Real.exp (n * log r) < W n :=
      lt_of_lt_of_le (lt_min
        ((Real.exp_lt_exp.mpr (lt_add_of_pos_right _ ps)).trans_le g)
        ((Real.exp_lt_exp.mpr (lt_add_of_pos_right _ pt)).trans_le j))
        ((hx n hn).handshake (hy n hn) a b)
    rw [Real.exp_nat_mul, Real.exp_log pos] at le
    change z < root n (W n)
    refine zr.trans (lt_of_pow_lt_pow_left₀ n (Real.rpow_nonneg (nn n) _) ?_)
    rwa [root, Real.rpow_inv_natCast_pow (nn _) hn.ne']
  · intro z hz
    obtain ⟨_, ⟨p, q, pq, rfl⟩, lt⟩ := exists_lt_of_csInf_lt (choices_ne ..) hz
    have l := ((h.high _ (Real.holderConjugate_iff.mp pq).1).rpow_const
      (Or.inr (inv_nonneg.mpr pq.nonneg))).mul
      ((k.high _ (Real.holderConjugate_iff.mp pq.symm).1).rpow_const
      (Or.inr (inv_nonneg.mpr pq.symm.nonneg)))
    filter_upwards [eventually_gt_atTop 0, l.eventually (gt_mem_nhds lt)] with n hn high
    rw [← factor _ (moment_nn ..) (moment_nn ..), ← one_div p, ← one_div q] at high
    exact lt_of_le_of_lt (Real.rpow_le_rpow (nn n)
      ((hx n hn).holder (hy n hn) pq) (by positivity)) high

end Lane

end OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Rear
