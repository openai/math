module

public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.Base
public import OAI.NumberTheory.RankCircuits.W.Depth
import OAI.NumberTheory.RankCircuits.W.Xi

set_option autoImplicit false

noncomputable section
@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Witt

open OAI.NumberTheory.RankCircuits
open Real (exp)

variable {p : Nat.Primes} {a b c : ℝ}

namespace Attain

lemma teich (h : Attain p a) : W.IsTeich (theta p a) :=
  h.theta_spec.1

lemma norm (h : Attain p a) : ‖W.ghost 0 (theta p a)‖ = exp (-a) :=
  h.theta_spec.2

lemma nonneg (h : Attain p a) : 0 ≤ a := by
  have := W.norm_ghost_le 0 (theta p a)
  rwa [h.norm, Real.exp_le_one_iff, neg_nonpos] at this

lemma zero (p : Nat.Primes) : Attain p 0 :=
  ⟨1, .one, by simp⟩

lemma log (p : Nat.Primes) : Attain p (Real.log p.val) := by
  refine ⟨W.pflat p, (W.pflat_spec p).1, ?_⟩
  rw [(W.pflat_spec p).2, cp_norm_p, Real.exp_neg, Real.exp_log (W.q_pos p)]

lemma between (p : Nat.Primes) (ha : 0 ≤ a) (hab : a < b) :
    ∃ c, Attain p c ∧ a < c ∧ c < b := by
  obtain ⟨c, lo, hi, hc⟩ := W.exists_teich_between p ha hab
  exact ⟨c, hc, lo, hi⟩

lemma above (p : Nat.Primes) (a : ℝ) : ∃ c, Attain p c ∧ a < c := by
  obtain ⟨c,hc,h,_⟩ := between p (le_max_left 0 a) (lt_add_one _)
  exact ⟨c,hc,lt_of_le_of_lt (le_max_right ..) h⟩

/-- Test a lower bound against attained depths. -/
lemma ge_of_lt (p : Nat.Primes) (ha : 0 ≤ a)
    (h : ∀ c, Attain p c → c < b → c ≤ a) :
    b ≤ a := by
  by_contra! hab
  obtain ⟨c,hc,h1,h2⟩ := between p ha hab
  exact (h c hc h2).not_gt h1

/-- Test an upper bound against attained depths. -/
lemma le_of_gt (p : Nat.Primes) (ha : 0 ≤ a)
    (h : ∀ c, Attain p c → a < c → b ≤ c) :
    b ≤ a := by
  by_contra! hab
  obtain ⟨c,hc,h1,h2⟩ := between p ha hab
  exact (h c hc h1).not_gt h2

lemma norm_mul (ha : Attain p a) (hb : Attain p b) :
    ‖W.ghost 0 (theta p a * theta p b)‖ = exp (-(a + b)) := by
  rw [map_mul, _root_.norm_mul, ha.norm, hb.norm, neg_add, Real.exp_add]

lemma add (ha : Attain p a) (hb : Attain p b) : Attain p (a + b) :=
  ⟨_, ha.teich.mul hb.teich, ha.norm_mul hb⟩


lemma mul_nat (ha : Attain p a) (n : ℕ) : Attain p (a * n) := by
  induction n with
  | zero => simpa only [Nat.cast_zero, mul_zero] using zero p
  | succ n ih => rw [Nat.cast_succ, mul_add, mul_one]; exact ih.add ha

lemma of_point (ha : 0 ≤ a) {x : Cp p} (hx : ‖x‖ = exp (-a)) :
    Attain p a := by
  obtain ⟨y,hy,e⟩ := W.teich_exists x (by rwa [hx, Real.exp_le_one_iff, neg_nonpos])
  exact ⟨y,hy, by rwa [e]⟩

lemma sub (ha : Attain p a) (hb : Attain p b) (h : b ≤ a) : Attain p (a - b) := by
  refine of_point (x := W.ghost 0 (theta p a) / W.ghost 0 (theta p b)) (sub_nonneg.mpr h) ?_
  rw [norm_div, ha.norm, hb.norm, ← Real.exp_sub, neg_sub_neg, neg_sub]

lemma div_nat (ha : Attain p a) (n : ℕ) : Attain p (a / n) := by
  by_cases hn : n = 0
  · rw [hn, Nat.cast_zero, div_zero]; exact zero p
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (W.ghost 0 (theta p a)) (Nat.pos_of_ne_zero hn)
  refine of_point (div_nonneg ha.nonneg (Nat.cast_nonneg _)) (x := x) ?_
  apply pow_left_inj₀ (norm_nonneg _) (Real.exp_pos _).le hn |>.mp
  rw [← norm_pow, hx, ha.norm, ← Real.exp_nat_mul, mul_neg, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn)]

lemma phi_norm (ha : Attain p a) (j : ℤ) :
    ‖W.ghost 0 (W.phi j (theta p a))‖ = exp (-((p.val : ℝ) ^ j * a)) := by
  rw [W.ghost_phi, zero_add]
  exact ha.teich.ghost_norm ha.norm j

lemma phi (ha : Attain p a) (j : ℤ) : Attain p ((p.val : ℝ) ^ j * a) :=
  ⟨_, ha.teich.phi j, ha.phi_norm j⟩

lemma unit_zero (p : Nat.Primes) : IsUnit (theta p 0) := by
  rw [W.unit_ghost _ 0, (zero p).norm, neg_zero, Real.exp_zero]

lemma ghost_ne (ha : Attain p a) : W.ghost 0 (theta p a) ≠ 0 := by
  rw [← norm_pos_iff, ha.norm]
  exact Real.exp_pos _

lemma ne (ha : Attain p a) : theta p a ≠ 0 :=
  fun e => ha.ghost_ne (by rw [e, map_zero])

lemma head_ne (ha : Attain p a) : W.head (theta p a) ≠ 0 := by
  rw [ha.teich.head]; exact ha.ne

end Attain

variable {x y : Ainf p}

lemma teich_dvd (hx : W.IsTeich x) (hy : W.IsTeich y)
    (h : ‖W.ghost 0 y‖ ≤ ‖W.ghost 0 x‖) : x ∣ y := by
  obtain ⟨z,_,e⟩ := W.teich_div hx hy h
  rw [W.scalar_self] at e
  exact ⟨z,e⟩

namespace Attain

lemma assoc (ha : Attain p a) (hx : W.IsTeich x)
    (h : ‖W.ghost 0 x‖ = exp (-a)) :
    Associated (theta p a) x := by
  obtain ⟨u,hu,e⟩ := W.teich_div ha.teich hx (by rw [h, ha.norm])
  rw [W.scalar_self] at e
  have hu' : IsUnit u := by
    rw [W.unit_ghost _ 0]
    apply mul_left_cancel₀ (Real.exp_pos (-a)).ne'
    rw [mul_one]
    simpa only [map_mul, _root_.norm_mul, ha.norm] using
      (show ‖W.ghost 0 (theta p a * u)‖ = exp (-a) from e ▸ h)
  obtain ⟨u',rfl⟩ := hu'
  exact ⟨u', e.symm⟩

lemma dvd (ha : Attain p a) (hb : Attain p b) (h : a ≤ b) :
    theta p a ∣ theta p b :=
  teich_dvd ha.teich hb.teich (by rwa [ha.norm, hb.norm, Real.exp_le_exp, neg_le_neg_iff])

lemma assoc_add (ha : Attain p a) (hb : Attain p b) :
    Associated (theta p (a + b)) (theta p a * theta p b) :=
  (ha.add hb).assoc (ha.teich.mul hb.teich) (ha.norm_mul hb)


lemma assoc_phi (ha : Attain p a) (j : ℤ) :
    Associated (theta p ((p.val : ℝ) ^ j * a)) (W.phi j (theta p a)) :=
  (ha.phi j).assoc (ha.teich.phi j) (ha.phi_norm j)

lemma assoc_sub (ha : Attain p a) (hb : Attain p b) (h : b ≤ a) :
    Associated (theta p a) (theta p (a - b) * theta p b) := by
  simpa only [sub_add_cancel] using (ha.sub hb h).assoc_add hb

variable {B : Type*} [NormedCommRing B] [WBase B] [NormedAlgebra (Cp p) B]
  {k : ℕ} {y : W p B}

lemma scalar_regular (ha : Attain p a) :
    IsRegular (W.scalar B (theta p a)) :=
  W.scalar_regular_head _ ha.head_ne

lemma regular (ha : Attain p a) : IsRegular (theta p a) := by
  rw [← W.scalar_self (theta p a)]; exact ha.scalar_regular

lemma cancel_p (ha : Attain p a) (h : (p.val : Ainf p) ^ k ∣ theta p a * x) :
    (p.val : Ainf p) ^ k ∣ x := by
  rw [← W.scalar_self (theta p a)] at h
  exact W.scalar_cancel_p _ ha.head_ne _ _ h

lemma deep_scalar_mul (ha : Attain p a) :
    W.Deep k b (W.scalar B (theta p a) * y) ↔ W.Deep k (b - a) y :=
  W.deep_scalar_mul ha.teich ha.norm

lemma deep_mul (ha : Attain p a) :
    W.Deep k b (theta p a * x) ↔ W.Deep k (b - a) x := by
  rw [← W.scalar_self (theta p a)]; exact ha.deep_scalar_mul

lemma deep (ha : Attain p a) : W.Deep k a (theta p a) := by
  rw [← W.scalar_self (theta p a)]
  exact W.deep_teich ha.teich ha.norm

lemma deep_factor (ha : Attain p a) (h : W.Deep k a x) :
    ∃ z w, x = theta p a * z + (p.val : Ainf p) ^ k * w := by
  simpa only [W.scalar_self] using W.deep_factor ha.teich ha.norm h

lemma deep_factor_one (ha : Attain p a) (h : W.Deep 1 a x) :
    ∃ z w, x = z * theta p a + w * (p.val : Ainf p) := by
  obtain ⟨z,w,h⟩ := ha.deep_factor h
  exact ⟨z,w,by rw [mul_comm z, mul_comm w, h, pow_one]⟩

end Attain

variable {B : Type*} [NormedCommRing B] [WBase B] [NormedAlgebra (Cp p) B]
  {k : ℕ} {z : W p B}

lemma deep_of_lt (h : ∀ b, Attain p b → b < a → W.Deep k b z) :
    W.Deep k a z := by
  apply W.deep_of_lt
  intro b hb
  rcases le_total b 0 with h0|h0
  · exact W.deep_nonpos h0
  obtain ⟨c,hc,lo,hi⟩ := Attain.between p h0 hb
  exact (h c hc hi).mono lo.le

lemma deep_one_iff :
    W.Deep 1 a z ↔ ‖W.ghost 0 (W.head z)‖ ≤ exp (-a) := by
  rw [W.deep_succ, and_iff_left W.deep_empty]; rfl

lemma deep_one_p : W.Deep 1 a (p.val : W p B) :=
  W.deep_of_p_pow_dvd (by rw [pow_one])


lemma Attain.deep_one_theta (ha : Attain p a) :
    W.Deep 1 b (theta p a) ↔ b ≤ a := by
  rw [deep_one_iff, ha.teich.head, ha.norm, Real.exp_le_exp, neg_le_neg_iff]

lemma head_dvd_of_le (a : ℝ)
    (h : ‖W.ghost 0 (W.head y)‖ ≤ ‖W.ghost 0 (W.head x)‖) :
    ∃ c, W.Deep 1 a (y - c * x) := by
  obtain ⟨c,hc⟩ := teich_dvd (W.head_teich _) (W.head_teich _) h
  refine ⟨c, W.deep_of_p_pow_dvd ?_⟩
  have e : y - c * x = (y - W.head y) - c * (x - W.head x) := by
    rw [hc, mul_comm _ c, mul_sub, sub_sub_sub_cancel_right]
  rw [pow_one, e]
  exact dvd_sub (W.head_dvd _) (dvd_mul_of_dvd_right (W.head_dvd _) _)

/-- Totality in the first-digit rectangle. -/
lemma deep_one_total (a : ℝ) (x y : Ainf p) :
    (∃ c, W.Deep 1 a (y - c * x)) ∨ ∃ c, W.Deep 1 a (x - c * y) :=
  (le_total _ _).imp (head_dvd_of_le a) (head_dvd_of_le a)

/-- Normal form of the ideal generated by x in the first-digit rectangle. -/
lemma Attain.deep_one_normal (ha : Attain p a) (x : Ainf p) :
    ∃ b, Attain p b ∧ b ≤ a ∧ W.Deep 1 b x ∧
      ∃ c, W.Deep 1 a (theta p b - c * x) := by
  by_cases h : W.Deep 1 a x
  · exact ⟨a,ha,le_rfl,h,0, by rw [zero_mul, sub_zero]; exact ha.deep⟩
  rw [deep_one_iff, not_le] at h
  let b := -Real.log ‖W.ghost 0 (W.head x)‖
  have e : ‖W.ghost 0 (W.head x)‖ = exp (-b) := by
    rw [show -b = Real.log _ from neg_neg _, Real.exp_log ((Real.exp_pos _).trans h)]
  have hb : Attain p b := ⟨_, W.head_teich _, e⟩
  rw [e, Real.exp_lt_exp, neg_lt_neg_iff] at h
  refine ⟨b,hb,h.le, deep_one_iff.mpr e.le, head_dvd_of_le a ?_⟩
  rw [hb.teich.head, hb.norm, e]

end OAI.NumberTheory.BSD.RADCOM.Witt
