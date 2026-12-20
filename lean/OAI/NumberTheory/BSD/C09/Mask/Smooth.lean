module
public import OAI.NumberTheory.BSD.Prob.Penalty.Degree
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import OAI.NumberTheory.RankCircuits.Cash.Field

/-!
# Discrete smoothing for hardening

Take n positive integer, stride 1/n²; smooth at t by averaging the n points
t + i/n², i = 1,...,n. Thus widths shift by at most 1/n. If the pointwise
error is bounded by a constant plus h times a difference of a monotone
function across an interval of length h ≤ 1/n², then smoothing telescopes
the difference.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.Hardening

def point (n : ℕ) (t : ℝ) (i : ℕ) : ℝ :=
  t + (i : ℝ) * (1 / (n : ℝ)^2)

def smooth (n : ℕ) (t : ℝ) (f : ℝ → ℝ) : ℝ :=
  (∑ i ∈ Finset.range n, f (point n t (i+1))) / (n : ℝ)

variable {n i : ℕ} {t : ℝ} {f g : ℝ → ℝ}

lemma smooth_congr (n : ℕ) (t : ℝ) (h : ∀ x, f x = g x) :
    smooth n t f = smooth n t g := by rw [funext h]

lemma point_gap (hn : 0 < n) (hi : i ≤ n) :
    0 ≤ point n t i - t ∧ point n t i - t ≤ 1 / (n : ℝ) := by
  unfold point
  constructor <;> cash

lemma smooth_const (hn : 0 < n) (t c : ℝ) : smooth n t (fun _ => c) = c := by
  rw [smooth,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  cash

private lemma abs_smooth_sub_le (hn : 0 < n) (e : ℕ → ℝ)
    (he : ∀ i, i < n → |f (point n t (i+1)) - g (point n t (i+1))| ≤ e i) :
    |smooth n t f - smooth n t g| ≤ (∑ i ∈ Finset.range n, e i) / (n : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold smooth
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hn']
  exact div_le_div_of_nonneg_right
    ((Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i hi =>
      he i (Finset.mem_range.mp hi))) hn'.le

lemma smooth_bound (hn : 0 < n) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ x, t ≤ x → |f t - f x| ≤ K * (x - t)) :
    |f t - smooth n t f| ≤ K / (n : ℝ) := by
  rw [← smooth_const hn t (f t)]
  refine le_trans (abs_smooth_sub_le hn (fun _ => K / (n : ℝ)) ?_) ?_
  · intro i hi
    obtain ⟨hl,hu⟩ := point_gap (t:=t) (i:=i+1) hn hi
    exact (h _ (sub_nonneg.mp hl)).trans (by cash)
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    cash

lemma smooth_telescope (hn : 0 < n) {h K B : ℝ} (hh : 0 ≤ h)
    (hs : h ≤ 1 / (n : ℝ)^2) (hK : 0 ≤ K) (r : ℝ → ℝ)
    (hr : Monotone r) (hb : ∀ x, 0 ≤ r x ∧ r x ≤ B)
    (hp : ∀ x, x ≤ t + 1 → |f x - g x| ≤ h * (r x - r (x-h)) + K * h^2) :
    |smooth n t f - smooth n t g| ≤ h * ((B+K) / (n : ℝ)) := by
  refine le_trans (abs_smooth_sub_le hn
    (fun i => h * (r (point n t (i+1)) - r (point n t i)) + K * h^2) ?_) ?_
  · intro i hi
    have hu := (point_gap (t:=t) (i:=i+1) hn hi).2
    have hl : r (point n t i) ≤ r (point n t (i+1)-h) := by
      apply hr
      unfold point
      cash only [hs]
    exact (hp _ (by cash only [hn,hu])).trans (by cash only [hl,hh])
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_range_sub (fun i => r (point n t i)), Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right (by exact_mod_cast hn)]
    have hnh : (n : ℝ)*h ≤ 1 := by cash
    cash only [hn,hh,hnh,hK,(hb (point n t 0)).1,(hb (point n t n)).2]

end OAI.NumberTheory.BSD.Hardening

namespace OAI.NumberTheory.BSD

def Hardening.K (B : ℝ) : ℝ := B + (3*B + B^2)

lemma Hardening.K_nonneg {B : ℝ} (h : 0 ≤ B) : 0 ≤ Hardening.K B := by
  unfold Hardening.K
  positivity

namespace Degree

open HeckeWeil.AR
variable {L : Type*} [RankLat L] (D : Degree L)

structure Thin (J : L) (h : ℝ) : Prop where
  reg : D.reg J
  len : 1 - h^2 ≤ len J
  cost : -D.d J ≤ h + h^2
  zero : D.callOn J (-h) = 0

def smoothPressure (X : L) (n : ℕ) (t : ℝ) (p : Penalty L) : ℝ :=
  Hardening.smooth n t fun t' => D.pressureBetween ⊥ X t' p

theorem smoothPressure_bound (X : L) {n : ℕ} (hn : 0 < n) (t : ℝ) (p : Penalty L) :
    |D.pressureBetween ⊥ X t p - D.smoothPressure X n t p| ≤
      len (⊤ : L) / (n : ℝ) := by
  refine Hardening.smooth_bound (f:=fun x => D.pressureBetween ⊥ X x p) hn (len_nonneg _) ?_
  intro t' htt
  apply abs_sub_le_iff.mpr
  constructor
  · rw [sub_le_iff_le_add]
    apply D.pressureBetween_le D.reg_bot bot_le
    intro x hx _ hX
    have h := D.le_pressureBetween D.reg_bot hx bot_le hX t' p
    rw [len_bot] at h ⊢
    cash only [h,htt,len_nonneg x,len_nonneg (⊤ : L)]
  · rw [sub_le_iff_le_add]
    apply D.pressureBetween_le D.reg_bot bot_le
    intro x hx _ hX
    have h := D.le_pressureBetween D.reg_bot hx bot_le hX t p
    rw [len_bot] at h ⊢
    cash only [h,htt,len_mono (show x ≤ ⊤ from le_top)]

end Degree
end OAI.NumberTheory.BSD
