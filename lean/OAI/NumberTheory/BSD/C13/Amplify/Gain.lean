module

public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Ring.Pow
import OAI.NumberTheory.BSD.C13.CashRat

noncomputable section

namespace OAI.NumberTheory.BSD.C13

open scoped BSD.CashRat

@[expose] public section

/-- Sufficient numerical hypotheses for one pairwise step of amplification.
Old widths (x,w), new widths (y,z); auxiliary widths b and w+h.
All vertical widths are at least α, all horizontal widths at least γ. -/
def GainStep (ν α γ : ℝ) (x w y z : ℚ) : Prop :=
  ∃ b h : ℚ, α ≤ b ∧ γ ≤ w ∧ b < x ∧ 0 < h ∧
    2 * y = x + b ∧ z = w + 5 * h ∧
    (w:ℝ) * (w + h) < ν * b * h

/-- Width-change condition. Allows any number of steps (including zero)
with total normalized loss across all d pairs ≤ 2. The widths along the
path are indexed *backwards*: index 0 is the destination (a',c').
For use assume 0<ν and 0<a,c. -/
def Gain (d : ℕ) (ν : ℝ) (a c a' c' : ℚ) : Prop :=
  min (a:ℝ) (c/ν) ≤ a' ∧ c ≤ c' ∧
    ∃ (n : ℕ) (x w : ℕ → ℚ),
      x n = a ∧ w n = c ∧ x 0 = a' ∧ w 0 = c' ∧
      (∀ i < n, GainStep ν (min a (c/ν)) c (x (i+1)) (w (i+1)) (x i) (w i)) ∧
      (2 ^ n * (a':ℝ) * c') ^ d ≤ 2 * ((a:ℝ) * c) ^ d

namespace Gain

variable {d : ℕ} {ν : ℝ} {a c a' c' : ℚ}

theorem refl (ha : 0 < a) (hc : 0 < c) : Gain d ν a c a c := by
  refine ⟨min_le_left _ _, le_rfl, 0, fun _ => a, fun _ => c, rfl, rfl, rfl, rfl,
    fun i hi => False.elim (Nat.not_lt_zero _ hi), ?_⟩
  rw [pow_zero, one_mul]
  have : 0 ≤ ((a:ℝ) * c) ^ d := by positivity
  cash

theorem pos (hg : Gain d ν a c a' c') (hν : 0 < ν) (ha : 0 < a) (hc : 0 < c) :
    0 < a' ∧ 0 < c' := by
  exact ⟨by cash [hg.1] over ℝ, hc.trans_le hg.2.1⟩

end Gain
end

namespace Gain

variable {d : ℕ} {ν : ℝ} {a c : ℚ}

private theorem loss (d : ℕ) (hd : 0 < d) {s t u v : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hu : (1 - (1/5) / d) * s ≤ u)
    (hv : (1 - (1/5) / d) * t ≤ v) :
    (s * t) ^ d ≤ 2 * (u * v) ^ d := by
  let z : ℝ := 1 - (1/5) / d
  have hz : 4/5 ≤ z ^ d := by
    have : -2 ≤ -((1/5 : ℝ) / d) := by cash
    rw [show z = _ from sub_eq_add_neg _ _]
    apply le_trans _ (one_add_mul_le_pow this d)
    cash
  have hz' : 0 ≤ z := by cash
  have u1 : z ^ d * s ^ d ≤ u ^ d := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hu d
  have v1 : z ^ d * t ^ d ≤ v ^ d := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hv d
  rw [mul_pow, mul_pow]
  have u' : (4/5) * s ^ d ≤ u ^ d :=
    (mul_le_mul_of_nonneg_right hz (by positivity)).trans u1
  have v' : (4/5) * t ^ d ≤ v ^ d :=
    (mul_le_mul_of_nonneg_right hz (by positivity)).trans v1
  cash only [u', v', hs, ht]

/- We use widths xᵢ = D·2ⁱ + L·(3/2)ⁱ and wᵢ = c + M/(3/2)ⁱ − M/(3/2)ⁿ.
Then b = 2xᵢ − xᵢ₊₁ and h = (wᵢ − wᵢ₊₁)/5 satisfy b·h = L·M/30. -/

private def s (i : ℕ) : ℚ := (3/2)^i
private def x (D L : ℚ) (i : ℕ) : ℚ := D * 2^i + L * s i
private def w (c M : ℚ) (n i : ℕ) : ℚ := c + M / s i - M / s n

private theorem s_ge (i) : 1 ≤ s i := one_le_pow₀ (by norm_num)
private theorem s_pos (i) : 0 < s i := lt_of_lt_of_le zero_lt_one (s_ge i)

private theorem w_bounds {c M : ℚ} (hM : 0 < M) {n i : ℕ} (hi : i ≤ n) :
    c ≤ w c M n i ∧ w c M n i ≤ c + M := by
  have : s i ≤ s n := pow_le_pow_right₀ (by norm_num) hi
  unfold w
  constructor
  · cash [div_le_div_of_nonneg_left hM.le (s_pos i) this]
  · cash [s_ge i]

private theorem path_step
    {D L M : ℚ} (hD : 0 < D) (hL : 0 < L) (hM : 0 < M)
    (hM' : M ≤ c) (hL' : (c : ℝ)/ν ≤ L/2)
    (hmul : (2 * (c:ℝ))^2 < ν * ((L:ℝ) * M / 30))
    (a : ℚ) (n i : ℕ) (hi : i < n) :
    GainStep ν (min (a:ℝ) (c/ν)) c (x D L (i+1)) (w c M n (i+1)) (x D L i) (w c M n i) := by
  let b := L * s i / 2
  let h := M / s i / 15
  have hs : s (i+1) = s i * (3/2) := pow_succ _ _
  have hs' := s_ge i
  have ei : 2 * x D L i = x D L (i+1) + b := by
    rw [x,x,pow_succ,hs]; dsimp [b]; ring
  have fi : w c M n i = w c M n (i+1) + 5 * h := by
    rw [w,w,hs,div_mul_eq_div_div]; dsimp [h]; ring
  have hh : 0 < h := by cash only [hs',hM]
  have ⟨lo, up⟩ := w_bounds (c := c) hM (i := i+1) hi
  refine ⟨b,h, (min_le_right ..).trans ?_, by exact_mod_cast lo, ?_, hh, ei, fi, ?_⟩
  · exact hL'.trans (by cash only [hs', hL])
  · rw [x,hs]
    cash only [hs', hD, hL]

  · have eq : (b:ℝ) * h = (L:ℝ) * M / 30 := by
      dsimp [b,h]; push_cast
      have : (s i:ℝ) ≠ 0 := by exact_mod_cast (s_pos i).ne'
      field_simp
      ring
    rw [mul_assoc, eq]
    apply lt_of_le_of_lt _ hmul
    cash -zeta only [up, lo, fi, hh, (w_bounds (c:=c) hM hi.le).2, hM, hM']

private theorem vertical_params (hd : 0 < d)
    (a L : ℚ) (hL : 0 < L) (ha : 10 * d * L ≤ a) :
    ∃ (n : ℕ) (D : ℚ), 0 < D ∧ x D L n = a ∧
      10 * d * L ≤ x D L 0 ∧ x D L 0 ≤ 21 * d * L ∧
      (1 - (1/5) / d) * (2 ^ n * x D L 0) ≤ a := by
  obtain ⟨n,lo,up⟩ := exists_nat_pow_near (show 1 ≤ a / (10 * d * L) from
    (one_le_div (by positivity)).mpr ha) (by norm_num : (1:ℚ)<2)
  rw [pow_succ] at up
  let K := a / 2 ^ n
  have kr : K * 2 ^ n = a := div_mul_cancel₀ _ (by positivity)
  have lo' : 10 * d * L ≤ K := by
    rw [le_div_iff₀ (by positivity)] at lo; apply (le_div_iff₀ (by positivity)).mpr
    rwa [mul_comm]
  have up' : K ≤ 20 * d * L := by
    rw [div_lt_iff₀ (by positivity)] at up; apply (div_le_iff₀ (by positivity)).mpr
    exact up.le.trans_eq (by ring)
  let e := L * s n / 2 ^ n
  have e0 : 0 ≤ e := by have := s_pos n; unfold e; positivity
  have eL : e ≤ L := by
    apply (div_le_iff₀ (by positivity)).mpr
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) n) hL.le
  have x0 : x (K-e) L 0 = K-e+L := by simp [x,s]
  refine ⟨n, K-e, ?_, ?_, ?_, ?_, ?_⟩
  · cash -zeta only [lo', hd, eL, hL]
  · rw [x, sub_mul, kr]
    rw [show e * 2 ^ n = L * s n from div_mul_cancel₀ _ (by positivity)]
    ring
  · rw [x0]; cash -zeta only [eL, lo']
  · rw [x0]; cash -zeta only [up', hL, hd, e0]
  · rw [x0, ← kr, mul_comm (2 ^ n), ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    cash -zeta only [hd, e0, eL, lo']

private theorem LM (hd : 0 < d) (hν : 0 < ν) (hc : 0 < c) :
    ∃ (L M : ℚ), 0 < L ∧ 0 < M ∧ M = c / (5*d) ∧
      (1000:ℝ) * d * c ≤ ν * L ∧ ν * L ≤ 1100 * d * c ∧
      (c:ℝ)/ν ≤ (L:ℝ)/2 ∧ (2 * (c:ℝ))^2 < ν * ((L:ℝ) * M / 30) := by
  obtain ⟨L, lo, hi⟩ := exists_rat_btwn (show 1000 * d * c / ν < 1100 * d * c / ν by cash)
  have hL : 0 < L := by
    exact_mod_cast (show (0:ℝ) < L from lt_trans (by positivity) lo)
  rw [div_lt_iff₀ hν, mul_comm _ ν] at lo
  rw [lt_div_iff₀ hν, mul_comm _ ν] at hi
  refine ⟨L, c/(5*d), hL, by positivity, rfl, lo.le, hi.le,
    by rw [div_le_iff₀ hν]; cash, ?_⟩
  push_cast
  have : 0 < (d:ℝ) := by positivity
  field_simp
  cash

/-- Existence of amplified widths from an arbitrarily large input vertical width.
The output vertical width stays controlled by a polynomial in d times c / ν. -/
public theorem exists_widths (hd : 0 < d) (hν : 0 < ν) (hc : 0 < c)
    (ha : (40000:ℝ) * d^2 * c ≤ ν * a) :
    ∃ a' c', Gain d ν a c a' c' ∧
      (10000:ℝ) * d^2 * c ≤ ν * a' ∧ ν * a' ≤ 40000 * d^2 * c ∧
      c ≤ c' ∧ c' ≤ 2*c := by
  obtain ⟨L,M,hL,hM,meq,lo,hi,hL',hmul⟩ := LM hd hν hc
  have hM' : M ≤ c := by cash only [hc, hd, meq]
  obtain ⟨n,D,hD,xe,xl,xu,xrate⟩ := vertical_params hd a L hL (by
    cash only [ha,hi,hν,hc,hd] over ℝ)
  obtain ⟨wl, wu⟩ := w_bounds (c:=c) hM (Nat.zero_le n)
  refine ⟨x D L 0, w c M n 0, ?_, ?_, ?_, wl, wu.trans (by cash only [hM'])⟩
  · refine ⟨(min_le_right _ _).trans (hL'.trans (by cash only [xl,hL,hd])),
      wl, n, x D L, w c M n, xe, by simp [w], rfl, rfl,
      path_step hD hL hM hM' hL' hmul a n, ?_⟩
    have xpos : 0 < x D L 0 := lt_of_lt_of_le (by positivity) xl
    apply loss d hd (by positivity) (by exact_mod_cast lt_of_lt_of_le hc wl)
    · have h : _ ≤ (a:ℝ) := Rat.cast_le.mpr xrate
      push_cast at h; exact h
    · cash only [meq,wl,wu,hd]
  · cash only [xl, lo, hν, hd]
  · cash only [xu, hi, hν, hd, hc]

end Gain

end OAI.NumberTheory.BSD.C13
