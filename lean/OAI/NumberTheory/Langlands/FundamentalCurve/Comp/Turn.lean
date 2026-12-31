module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.LongSlice
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Equal-window parameter arithmetic. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp

structure Turn (d : ℕ) (A y : ℝ) where
  n : ℕ
  step : ℚ
  q : ℚ
  a : ℚ
  qp : 0 < q
  sp : 0 ≤ step
  endpt : n * step + q = 1
  qa : q ≤ a
  margin : (q : ℝ) + A/y < a
  lap : n ≠ 0 → step + A/y < (q : ℝ)
  group : ((n+1 : ℝ) * a)^d ≤ Real.exp 3
  size : y * a ≤ 32*d*A

open Real

lemma turn {d : ℕ} {A y : ℝ} (hd : 1 ≤ (d : ℝ)) (p : 0 < A) (l : d*A ≤ y) :
    Nonempty (Turn d A y) := by
  have dp : 0 < (d : ℝ) := by linarith
  have yp := lt_of_lt_of_le (mul_pos dp p) l
  let n := ⌊y/(8*d*A)⌋₊
  let N := (n+1 : ℝ)
  have np : 0 < N := by unfold N; positivity
  have n1 : n*(8*d*A) ≤ y :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have n2 : y < N*(8*d*A) :=
    (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  let t := 1/(2*(d:ℚ)*(n+1))
  let s := (1-t)/(n+1)
  let q := s+t
  let a := q + 4*t
  have tn : 0 < t := by
    have : 0 < (d:ℚ) := by exact_mod_cast dp
    unfold t; positivity
  have sn : 0 ≤ s := by
    have : 1 ≤ (d:ℚ) := by exact_mod_cast hd
    have k : 1 ≤ 2*(d:ℚ)*(n+1) :=
      one_le_mul_of_one_le_of_one_le (by linarith) (by simp)
    have u : t ≤ 1 := by simpa only [div_one] using (one_div_le_one_div_of_le zero_lt_one k)
    exact div_nonneg (sub_nonneg.mpr u) (by positivity)
  have tp : 0 < (t : ℝ) := by exact_mod_cast tn
  have te : (t : ℝ) * (2*d*N) = 1 := by
    simp only [t]; push_cast; exact div_mul_cancel₀ _ (by positivity)
  have se : N*(s : ℝ) = 1-t := by
    simp only [s]; push_cast; exact mul_div_cancel₀ _ np.ne'
  have qa : (a : ℝ) = s + t + 4*(t : ℝ) := by unfold a q; push_cast; rfl
  have ap : 0 < (a : ℝ) := by rw [qa]; positivity
  have size : N*a ≤ 1+3/d := by
    rw [qa]
    have dt : N*t = (1/d)/2 := by
      field_simp
      linarith only [te]
    have u : (3:ℝ)/d = 3*(1/d) := by ring
    rw [u]
    linarith only [se,tp,dt,mul_pos np tp]
  refine ⟨n,s,q,a,by unfold q; positivity,sn,?_,le_add_of_nonneg_right (by positivity),?_,?_,?_,?_⟩
  · unfold q s
    field_simp
    ring
  · unfold a
    push_cast
    rw [add_lt_add_iff_left]
    apply (mul_lt_mul_iff_left₀ (show 0 < 2*d*N by positivity)).mp
    rw [mul_assoc (4:ℝ),te,mul_one,div_mul_eq_mul_div,div_lt_iff₀ yp]
    unfold N
    linarith only [n1,l,yp]
  · intro nz
    unfold q
    push_cast
    rw [add_lt_add_iff_left]
    apply (mul_lt_mul_iff_left₀ (show 0 < 2*d*N by positivity)).mp
    rw [te,div_mul_eq_mul_div,div_lt_iff₀ yp]
    have u := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ n by exact_mod_cast Nat.one_le_iff_ne_zero.mpr nz)
      (mul_pos dp p).le
    unfold N
    linarith only [u,n1,yp]
  · refine (pow_le_pow_left₀ (mul_pos np ap).le
      (size.trans (show _ ≤ exp (3/d) by rw [add_comm]; exact add_one_le_exp (3/d))) d).trans ?_
    rw [←exp_nat_mul,mul_div_cancel₀ _ dp.ne']
  · have r : N*a ≤ 4 := size.trans (by
      rw [←le_sub_iff_add_le',div_le_iff₀ dp]
      linarith)
    calc
      _ ≤ (N*(8*d*A))*a := by gcongr
      _ = N*a*(8*d*A) := by ring
      _ ≤ 4*(8*d*A) := by gcongr
      _ = _ := by ring

-- dyadic grid choice
def radius (d A x : ℝ) := log (65536 * d^2 * A / x)

lemma radii {d : ℕ} {A x y : ℝ} (h : Turn d A y) (hd : 1 ≤ (d : ℝ))
    (p : 0 < x) (l : x ≤ A) :
    ∃ k, lg k ≤ radius d A x ∧
      (3*y) * (d*((h.a : ℝ)/2^k)) < x/64 := by
  have dp : 0 < (d : ℝ) := by linarith
  have ap := p.trans_le l
  let z := 16384 * (d:ℝ)^2 * A / x
  have zp : 1 ≤ z := (one_le_div p).mpr (l.trans (le_mul_of_one_le_left ap.le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hd))))
  obtain ⟨k,b,u⟩ := exists_nat_pow_near zp (by norm_num : (1:ℝ) < 2)
  refine ⟨k+1,log_le_log (by positivity) ?_,?_⟩
  · rw [pow_succ]
    linarith only [show 65536 * (d:ℝ)^2 * A / x = 4*z by unfold z; ring,b]
  · rw [←mul_div_assoc,←mul_div_assoc,div_lt_iff₀ (by positivity)]
    have m := mul_le_mul_of_nonneg_left h.size dp.le
    have g := mul_pos (sq_pos_of_pos dp) ap
    linarith only [g,m,(div_lt_iff₀ p).mp u]

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
