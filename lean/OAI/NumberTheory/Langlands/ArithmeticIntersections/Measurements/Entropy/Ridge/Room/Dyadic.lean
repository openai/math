module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge.Length
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge.Allowance
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge.Room.Increment

/-!
# Telescoping the dyadic comparison
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge.Room

open Filter
open scoped Topology

/-- Telescoping down to zero at a finite width. -/
private theorem tiny_bound (f : ℝ → ℝ)
    (step : ∀ v, 0 < v → v ≤ 1 → f (2*v) ≤ f v)
    (c : ℝ) (bound : ∀ v, 0 < v → f v ≤ c*v^2)
    (v : ℝ) (hv : 0 < v) (hst : v ≤ 1) :
    f v ≤ 0 := by
  have hb : Tendsto (fun n : ℕ => c * (v / 2^n)^2) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => v / 2^n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    simpa using (h.pow 2).const_mul c
  refine ge_of_tendsto hb <| Eventually.of_forall fun n => ?_
  refine le_trans ?_ (bound _ (by positivity))
  induction n with
  | zero => simp
  | succ n ih =>
    refine ih.trans ?_
    have e : v / 2 ^ n = 2 * (v / 2 ^ (n+1)) := by rw [pow_succ]; field_simp
    rw [e]
    exact step _ (by positivity) ((div_le_self hv.le (one_le_pow₀ one_le_two)).trans hst)


private theorem telescope
    (f : ℝ → ℕ → ℝ) (b : ℝ → ℕ → ℝ) (B : ℝ → ℝ)
    (lim : ∀ v, 0 < v → Tendsto (b v) atTop (𝓝 (B v)))
    (base : ∀ v, 0 < v → v ≤ 1 → ∃ M : ℕ → ℕ, Tendsto M atTop atTop ∧
      ∀ᶠ n in atTop, f v (M n) ≤ b v n)
    (step : ∀ v, 0 < v → ∃ M : ℕ → ℕ, Tendsto M atTop atTop ∧
      ∀ᶠ n in atTop, f (2*v) (M n) - b (2*v) n ≤ f v (M n) - b v n)
    (cofinal : ∀ v, 0 < v → ∀ (M : ℕ → ℕ), Tendsto M atTop atTop →
      ∀ (g : ℕ → ℝ), Tendsto g atTop (𝓝 (B v)) →
      (∀ᶠ n in atTop, f v (M n) ≤ g n) → ∀ N, 0 < N → f v N ≤ B v)
    (v : ℝ) (hv : 0 < v) :
    ∀ N, 0 < N → f v N ≤ B v := by
  obtain ⟨j,h⟩ := pow_unbounded_of_one_lt v one_lt_two
  induction j generalizing v with
  | zero =>
    rw [pow_zero] at h
    obtain ⟨M,hM,hf⟩ := base v hv h.le
    exact cofinal v hv M hM _ (lim v hv) hf

  | succ j ih =>
    rw [pow_succ] at h
    have hw : 0 < v/2 := by positivity
    obtain ⟨M,hM,hf⟩ := step _ hw
    refine cofinal v hv M hM (fun n => B (v/2) - b (v/2) n + b v n) ?_ ?_
    · simpa using (((lim _ hw).const_sub (B (v/2))).add (lim _ hv))
    · filter_upwards [hf, hM.eventually (eventually_gt_atTop 0)] with n hi hm
      rw [show 2*(v/2) = v by ring] at hi
      linarith [ih _ hw ((div_lt_iff₀ zero_lt_two).mpr h) _ hm]


open Real (log exp)

variable (R : Room)
  {P L j r : ℕ} (hP : P = 2 ∨ P = 3) (hr : 0 < r)
  (broad : R.h = 2*R.l)
  {z T : ℝ} (hz : |z| ≤ 3) (hT : 0 ≤ T) (ht : T ≤ 0.61)

include hP hr broad hz hT ht

private theorem residual_step (hL : 0 < L) {k : ℝ} (hk : 0 ≤ k)
    {v D₀ G : ℝ} (hv : 0 < v)
    (hG : G ≤ v^2) (hD : 0 ≤ D₀)
    (cost : (v ≤ cutoff R.C ∧ D₀ ≤ R.C * L * budget v) ∨
         (cutoff R.C ≤ v ∧ D₀ ≤ R.C * k * budget v))
    {n t : ℕ} (hn : r ≤ n)
    (step : Perturb R.S.pack R.d R.l R.u P r L n t
      (budget v) (L * exp (-budget v)) D₀ G) :
    let f (w : ℝ) := R.J (L*r) z T (P^(L*n+t)) (w^2)
    let b (w : ℝ) := 8*L*R.J r z (T+0.01) (P^n) (w^2/8) +
      allowance R.d R.C (L*r:ℕ) k w
    f (2*v) - b (2*v) ≤ f v - b v := by
  have hm : (L:ℝ) ≤ (L*r:ℕ) := by exact_mod_cast Nat.le_mul_of_pos_right _ hr
  have h₁ := R.J_increment hP hL hr hn broad (sq_nonneg v)
    (budget_cost hv) (budget_error hv) hG hD step hz hT ht

  dsimp only at h₁ ⊢
  rw [show (2*v)^2/8 = v^2/2 by ring, show (2*v)^2 = 4*v^2 by ring]
  linear_combination h₁ +
    allowance_step R.hd R.hC (Nat.cast_nonneg _) hm hk hv cost

/-- Telescoped comparison, plain k=L, marked k=1. -/
theorem J_compare (hj : 0 < j) (eqn : L = P^j) (k : ℝ)
    (mode : k = L ∨ P = 2 ∧ r = 1 ∧ k = 1)
    (B : ℝ → ℝ)
    (low : ∀ s, 0 ≤ s → ∀ N, 0 < N → R.J r z (T+0.01) N s ≤ B s)
    {v : ℝ} (hv : 0 < v) {N : ℕ} (hn : 0 < N) :
    R.J (L*r) z T N (v^2) ≤ 8*L*B (v^2/8) + allowance R.d R.C (L*r:ℕ) k v := by
  have hp : 1 < P := by omega
  have hp0 : 0 < P := by omega
  have hL : 0 < L := eqn ▸ pow_pos hp0 j
  have hk : 0 ≤ k := by rcases mode with h|⟨_,_,h⟩ <;> rw [h] <;> positivity
  have hc := R.Cp
  have hm := mul_pos hL hr
  let M (t n : ℕ) := P^(L*n+t)
  have hM (t : ℕ) : Tendsto (M t) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hp).comp <|
      tendsto_atTop_mono (f := fun n => n)
        (fun n => (Nat.le_mul_of_pos_left n hL).trans (Nat.le_add_right ..)) tendsto_id

  let f (v : ℝ) (N : ℕ) := R.J (L*r) z T N (v^2)
  let b (v : ℝ) (n : ℕ) := 8*L*R.J r z (T+0.01) (P^n) (v^2/8) +
    allowance R.d R.C (L*r:ℕ) k v
  have plain (w : ℝ) (hw : 0 < w) (hw' : w ≤ cutoff R.C ∨ k = L) (n : ℕ) (hn : r ≤ n) :
      f (2*w) (M 0 n) - b (2*w) n ≤ f w (M 0 n) - b w n := by
    have hcost :
        (w ≤ cutoff R.C ∧ R.C * L * budget w ≤ R.C * L * budget w) ∨
        (cutoff R.C ≤ w ∧ R.C * L * budget w ≤ R.C * k * budget w) := by
      rcases le_total w (cutoff R.C) with hlo|hhi
      · exact .inl ⟨hlo, le_rfl⟩
      rcases hw' with hlo|eq
      · exact .inl ⟨hlo, le_rfl⟩
      · exact .inr ⟨hhi, by rw [eq]⟩
    have hb : 0 ≤ budget w := le_trans (by norm_num) (budget_ge hw)
    refine R.residual_step hP hr broad hz hT ht hL hk hw
      (sq_nonneg _) (by positivity) hcost hn ?_
    rw [eqn]
    exact R.S.plain R.hl R.hu (budget_ge hw) hP hr hj hn

  choose wlim hwlim tend using fun (w : ℝ) =>
    R.J_tendsto_pow hr (by linarith) (by positivity) hp0 (low (w^2/8) (by positivity))
  refine (telescope f b
    (fun x => 8*L*wlim x + allowance R.d R.C (L*r:ℕ) k x)
    (fun x _ => ((tend x).const_mul _).add_const _) ?base ?step ?cofinal v hv N hn).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hwlim _) (by positivity)) le_rfl)
  case base =>
    intro w hw hw1
    refine ⟨M 0, hM 0, ?_⟩
    filter_upwards [eventually_ge_atTop r] with n hnr
    rw [← sub_nonpos]
    refine tiny_bound (fun x => f x (M 0 n) - b x n)
      (fun x hx hx1 => plain x hx (.inl (hx1.trans (cutoff_ge R.hC))) n hnr)
      (T * R.d * log (M 0 n)) ?_ w hw hw1
    intro x hx
    have hb : 0 ≤ b x n := by
      apply add_nonneg
      · apply mul_nonneg (by positivity)
        exact R.J_nonneg hr (by linarith) (pow_pos hp0 _) hP
          (by linarith [log_P hP]) (pow_dvd_pow _ hnr) (by positivity)
      · exact allowance_nonneg R.hd R.hC (by positivity) hk hx.le
    refine (sub_le_self _ hb).trans ?_
    rw [show T * R.d * log (M 0 n) * x^2 = T * (x^2 * (R.d * log (M 0 n))) by ring]
    exact R.J_small hm hT (pow_pos hp0 _) (sq_nonneg _)

  case step =>
    intro w hw
    by_cases hlo : w ≤ cutoff R.C ∨ k = L
    · exact ⟨M 0, hM 0, (eventually_ge_atTop r).mono (plain w hw hlo)⟩
    push Not at hlo
    obtain ⟨hP2,h1,hk1⟩ := mode.resolve_left hlo.2
    obtain ⟨t,pert⟩ := R.S.marked R.hl R.hu (budget_ge hw) hj
    refine ⟨M t,hM _,?_⟩
    filter_upwards [eventually_ge_atTop r, pert] with n hnr step
    refine R.residual_step hP hr broad hz hT ht hL hk hw (budget_pay R.hC hlo.1.le)
      hc.le (.inr ⟨hlo.1.le,?_⟩) hnr ?_
    · rw [hk1, mul_one]
      exact le_mul_of_one_le_right hc.le (by linarith [budget_ge hw])
    · rw [eqn, hP2, h1]
      exact step
  case cofinal =>
    intro _ _ _ h _ hg hf _ hN
    exact R.J_le_of_cofinal hm hT hN (sq_nonneg _) h hg hf

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge.Room

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge.Room

open Real (log exp)

variable (R : Room)

theorem A_pos : 0 < A R.d R.C := zero_lt_one.trans_le (A_one R.hd R.hC)

theorem allowance_le {m k v : ℝ} (hm : 0 ≤ m) (hv : 0 ≤ v) :
    allowance R.d R.C m k v ≤ A R.d R.C * (m + k*v^3) := by
  unfold allowance
  have : v/(1+v) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_of_le_one_right hm this) le_rfl)
    R.A_pos.le

variable (broad : R.h = 2*R.l)
include broad

theorem B_one {x y : ℝ} (hx : -4 ≤ x) (hxy : x < y)
    (ht : y-x ≤ 0.62) {N : ℕ} (hn : 0 < N) {s : ℝ} (hs : 0 ≤ s) :
    R.B 1 x y N s ≤ A R.d R.C := by
  have V := R.valid one_pos hxy hn
  rw [broad] at V
  obtain ⟨Y,hy,he,hg⟩ := R.S.init V
    (by rw [R.log_freq one_pos]; exact ht.trans_lt (lt_trans (by norm_num) log2_lo))
  rw [← broad] at hy
  rw [R.log_freq one_pos] at he
  have he' : R.D 1 x y N Y ≤ 0 := by
    unfold D
    norm_num
    linarith
  have eu : R.u * (R.C / R.freq 1 x) = R.C * exp (-x) := by
    have hu := R.hu
    rw [freq, Real.exp_neg]
    push_cast
    field_simp

  have hg₂ := mul_le_mul_of_nonneg_left hg R.hu.le
  have ee := R.diff_freq one_pos x y
  simp only [Nat.cast_one, one_mul] at ee
  rw [mul_add, ← mul_assoc, ee, eu] at hg₂
  have hp := R.p_nonneg hxy
  have hc := R.Cp
  refine (R.B_le one_pos hxy hn hs hy).trans ?_
  calc
    _ ≤ R.p x y * 1 + R.C*100 := by
      unfold F
      have ht' : y-x ≤ 1 := by linarith
      linear_combination hg₂ + R.C * exp_le hx + s * he' + R.p x y * (he + ht')
    _ ≤ 10^5 * R.d * R.C := by
      have := mul_le_mul_of_nonneg_right R.hd hc.le
      linarith [R.p_le (y := y) hx, R.hC]
    _ ≤ _ := A_lower R.hd R.hC

variable {z T : ℝ} (hz : |z| ≤ 3) (hT : 0 ≤ T)
include hz hT

theorem J_pow_two (ht : T ≤ 0.61) {i : ℕ} (hi : 0 < i)
    (s : ℝ) (hs : 0 ≤ s) (N : ℕ) (hn : 0 < N) :
    R.J (2^i) z T N s ≤ A R.d R.C * (9*2^i + Real.sqrt s ^ 3) := by
  have hA := R.A_pos
  obtain (rfl | hs) := hs.eq_or_lt
  · exact (R.J_small (by positivity) hT hn le_rfl).trans (by rw [zero_mul,mul_zero]; positivity)
  have hl (t : ℝ) (ht' : 0 ≤ t) (n : ℕ) (hn : 0 < n) :
      R.J 1 z (T+0.01) n t ≤ A R.d R.C := by

    refine le_trans ?_ (mul_le_of_le_one_left hA.le (show T+0.01 ≤ 1 by linarith))
    refine R.J_le_of_uniform one_pos (by positivity) hn ht' ?_
    rw [abs_le] at hz
    rintro x ⟨_,_⟩
    exact R.B_one broad (by linarith) (by linarith) (by linarith) hn ht'
  have h := R.J_compare (.inl rfl) one_pos broad hz hT ht hi rfl
    1 (.inr ⟨rfl,rfl,rfl⟩) (fun _ => A R.d R.C) hl (Real.sqrt_pos.2 hs) hn
  rw [mul_one, Real.sq_sqrt hs.le] at h
  push_cast at h
  refine h.trans ((add_le_add le_rfl (R.allowance_le (by positivity) (by positivity))).trans ?_)
  exact le_of_eq (by ring)

theorem J_pow_three_two (ht : T ≤ 0.60) {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    {s : ℝ} (hs : 0 < s)
    (hsi : Real.sqrt s ^ 3 ≤ 2^i)
    (N : ℕ) (hn : 0 < N) :
    R.J (3^j * 2^i) z T N s ≤
      82 * A R.d R.C * (3^j * 2^i) := by
  have low := R.J_pow_two broad hz (show 0 ≤ T+0.01 by linarith) (by linarith) hi
  have h := R.J_compare (.inr rfl) (by positivity) broad hz hT (by linarith) hj rfl
    _ (.inl rfl) _ low (Real.sqrt_pos.2 hs) hn
  rw [Real.sq_sqrt hs.le] at h

  push_cast at h
  refine h.trans ((add_le_add le_rfl (R.allowance_le (by positivity) (by positivity))).trans ?_)
  have hA := R.A_pos
  have hsmall : Real.sqrt (s/8) ^ 3 ≤ 2^i := by
    refine le_trans ?_ hsi
    gcongr
    linarith
  linear_combination (3^j*A R.d R.C) * (8*hsmall+hsi)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge.Room
