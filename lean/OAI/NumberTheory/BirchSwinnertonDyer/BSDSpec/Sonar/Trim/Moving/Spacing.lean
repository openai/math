module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Moving.Moving
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Choir.Time

/-!
# Spacing and covariance bounds
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Moving

open Set MeasureTheory Filter Choir
open scoped Topology

structure Range (P : Profile) (J : ℝ) (q : Pitch) : Prop where
  sp : Spacing P J
  valid : q.Valid

structure Regime (P : Profile) (J : ℝ) (q : Pitch) : Prop extends Range P J q where
  depth : 8*J ≤ q.D

variable {P : Profile} {J : ℝ} {q : Pitch}

theorem Spacing.j_pos (h : Spacing P J) : 0 < J := lt_of_lt_of_le zero_lt_one h.1

namespace Range

variable (H : Range P J q)
include H

theorem upper : (N J q:ℝ) ≤ q.D / (4*J) := by
  have := H.sp.j_pos
  have := H.valid.D_pos
  exact Nat.floor_le (by positivity)

theorem pos_mem {i : ℤ} (hi : |i| ≤ N J q) : pos J q i ∈ q.range := by
  have hai : |(i:ℝ)| ≤ _ := (show |(i:ℝ)| ≤ (N J q:ℝ) by exact_mod_cast hi).trans H.upper
  have hj := H.sp.j_pos
  have hw := H.valid.w_pos
  have b : |i*J/q.w| ≤ q.L/4 := by
    rw [abs_div, abs_mul, abs_of_pos hj, abs_of_pos hw, div_le_iff₀ hw]
    rw [le_div_iff₀ (by positivity), Pitch.D] at hai
    linarith
  rw [abs_le] at b
  unfold pos
  constructor <;> linarith [H.valid.L_pos]

theorem test_pos (a b : Fin (N J q)) :
    pos J q ((a.val:ℤ) - b.val) ∈ q.range :=
  H.pos_mem (by rw [abs_le]; omega)

theorem lower (h : 0 < N J q) : q.D ≤ 8*J * (N J q:ℝ) := by
  have b : q.D/(4*J) ≤ (N J q:ℝ)*2 := (Nat.lt_floor_add_one _).le.trans
    (by change (N J q:ℝ) + 1 ≤ _; linarith [show (1:ℝ) ≤ (N J q:ℝ) by exact_mod_cast h])
  have := H.sp.j_pos
  rw [div_le_iff₀ (by positivity)] at b
  linarith

theorem N_le : (N J q:ℝ) ≤ q.D :=
  H.upper.trans (div_le_self H.valid.D_pos.le (by linarith [H.sp.1]))

end Range

theorem Regime.N_nat (H : Regime P J q) : 0 < N J q := by
  have := H.sp.j_pos
  refine Nat.floor_pos.mpr ((le_div_iff₀ (by positivity)).mpr ?_)
  linarith [H.depth]

theorem Regime.N_pos (H : Regime P J q) : 0 < (N J q:ℝ) := Nat.cast_pos.mpr H.N_nat

theorem Regime.N_ne (H : Regime P J q) : NeZero (N J q) := ⟨H.N_nat.ne'⟩

theorem Regime.D_le (H : Regime P J q) : q.D ≤ 8*J * (N J q:ℝ) := H.lower H.N_nat

private def spread (J : ℝ) := J^2/100

private lemma broad (H : Spacing P J) : 0 < spread J := by
  unfold spread
  have := H.j_pos
  positivity

private def cost (J t : ℝ) := (t^2)^2 - spread J ^ 2

private theorem cost_avg (H : Spacing P J) :
    Integrable (fun t => cost J t * P.p t ^ 2) ∧ (∫ t, cost J t * P.p t ^ 2) ≤ 0 := by
  have m : Integrable (fun t => P.p t ^ 2) := by
    by_contra h
    have := P.p_norm
    rw [integral_undef h] at this
    norm_num at this
  have n' : Integrable (fun t => (t^2)^2 * P.p t) := by
    rw [← integrable_norm_iff (by fun_prop)]
    simpa only [pow_mul, norm_mul, norm_pow] using P.p.integrable_pow_mul volume (2*2)
  have n : Integrable (fun t => (t^2)^2 * P.p t ^ 2) := by
    simpa [mul_assoc,sq] using n'.mul_bdd P.p.continuous.aestronglyMeasurable
      (.of_forall (P.p.norm_le_seminorm ℝ))
  simp only [cost, sub_mul]
  refine ⟨n.sub (m.const_mul _), ?_⟩
  rw [integral_sub n (m.const_mul _), integral_const_mul, P.p_norm, mul_one,
    sub_nonpos]
  refine (Real.sqrt_le_iff.mp ?_).2
  simp only [← mul_pow, spread]
  linarith [H.2]

variable (H : Regime P J q)
include H

private theorem cost_v (t : ℝ) :
    cost J (q.w*t) * V P q t ^ 2 ≤ cost J (q.w*t) := by
  rcases le_or_gt |t| (q.h/4) with ht|ht
  · simp [V_one P H.valid ht]
  have l : J/10 ≤ |q.w*t| := by
    have := H.depth
    unfold Pitch.D at this
    rw [abs_mul, abs_of_pos H.valid.w_pos]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ht.le H.valid.w_pos.le)
    unfold Pitch.h
    linarith [H.sp.j_pos]
  obtain ⟨vl,vu⟩ := V_mem P H.valid (t := t)
  refine mul_le_of_le_one_right (sub_nonneg.mpr (pow_le_pow_left₀ (broad H.sp).le ?_ _))
    (pow_le_one₀ vl vu)
  rw [← sq_abs]
  have := H.sp.j_pos
  exact le_trans (le_of_eq (by rw [spread, div_pow (n := 2)]; norm_num))
    (pow_le_pow_left₀ (by positivity) l 2)

private lemma cost_int (f : ℝ → ℝ) (hf : Continuous f) :
    Integrable (fun t => f t * psi P q t ^ 2) := by
  simp only [sq]
  exact (hf.mul ((psi_continuous P H.valid).mul (psi_continuous P H.valid))
    ).integrable_of_hasCompactSupport (psi_compact P H.valid).mul_left.mul_left

private theorem cost_psi :
    (∫ t, cost J (q.w*t) * psi P q t ^ 2) ≤ 0 := by
  let g := gain P q * Real.sqrt q.w
  have i := (cost_avg H.sp).1.comp_mul_left' H.valid.w_pos.ne'
  refine (integral_mono (cost_int H _ (by unfold cost; fun_prop))
    (i.const_mul (g^2)) (fun t => ?_)).trans ?_
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (cost_v H t) (sq_nonneg _)) (sq_nonneg g))
    unfold g psi raw
    exact le_of_eq (by ring)
  · rw [integral_const_mul, Measure.integral_comp_mul_left (fun t => cost J t * P.p t ^ 2),
      smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg g)
      (mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) (cost_avg H.sp).2)

private def skirt (J r x : ℝ) := ((r^2)^2 + spread J ^ 2) * x^2

private def shoulder (P : Profile) (J : ℝ) (q : Pitch) (t : ℝ) :=
  skirt J (q.w*t) (psi P q t)

private lemma shoulder_int :
    Integrable (shoulder P J q) :=
  cost_int H _ (by fun_prop)

private lemma shoulder_avg : (∫ t, shoulder P J q t) ≤ 2 * spread J ^ 2 := by
  have e (t) : shoulder P J q t =
      cost J (q.w*t) * psi P q t ^ 2 + (2*spread J^2) * psi P q t ^ 2 := by
    unfold shoulder skirt cost
    ring
  simp_rw [e]
  rw [integral_add (cost_int H _ (by unfold cost; fun_prop)) (cost_int H _ continuous_const),
    integral_const_mul, psi_unit P H.valid, mul_one]
  exact add_le_of_nonpos_left (cost_psi H)

omit H in
private lemma skirt_pair (r s x y : ℝ) (hs : 0 ≤ spread J) :
    spread J * (s-r)^2 * |x*y| ≤ skirt J r x + skirt J s y := by
  have : (s-r)^2 ≤ 2*(r^2+s^2) := by linarith [sq_nonneg (s+r)]
  grw [this]
  unfold skirt
  rw [abs_mul, ← sq_abs x, ← sq_abs y]
  linarith [sq_nonneg (r^2*|x| - spread J * |y|), sq_nonneg (s^2*|y| - spread J * |x|)]


private lemma gap {u : ℝ} (hu : u ∈ q.range) (v : ℝ) :
    (q.w*(u-v))^2 * |overlap P q u v| ≤ 9 * spread J := by
  have gu := (shoulder_int H).comp_sub_right u
  have gv := (shoulder_int H).comp_sub_right v
  apply le_of_mul_le_mul_left _ (broad H.sp)
  rw [overlap, ← integral_div, ← mul_assoc]
  have a : 0 ≤ spread J * (q.w*(u-v))^2 := mul_nonneg (broad H.sp).le (sq_nonneg _)
  rw [← abs_of_nonneg a, ← abs_mul, ← integral_const_mul, ← Real.norm_eq_abs]
  have i : Integrable (fun t => shoulder P J q (t-u) + shoulder P J q (t-v)) := gu.add gv
  refine (norm_integral_le_of_norm_le (i.const_mul (9/4))
    (.of_forall fun t => ?_)).trans ?_
  · rw [Real.norm_eq_abs, show t * _ * _ / q.L = t/q.L *
      (psi P q (t-u) * psi P q (t-v)) from ?_, mul_left_comm, abs_mul]
    swap
    · ring
    by_cases hz : psi P q (t-u) = 0
    · rw [hz,zero_mul,mul_zero,abs_zero,mul_zero]
      unfold shoulder skirt
      positivity
    rw [abs_mul (spread J * _), abs_of_nonneg a]
    refine mul_le_mul ?_ ?_ (mul_nonneg a (abs_nonneg _)) (by norm_num)
    · obtain ⟨l,r⟩ := psi_support P H.valid hu hz
      rw [abs_div, abs_of_pos H.valid.L_pos, div_le_iff₀ H.valid.L_pos, abs_le]
      constructor <;> linarith [H.valid.L_pos]
    · rw [show q.w*(u-v) = q.w*(t-v)-q.w*(t-u) by ring]
      exact skirt_pair _ _ _ _ (broad H.sp).le
  · rw [integral_const_mul, integral_add gu gv,
      integral_sub_right_eq_self, integral_sub_right_eq_self]
    linarith [shoulder_avg H]

/-- Quantitative overlap estimate off the diagonal. -/
theorem Regime.echo {i j : ℤ} (hi : |i| ≤ N J q) (hne : i ≠ j) :
    |overlap P q (pos J q i) (pos J q j)| ≤
      (9/100) * ((↑(i-j) : ℝ)^2)⁻¹ := by
  have e : q.w * (pos J q i - pos J q j) = J * ↑(i-j) := by
    have := H.valid.w_pos
    unfold pos
    push_cast
    field_simp
    ring
  have d : (↑(i-j) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr hne)
  rw [← div_eq_mul_inv, le_div_iff₀' (sq_pos_of_ne_zero d)]
  have a := gap H (H.pos_mem hi) (pos J q j)
  rw [e,mul_pow,mul_assoc] at a
  exact le_of_mul_le_mul_left (a.trans (le_of_eq (by unfold spread;ring))) (pow_pos H.sp.j_pos 2)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Moving
