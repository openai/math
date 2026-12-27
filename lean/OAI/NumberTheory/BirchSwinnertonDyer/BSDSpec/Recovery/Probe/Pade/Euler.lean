module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Interface
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Pade.Pade
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.Exp
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Target.Ray


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Pade
open FP Filter Metric

abbrev Input := ℕ × List (List ℤ)

/-- Euler coefficient supplier: Euler data, trial scale, center, coefficient index. -/
abbrev Seed := Input × ℕ × Gauss × ℕ → ℂ

/-- Precision n. -/
def bits (b t : ℕ) : ℕ := b.log2 * t

/-- Moving center. -/
def center (t : ℕ) : ℕ := 512 * t

def scale (t : ℕ) : ℕ := 2^20 * center t

def chart (t : ℕ) (c v : ℂ) : ℂ := c + scale t * v

def Delivers (T : Target) (b t : ℕ) (g : Seed) : Prop :=
  ∀ c : Gauss, (center t : ℝ) ≤ (embed c).re → ∀ k < bits b t,
    ‖g (T.entry b, t, c, k) - jc (fun x => T.Q (chart t (embed c) x)) k‖ ≤
      B (bits b t) (-32)

section
open Finset

private def wave (cs : List (List ℤ)) (c : ℂ) (p j : ℕ) : ℂ :=
  -Real.log p * (toTrace (cs[p]?.getD []) j : ℂ) *
    expClip 0 (-(1+c)*Real.log p)^j

private def freq (t p j : ℕ) : ℂ :=
  -(scale t : ℂ) * j * Real.log p

private def raw : Seed := fun (x : Input × ℕ × Gauss × ℕ) =>
  let t := x.2.1
  let c := embed x.2.2.1
  let k := x.2.2.2
  ∑ p ∈ range (x.1.1+1), if p.Prime then
    ∑ j ∈ range (x.1.1+1), if j ≠ 0 then
      wave x.1.2 c p j * (freq t p j ^ k * (facZ k : ℂ)⁻¹) else 0
  else 0

private lemma raw_AC : AC raw := by
  unfold raw wave freq scale center
  dsimp only
  with_reducible_and_instances fun_prop

private lemma raw_value (T : Target) (b t : ℕ) (c : Gauss) (hc : 0 ≤ (embed c).re) (k : ℕ) :
    raw (T.entry b, t, c, k) =
      jc (fun x => T.qcut b (chart t (embed c) x)) k := by
  let M := (range (b+1)).filter Nat.Prime
  let J := Icc 1 b
  let w (p j : ℕ) := wave (T.entry b).2 (embed c) p j
  have formula : (fun x => T.qcut b (chart t (embed c) x)) =
      (fun x => ∑ p ∈ M, ∑ j ∈ J, w p j * Complex.exp (freq t p j * x)) := by
    funext x
    rw [Target.qcut, ← sum_neg_distrib]
    apply sum_congr rfl
    intro p hp
    obtain ⟨hp, hprime⟩ := mem_filter.mp hp
    have hp := mem_range.mp hp
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro j hj
    have hr : toTrace ((T.entry b).2[p]?.getD []) j = T.t p j := by
      simp [Target.entry, hp, row, T.toTrace_row]
    unfold w wave
    rw [hr, expClip_eq]
    · simp only [neg_mul]
      rw [mul_assoc _ (Complex.exp _ ^ j)]
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 3
      unfold chart freq; ring
    · rw [Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re, mul_zero, sub_zero,
        Complex.neg_re, Complex.add_re, Complex.one_re, Nat.cast_zero]
      have : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hprime.one_lt.le)
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [hc]) this
  rw [formula]
  rw [jc_sum]
  · dsimp only [raw]
    rw [← sum_filter]
    apply sum_congr (by rfl)
    intro p _
    have J' : J = (range ((T.entry b).1+1)).filter (· ≠ 0) := by
      ext j; simp [J, Target.entry]; omega
    rw [jc_sum]
    · rw [← sum_filter, ← J']
      apply sum_congr rfl
      intro j _
      rw [jc_const_mul, jc, iteratedDeriv_cexp_const_mul]
      simp [w, facZ, div_eq_mul_inv]
    · intro j _
      exact analyticAt_const.mul ((analyticAt_const.mul analyticAt_id).cexp)
  · intro p _
    exact J.analyticAt_fun_sum fun j _ =>
      analyticAt_const.mul ((analyticAt_const.mul analyticAt_id).cexp)

private lemma tail (T : Target) :
    ∀ᶠ b : ℕ in atTop, ∀ t : ℕ, 0 < t →
      ∀ z : ℂ, (center t : ℝ) / 2 ≤ z.re →
        ‖T.Q z - T.qcut b z‖ ≤ B (bits b t) (-64) := by
  obtain ⟨C, hC⟩ := T.qcut_bound
  filter_upwards [eventually_ge_atTop 2,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop C)]
      with b hb cb t ht z hz
  have b1 : (1:ℝ) ≤ b := by exact_mod_cast show 1 ≤ b by omega
  have b0 := zero_lt_one.trans_le b1
  have logb : (2:ℝ)^b.log2 ≤ b := by
    rw [Nat.log2_eq_log_two]
    exact_mod_cast Nat.pow_log_le_self 2 (show b ≠ 0 by omega)
  have t1 : (1:ℝ) ≤ t := by exact_mod_cast ht
  unfold center at hz
  push_cast at hz
  rw [← dist_eq_norm_sub]
  apply (hC _ hb _ (by linarith only [t1, hz])).trans
  calc
    _ ≤ (b:ℝ) ^ ((-64:ℝ)*t) := by
      apply (mul_le_mul_of_nonneg_right cb (by positivity)).trans
      nth_rw 1 [← Real.rpow_one (b:ℝ)]
      rw [← Real.rpow_add b0]
      exact Real.rpow_le_rpow_of_exponent_le b1 (by linarith only [t1, hz])
    _ ≤ B (bits b t) (-64) := by
      unfold bits B
      rw [mul_comm, Real.rpow_mul b0.le, Real.rpow_natCast, Real.rpow_neg (by positivity),
        pow_mul, zpow_neg]
      rw [Real.rpow_ofNat, zpow_ofNat]
      gcongr

lemma chart_an (t : ℕ) (c z : ℂ) :
    AnalyticAt ℂ (chart t c) z :=
  analyticAt_const.add (analyticAt_const.mul analyticAt_id)

private lemma Q0 (T : Target) (z : ℂ) (hz : 1/2 < z.re) :
    AnalyticAt ℂ T.Q z :=
  T.spectrum.analytic _ (Set.disjoint_right.mp T.spectrum.avoids hz)

lemma chart_Q_zero (T : Target) (t : ℕ) (ht : 0 < t) (c : ℂ)
    (hc : (center t : ℝ) ≤ c.re) :
    AnalyticAt ℂ (fun x => T.Q (chart t c x)) 0 := by
  apply AnalyticAt.comp (Q0 _ _ _) (chart_an ..)
  simp only [chart, mul_zero, add_zero]
  unfold center at hc
  have t1 : (1:ℝ) ≤ t := by exact_mod_cast ht
  push_cast at hc
  linarith

private lemma qcut_an (T : Target) (b : ℕ) (z : ℂ) :
    AnalyticAt ℂ (T.qcut b) z := by
  unfold Target.qcut
  exact (analyticAt_fun_sum _ (fun _ _ => analyticAt_fun_sum _ fun _ _ =>
    analyticAt_const.mul ((((analyticAt_const.add analyticAt_id).neg).mul
      analyticAt_const).cexp.pow _))).neg

end

lemma bits_pos {b t : ℕ} (hb : 2 ≤ b) (ht : 0 < t) : 0 < bits b t := by
  rw [bits, Nat.log2_eq_log_two]
  exact Nat.mul_pos (Nat.log_pos (by decide) hb) ht

@[fun_prop] lemma bits_F {α : Type} [Code α] {b t : α → ℕ} (hb : F b) (ht : F t) :
    F (fun x => bits (b x) (t x)) := by
  unfold bits
  with_reducible_and_instances fun_prop

theorem seed :
    ∃ g : Seed, FC g ∧
      ∀ T : Target, ∀ᶠ b : ℕ in atTop, ∀ t : ℕ, 0 < t → Delivers T b t g := by
  obtain ⟨g, hg, ge⟩ := raw_AC.approx
  refine ⟨fun x => g (x, bits x.1.1 x.2.1 * 64), ?_, fun T => ?_⟩
  · with_reducible_and_instances fun_prop
  filter_upwards [tail T, eventually_ge_atTop 2] with b hb b2 t ht
  intro c hc k hk
  have tc : (1:ℝ) ≤ center t / 2 := by
    have t1 : (1:ℝ) ≤ t := by exact_mod_cast ht
    unfold center
    push_cast
    linarith only [t1]
  let z := chart t (embed c)
  let n := bits b t
  have c0 : 0 ≤ (embed c).re := by linarith only [hc, tc]
  have err := ge (T.entry b, t, c, k) (n*64)
  rw [raw_value T b t c c0 k] at err

  let r : ℝ := (2^21)⁻¹
  have hr : 0 < r := by unfold r; positivity
  have re : ∀ x ∈ closedBall (0 : ℂ) r, (center t : ℝ) / 2 ≤ (z x).re := by
    intro x hx
    have hv : ‖(scale t:ℂ) * x‖ ≤ (center t : ℝ) / 2 := by
      rw [norm_mul, Complex.norm_natCast]
      apply (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx)
        (by positivity)).trans_eq
      unfold scale r
      push_cast
      ring
    have := (Complex.abs_re_le_norm _).trans hv
    rw [abs_le] at this
    unfold z chart
    rw [Complex.add_re]
    linarith only [this.1, hc]
  let f := fun x => T.Q (z x)
  let e := fun x => T.qcut b (z x)
  have hf : AnalyticOnNhd ℂ f (closedBall 0 r) :=
    fun x hx => (Q0 _ _ (lt_of_lt_of_le (by linarith only [tc]) (re x hx))).comp
      (chart_an ..)
  have he : AnalyticOnNhd ℂ e (closedBall 0 r) :=
    fun x _ => (qcut_an T b (z x)).comp (chart_an ..)
  have zero : (0:ℂ) ∈ closedBall 0 r := mem_closedBall_self hr.le
  have out := norm_jc_le hr (f := fun x => f x - e x) (hf.sub he)
    (fun x hx => hb t ht _ (re x hx)) k
  rw [jc_sub (hf _ zero) (he _ zero)] at out

  have er : (r^k)⁻¹ ≤ B n 21 := by
    rw [show r = (2^21)⁻¹ from rfl, inv_pow, inv_inv]
    unfold B
    rw [zpow_ofNat, pow_right_comm]
    gcongr
    norm_num
  have out' : ‖jc f k - jc e k‖ ≤ B n (-33) := by
    apply out.trans
    rw [div_eq_mul_inv]
    apply (mul_le_mul_of_nonneg_left er bp.le).trans
    rw [← ba]; exact bm (by decide)
  have err' :
      ‖g ((T.entry b, t, c, k), n*64) - jc e k‖ ≤ B n (-33) := by
    apply err.trans
    rw [show ulp (n*64) = B n (-64) from by rw [ulp, pow_mul, B, zpow_neg]; rfl]
    exact bm (by decide)
  have := bsub (bits_pos b2 ht) err' out'
  rw [sub_sub_sub_cancel_right] at this
  exact this

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Pade
