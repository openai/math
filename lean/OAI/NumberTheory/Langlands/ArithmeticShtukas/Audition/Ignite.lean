module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Audition.Allowance
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.LagAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Tuned

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Audition

open Filter Real LatticeModifications Pulse Compression

@[expose] def Striking (ι : Type) [Fintype ι] (m : Micro) : Prop :=
  Resonant m ∧
  ∀ {M : Lab finiteKit} {z : Msg ι Unit M} {k},
    RipeAt m k z → leeway ι M m.smoke m.soot + 5*m.soot ≤ tolerance m / 8

private lemma pair_est {ι : Type} [Fintype ι] {m : Micro}
    {M : Lab finiteKit} {z : Msg ι Unit M} {k}
    (hz : RipeAt m k z) (hm : 440 ≤ m.lg) :
    pairFactor M m.soot ≤ √m.soot + m.soot ^ (1/8:ℝ) := by
  unfold pairFactor
  have h := m.soot_pos.le
  have plus {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : √(a+b) ≤ √a + √b := by
    rw [sqrt_le_iff]
    constructor
    · positivity
    · rw [add_sq, sq_sqrt ha, sq_sqrt hb]
      linarith [show 0 ≤ 2 * √a * √b by positivity]
  refine (plus h (sqrt_nonneg _)).trans (add_le_add le_rfl ?_)
  have e : m.soot ^ (1/8:ℝ) = √√(m.soot ^ (1/2:ℝ)) := by
    rw [sqrt_eq_rpow, sqrt_eq_rpow, ← rpow_mul h, ← rpow_mul h]; norm_num
  rw [e]
  refine sqrt_le_sqrt (sqrt_le_sqrt ((mul_le_mul_of_nonneg_left hz.size h).trans ?_))
  unfold Micro.soot
  have hh : m.lg ^ 220 ≤ exp (220*m.lg) := by
    rw [show (220:ℝ) = (220:ℕ) by norm_num, exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp m.lg]) _
  rw [← exp_mul]
  refine (mul_le_mul_of_nonneg_left hh (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]
  nlinarith

lemma striking [ShellAPI] (ι : Type) [Fintype ι] :
    ∀ᶠ m in comap Micro.M atTop, Striking ι m := by
  let c := |realC * dimCost ι|
  filter_upwards [ShellAPI.fire, lg_big.eventually (eventually_ge_atTop 440),
    soot_small.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/3)),
    soot_discount (a := 1/8) (by norm_num) 1000 1,
    soot_discount (a := 1/2) (by norm_num) (40 * pairC + 800) 1,
    soot_discount (a := 1/3) (by norm_num) (80 * c) 1,
    soot_discount (a := 1) (by norm_num) 200 1] with m h hm hs ha hb hc hd
  refine ⟨⟨h,by linarith⟩,?_⟩
  intro M z k hz
  have sm : m.smoke ≤ m.soot := by
    unfold Micro.smoke Micro.soot
    rw [exp_le_exp, neg_le_neg_iff]
    exact pow_le_pow_right₀ m.lg_gt.le (by decide)
  have hc' : realC * dimCost ι * m.smoke ^ (1/3:ℝ) ≤ c * m.soot ^ (1/3:ℝ) := by
    refine mul_le_mul (le_abs_self _) (rpow_le_rpow m.smoke_pos.le sm (by norm_num)) ?_ (abs_nonneg _)
    positivity
  unfold leeway
  rw [rpow_one] at hd
  rw [← sqrt_eq_rpow] at hb
  linarith [tolerance_pos m, pair_est hz hm]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Audition
