module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.BathPair.Formula
import OAI.Probability.Langlands.CappedBasic

/-!
# Upper bound: thermal moment pays for the bath traffic
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.BathPair

open Probability.Langlands

open Arith _root_.MeasureTheory Filter
open scoped Ac NNReal _root_.Topology

open Real

variable {C : Ac.{0}} [Tensor C] {r : C → ℝ} {A B : C}

private lemma volume
    {T : PairTest A B} {d M a s q : ℝ}
    (h : Pos r T) (hd : 0 < d)
    (hm : tgt r T / src r T ≤ M) (ha : d * M ≤ a) (hq : 0 ≤ q)
    (hs : Fintype.card T.L ≤ s)
    (hp : a * src r T ≤ Fintype.card T.L * (r T.U * (r T.Y * q))) :
    d * rhs r T ≤ s * q := by
  have hx : 0 < src r T := mul_pos h.X h.Y
  apply (mul_le_mul_iff_right₀ (mul_pos h.U h.Y)).mp
  calc
    _ = d * tgt r T := by
      unfold tgt rhs
      field_simp [h.Y.ne']
    _ ≤ d * (M * src r T) :=
      mul_le_mul_of_nonneg_left ((div_le_iff₀ hx).mp hm) hd.le
    _ ≤ a * src r T := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ha hx.le
    _ ≤ _ := hp
    _ ≤ s * (r T.U * (r T.Y * q)) :=
      mul_le_mul_of_nonneg_right hs (mul_nonneg h.U.le <| mul_nonneg h.Y.le hq)
    _ = _ := by ring

private lemma tick {w ν : Measure ℝ} {d x u ε : ℝ} {n : ℕ}
    (hd : 0 < d) (hx : 0 < x) (hn : 0 < n)
    (hw : Capped w) (hp : thermalZ w d = thermalZ ν d ^ n)
    (h : d * x ≤ exp (n * ε) * callPayoff w (n * u)) :
    exp ((u+d*(log x/n-ε))/d) ≤ thermalZ ν d := by
  apply le_of_pow_le_pow_left₀ hn.ne' thermalZ_nonneg
  rw [← hp, ← exp_nat_mul,
    show (n : ℝ) * ((u+d*(log x/n-ε))/d) = (n*u)/d + log x - n*ε by field_simp; ring,
    exp_sub, exp_add, exp_log hx, div_le_iff₀ (exp_pos _)]
  apply (mul_le_mul_iff_right₀ hd).mp
  calc
    _ = exp (n*u/d) * (d*x) := by ring
    _ ≤ exp (n*u/d) * _ := mul_le_mul_of_nonneg_left h (exp_pos _).le
    _ = exp (n*ε) * (exp (n*u/d) * callPayoff w (n*u)) := by ring
    _ ≤ exp (n*ε) * _ := mul_le_mul_of_nonneg_left (hw.exp_call_le hd _) (exp_pos _).le
    _ = _ := by ring

/-- Suppose a fixed positive fraction of scaled call passes through the
power wire, counting the labels and spectator ranks. Then traffic price
cannot exceed the thermal formula. -/
lemma Traffic.consume
    {I J : Type} {t : Timer I} {p : I → Shape} {T : Tests p A B} {β ε u : ℝ}
    (tr : Traffic r t T β ε)
    {l : Filter J} [l.NeBot] {q : J → I} (pj : Tendsto q l t.fl)
    {μ : Measure ℝ} (cap : Capped μ)
    (ν w : J → Measure ℝ)
    (mom : ∀ d, 0 < d → Tendsto (fun j => thermalZ (ν j) d) l (𝓝 (thermalZ μ d)))
    (caps : ∀ j, Capped (w j))
    (pw : ∀ j d, 0 < d → thermalZ (w j) d = thermalZ (ν j) d ^ t.n (q j))
    {δ : ℝ} (hp : 0 < δ)
    (pass : ∀ᶠ j in l,
      let i := q j
      δ * t.N i * src r (T i) ≤
        Fintype.card (T i).L * (r (T i).U *
          (r (T i).Y * callPayoff (w j) (t.N i * u))))
    {d : ℝ} (hd : 0 ≤ d) :
    ↑(u + d*(β-ε)) ≤ thermal μ d := by
  suffices ∀ d, 0 < d → ↑(u + d*(β-ε)) ≤ thermal μ d by
    rcases hd.eq_or_lt with rfl | hd
    · simpa only [zero_mul, add_zero] using cap.le_zero_of_le_pos _ this
    exact this d hd
  intro d hd
  rw [le_thermal_pos hd]
  apply le_of_tendsto_of_tendsto
    ((continuous_exp.tendsto _).comp
      (((((tr.rate.comp pj).sub_const ε).const_mul d).const_add u).div_const d))
    (mom d hd)
  obtain ⟨_, M, _, bal⟩ := tr.balance
  have high : Tendsto t.N t.fl atTop := tendsto_natCast_atTop_iff.mpr t.top
  filter_upwards [pass, pj.eventually tr.pos, pj.eventually tr.slack, pj.eventually bal,
    (high.comp pj).eventually (eventually_ge_atTop (d*M/δ))]
    with j h pos slack bound big
  exact tick hd (div_pos pos.V pos.Y) (t.pos _) (caps j) (pw j d hd) <|
    volume pos hd bound.2 ((div_le_iff₀' hp).mp big) (callPayoff_nonneg ..) slack h

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.BathPair
