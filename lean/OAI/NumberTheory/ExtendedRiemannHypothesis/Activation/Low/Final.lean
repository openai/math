module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Low.Statement
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.Statement
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Law
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Low.Expense
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Low.Test

/-!
# Low sensors: conclusion

The low sensors give both coverage and, via transfer, the initial
activation tags to be used by the high sensors. Installation cost and
archimedean expenses satisfy the promised bounds by tuning resolution.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors

open Momentum Primes Real Set NumberField IsLocalRing
open OAI.NumberTheory.Transcendence.Tensor (Plane)

/-- Tag-m certificate by transfer (r:eligible). -/
private lemma eligible (tr : Transfer.Theorem)
    {K : Type} [Field K] [NumberField K]
    {Q : DigitPrime K} {sa : ScaleParams} {s : Scale Q.q sa}
    {E ι : Type} [Finite E] [Fintype ι] {n C : ℕ}
    {V : View Plane E} {lows : ι → Low Q E} {y : Fin n → E → 𝓞 K}
    (ha : Admissible Q s C V lows y)
    {S : Sensors (𝓞 K) E} {ρ : ℝ} (hρ : 0 < ρ)
    (hr : ∀ i, Reaches S (lows i) ρ)
    (h : Gal(K/ℚ)) (j : Fin n) :
    High.Eligible s h⁻¹ V S (h • y j) := by
  intro T hT
  refine ⟨ρ, hρ, ?_⟩
  intro v hf hv x hx hℓ
  -- Compact target strip: horizontal coordinate log-close to x
  let I := Icc (exp (log x - ρ)) (exp (log x + ρ))
  let D := Momentum.s ⁻¹' ((fun μ : ℝ => (μ : EReal)) '' I)
  have hc : IsCompact D :=
    ((isCompact_Icc.image continuous_coe_real_ereal).isClosed.preimage continuous_s).isCompact
  let μ (P : Momentum) := P.s.toReal
  have hs : ∀ P ∈ D, P.s = μ P ∧ 0 < μ P ∧ |log (μ P) - log x| ≤ ρ := by
    rintro P ⟨u, hu, e⟩
    unfold μ
    rw [← e, EReal.toReal_coe]
    exact ⟨rfl, mem_log_Icc.mp hu⟩
  have cμ : ContinuousOn μ D := by
    refine EReal.continuousOn_toReal.comp continuous_s.continuousOn ?_
    rintro P ⟨u, -, e⟩
    rw [← e]
    simp
  -- Transfer with gap μ · 3/4
  let gap := fun P => μ P * (3 / 4)
  have hgap (P) (hP : P ∈ D) : 0 < gap P := mul_pos (hs P hP).2.1 (by norm_num)
  apply Bose.VTag.mono (req := fun f => ∀ P ∈ D, ↑(gap P) < f.eval P)
  · refine tr ((T.map v.toWhole).bose V) (residue v.whole) residue_surjective
      (v.resPrime_dvd_whole hf.1) (v.toWhole ∘ (h • y j)) (le_refl s.m)
      D hc gap (cμ.mul continuousOn_const) hgap ?_
    intro P hP
    obtain ⟨he, hp, hd⟩ := hs P hP
    refine pass ha (fun i => (hr i).mono hT) j hf hv he hp hℓ ?_
    have hn : (v.resPrime.val : ℝ) ≠ 0 := by exact_mod_cast v.resPrime.property.ne_zero
    simpa only [mul_comm x, log_mul hn hp.ne', log_mul hn hx.ne', add_sub_add_left_eq_sub]
      using hd
  · intro f hf' Y hY hd
    have := hf' (of Y) ⟨_, mem_log_Icc.mpr ⟨hY, hd⟩, (of_s Y).symm⟩
    simpa only [PL.eval_of, gap, μ, of_s, EReal.toReal_coe, EReal.coe_le_coe_iff,
      mul_comm (Y 0)] using this.le

private lemma ample {n m b : ℝ} (hn : 0 ≤ n) (hm : 1 ≤ m) (hb : 2 ≤ b) :
    b ^ 2 * (n * (m ^ 2 * b ^ 50)) + n ≤ n * (m ^ 2 * b ^ 60) := by
  have hb' : 1 ≤ b := by linarith
  calc
    _ = n * (m ^ 2 * b ^ 52 + 1) := by ring
    _ ≤ n * (m ^ 2 * b ^ 52 * 2) := by
      rw [mul_two]
      gcongr
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm) (one_le_pow₀ hb')
    _ ≤ n * (m ^ 2 * b ^ 52 * b ^ 8) := by
      gcongr
      exact hb.trans (le_self_pow₀ hb' (by decide))
    _ = _ := by ring

/-- Low sensor law from transfer, sensor and mask results. -/
public theorem law [Sensors.Law] [Mask.Law] (tr : Transfer.Theorem) : Law := by
  intro K _ _ Q sa C
  filter_upwards [Scale.tendsto_b_real.eventually
    (Resolution.eventually_tuned (log Q.q) (sa.J * C))] with s hs
  obtain ⟨r, ht⟩ := hs
  have ht' : r.Tuned (log Q.q) ((s.m : ℝ) ^ C) s.b := by
    rw [s.m_eq, Nat.cast_pow, ← pow_mul]
    exact ht
  intro A _ P E ι _ _ _ n V lows y ha
  have hρ := pow_pos r.pos 2
  exact ⟨r.sensors lows, Resolution.cost ht' ha.low P,
    Resolution.charged ht' ha.low P
      (ample (Nat.cast_nonneg n) (by exact_mod_cast s.m_pos) ht'.large),
    fun i => (r.reaches lows i).covers hρ.le,
    eligible tr ha hρ (r.reaches lows)⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors
