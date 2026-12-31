module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Penalty.Target
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DescentAPI.DescentAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChargeTensorAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExistAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Penalty.Query.Optimize
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Penalty.Query.Limit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Penalty.Price
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Penalty.Query.Dist
import OAI.NumberTheory.Langlands.WireSys.Estimates

/-! Proof of `fc:C:descent` -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Penalty

open scoped Ac
open Bundle

open Filter Topology

variable {R : Arith}

private theorem value {U : R.Bundle} {T} (h : U.Rational T) :
    (↑(U.d T).toReal : EReal) = U.d T :=
  EReal.coe_toReal (d_ne_top _ _) (d_ne_bot.mpr h)

private theorem lower {U : R.Bundle} {T} {r : ℝ} (h : r ≤ U.d T) :
    U.Rational T ∧ r ≤ (U.d T).toReal := by
  have rat := d_ne_bot.mp ((EReal.bot_lt_coe r).trans_le h).ne'
  exact ⟨rat, EReal.coe_le_coe_iff.mp (h.trans (value rat).ge)⟩

variable [LimitsAPI] [DiagonalAPI] [DescentAPI] [ChargeTensorAPI]

private theorem answer [Ambient R] (s : R.DescentScope) (q : Query R)
    (rat : (q.P.tensor q.W).Rational q.X) : q.Answer := by
  obtain ⟨_, ec⟩ := s.1
  have k : 0 ≤ q.K :=
    div_nonneg (sub_nonneg.mpr (EReal.coe_le_coe_iff.mp
      ((value rat).le.trans (q.expense q.W q.X)))) q.hw.le
  have hit (l : ℝ) (hl : 0 ≤ l) : ∃ Y, q.Hit l (-(q.K + l * q.ρ)) Y := by
    apply Query.Fit.optimize (T := q.X) s _ q.hw hl
    rw [Query.Fit, Query.K, Query.ρ]
    apply le_trans _ (value rat).le
    rw [EReal.coe_le_coe_iff]
    field_simp [q.hw.ne']
    exact le_of_eq (by ring)
  have frontier (ε d : ℝ) (he : 0 ≤ ε) (hd : 0 ≤ d) (bound : q.K * q.ρ ≤ d * ε) :
      ∃ Y, ↑(-(q.K + d) : ℝ) ≤ q.P.d Y ∧ q.e Y ≤ q.ρ + ε := by
    obtain ⟨z, pos, lim⟩ : ∃ z : ℕ → ℝ, (∀ i, 0 < z i) ∧ Tendsto z atTop (𝓝 0) :=
      ⟨_, fun _ => by positivity, tendsto_one_div_add_atTop_nhds_zero_nat⟩
    apply Query.frontier_limit ec (a := fun i => -(q.K + d) - z i * q.ρ)
      (b := fun i => q.ρ + ε + z i)
    · simpa using (lim.mul_const q.ρ).const_sub (-(q.K + d))
    · simpa using lim.const_add (q.ρ + ε)
    intro i
    have hz := pos i
    let l := q.K / (ε + z i) + z i
    have p : 0 < ε + z i := by positivity
    have hl : 0 < l := by unfold l; positivity
    obtain ⟨Y, y⟩ := hit l hl.le
    refine ⟨Y, le_trans (EReal.coe_le_coe_iff.mpr ?_) y, ?_⟩
    · have lim' : (q.K / (ε + z i)) * q.ρ ≤ d := by
        rw [div_mul_eq_mul_div, div_le_iff₀ p]; nlinarith
      have lim'' : l * q.ρ ≤ d + z i * q.ρ := by dsimp [l]; linarith
      linarith only [lim'', mul_nonneg hl.le (q.e_nonneg Y)]
    · have g := EReal.coe_le_coe_iff.mp (le_trans y (d_le_dPlus _ _))
      rw [dPlus_zero q.hp] at g
      have low : q.K ≤ l * (ε + z i) := by
        rw [← div_le_iff₀ p]
        exact le_add_of_nonneg_right hz.le
      apply le_of_mul_le_mul_left _ hl
      linarith only [g, low]
  refine ⟨k, fun l hl => ?_, fun ε he => ?_, fun hr => ?_⟩
  · obtain ⟨Y, y⟩ := hit l hl
    exact ⟨Y, (lower y).1, by linarith only [(lower y).2]⟩
  · obtain ⟨Y, h, e⟩ := frontier ε (q.K * q.ρ / ε) he.le
      (div_nonneg (mul_nonneg k q.ρ_nonneg) he.le)
      (by rw [div_mul_cancel₀ _ he.ne'])
    refine ⟨Y, (lower h).1, ?_, e⟩
    rw [mul_add, mul_one, ← mul_div_assoc]
    linarith only [(lower h).2]
  · obtain ⟨Y, h, e⟩ := frontier 0 0 le_rfl le_rfl (by simp [hr])
    rw [Query.e, div_le_iff₀ q.hw, hr, zero_add, zero_mul, dist_le_zero] at e
    refine ⟨Y, ⟨(lower h).1, e⟩, ?_⟩
    rintro Z ⟨_, f⟩
    have g : dist ((tRight q.W.gen).sub Z) ((tRight q.W.gen).sub Y) = dist Z Y * q.W.rank :=
      (WireSys.ofCategory R.G).dist_cyl _ _ _ |>.trans
        (congrArg _ (Query.mass q.W.gen))
    rw [e, f, dist_self] at g
    exact dist_eq_zero.mp (eq_zero_of_ne_zero_of_mul_right_eq_zero q.hw.ne' g.symm)

theorem penaltyAPI_of [HaveTiltTrick] : PenaltyAPI where
  descent s q rat := by
    obtain ⟨_, ec⟩ := s.1
    obtain ⟨v, h⟩ := s.2.1
    have := ec.full
    have := HaveTiltTrick.ambient v h
    exact answer s q rat

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Penalty
