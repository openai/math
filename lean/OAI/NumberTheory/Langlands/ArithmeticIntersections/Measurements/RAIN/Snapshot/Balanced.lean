module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Snapshot.Forecast
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Salon.Combinators

/-!
# Scalar pulses

In addition to forecasts, transfer 1 with a prescribed scalar charge.
The charges use fixed wall bounds for the node budgets and a goal
bound at center, correcting for changes in score.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN

open Oscillator OC Literal Vertical Filter

variable {p : ℕ} [Fact p.Prime] {N : Type} {L : Type}

namespace Snapshot

variable {c : LocalScene p N} {B J L' : Type} {τ : J → ℝ} [Finite L] [Finite L'] [Fintype J]

open Salon

/-- Forecasts accompanying scalar pulses for these nodes. -/
structure Balanced (x : Snapshot c B τ L) (a : B) (goal : ℝ)
    (P : Spool p c.s) (b : P.J → B) (wall : P.J → ℝ) (n : ℕ) : Prop where
  predicts : x.Predicts P b n
  cheap : ∀ d, (x.fund (b d)).price ≤ wall d
  pulse (refTag : x.Token) :
    ∃ y, P.Leads n (fun _ => (1 : QpBar p)) y ∧
    ∀ d, Post.Sound c.frame (y d)
      (((x.tag a).score refTag - goal) - ((x.tag (b d)).score refTag - wall d))

/-- Test the unamplified data at arbitrary bandwidth. -/
def Challenges (x : Snapshot c B τ L) (a : B) (goal : ℝ) : Prop :=
  ∃ (r : ℝ) (D : ℕ), ∀ m : ℕ, 0 < m →
    ∃ (P : Spool p c.s) (b : P.J → B) (wall : P.J → ℝ),
      P.Works c.frame r m ∧ Fintype.card P.J ≤ D * m ∧ x.Balanced a goal P b wall 1

variable {x y : Snapshot c B τ L} {P : Spool p c.s} {b : P.J → B} {m n : ℕ}
variable {wall : P.J → ℝ} {a : B} {goal C R s t r : ℝ}

lemma Balanced.power (h : x.Balanced a goal P b wall 1)
    {z : Snapshot c B τ L'} (see : Fin n → z.Token → x.Token)
    (hs : ∀ v u, (z.tag v).score u = ∑ i, (x.tag v).score (see i u))
    (hz : ∀ v, (z.fund v).price = n • (x.fund v).price)
    (hp : z.Predicts P b n) :
    z.Balanced a (n*goal) P b (fun d => n * wall d) n := by
  refine ⟨hp, ?_, ?_⟩
  · intro d
    rw [hz, ← nsmul_eq_mul, EReal.coe_nsmul]
    exact nsmul_le_nsmul_right (h.cheap d) _
  · intro u
    choose y hy ty using fun i => h.pulse (see i u)
    refine ⟨fun d j k l => ∏ i, y i d j k l, ?_, fun d => ?_⟩
    · simpa using Spool.leads_prod (h := Finset.univ) (fun i _ => hy i)
    · rw [hs, hs]
      simpa [Finset.sum_sub_distrib] using
        Post.sound_prod (h := Finset.univ) (fun i _ => ty i d)

end Snapshot

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN
