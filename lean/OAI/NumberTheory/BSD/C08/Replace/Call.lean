module

public import OAI.NumberTheory.BSD.C08.Replace.Run
import OAI.NumberTheory.BSD.C08.Pose.Law
import OAI.NumberTheory.BSD.Prob.Degree.Law
import OAI.NumberTheory.BSD.Prob.Law.Limits

/-!
# Endpoint call and put estimates in a centered run

Used for tape ranks and upper endpoint defect.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD
open Filter Topology AC

variable {A : AC}

namespace AC.Bundle.Pose

variable {B X : A.Bundle} (P : B.Pose X)


theorem call_span (s : ℝ) :
    (B.D.lawOn P.hi).call s - (B.D.lawOn P.lo).call s ∈
      Set.Icc (max 0 (X.law.call s - (B.D.lawOn P.lo).put s)) (X.law.call s) := by
  rw [B.closed_D.call_lawOn P.good_hi, B.closed_D.call_lawOn P.good_lo,
    B.closed_D.put_lawOn P.good_lo, ← P.lawBetween_lo_hi,
    B.closed_D.call_lawBetween P.good_lo P.le P.good_hi]
  refine ⟨max_le (sub_nonneg.mpr (B.D.callOn_mono P.le s)) ?_,
    (sub_le_iff_le_add'.mpr (B.D.callOn_le_add P.good_lo P.le s))⟩
  have h := B.D.putBetween_le_putOn P.good_lo P.le s
  unfold Degree.callOn Degree.putOn Degree.putBetween at *
  linear_combination h

theorem put_hi (s : ℝ) :
    (B.D.lawOn P.hi).put s ≤ (B.D.lawOn P.lo).put s + X.law.put s := by
  rw [B.closed_D.put_lawOn P.good_hi, B.closed_D.put_lawOn P.good_lo,
    ← P.lawBetween_lo_hi, B.closed_D.put_lawBetween P.good_lo P.le P.good_hi]
  exact B.D.putOn_le_add P.good_lo P.le s

end AC.Bundle.Pose

namespace Rot.Run

variable [A.Tensor]
variable {pr : Set Nat.Primes} {V : PlaceEnv A pr} {G : PhaseGroup}
variable {R : Rot V G} {I : Type} {u : Ultrafilter I} {c : I → ℝ}
variable {C X X' : I → A.Bundle}
variable {P : ∀ i, (C i).Pose (X i)} {P' : ∀ i, (C i).Pose (X' i)}
variable (h : R.Run u c 0 P P')
include h

private theorem put_lo :
    Tendsto (fun i => ((C i).D.lawOn (P i).lo).put (- c i)) u (𝓝 0) := by
  simpa only [add_zero] using h.put

theorem put_hi :
    Tendsto (fun i => ((C i).D.lawOn (P i).hi).put (- c i)) u (𝓝 0) := by
  refine squeeze_zero (fun i => Law.put_nonneg ..) (fun i => (P i).put_hi _) ?_
  simpa using h.put_lo.add (h.law.law_put 0)

theorem call (w : ℝ) :
    Tendsto (fun i =>
      ((C i).D.lawOn (P i).hi).call (-(w+c i)) - ((C i).D.lawOn (P i).lo).call (-(w+c i)))
      u (𝓝 (max w 0)) := by
  have t : Tendsto (fun i => (X i).law.call (-(w+c i))) u (𝓝 (max w 0)) := by
    simpa [sub_eq_add_neg, add_comm (-w)] using h.law.law_call (-w)
  cases le_total w 0 with
  | inl hw =>
    rw [max_eq_right hw] at *
    exact squeeze_zero (fun i => (le_max_left ..).trans ((P i).call_span _).1)
      (fun i => ((P i).call_span _).2) t
  | inr hw =>
    have t' := t.sub h.put_lo
    rw [sub_zero] at t'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le t' t (fun i => ?_)
      (fun i => ((P i).call_span _).2)
    exact le_trans (sub_le_sub le_rfl (Law.put_mono _
      (neg_le_neg (le_add_of_nonneg_left hw))))
      ((le_max_right ..).trans ((P i).call_span _).1)


omit h in
/-- Used both for lifted bag mass and for the lower bound on price
of transferred stable cuts. -/
theorem tendsto_lift {t : ℝ} (h : R.Run u c t P P')
    (d : ℝ → ℝ) (r : ℝ) (aff : ∀ a b, d b = d a + (b-a)*r) (w : ℝ) :
    Tendsto (fun i => (X i).rank * d (w+c i) + (X i).mass * r)
      u (𝓝 (d w + t*r)) := by
  have l := (h.tendsto_rank.mul_const (d w)).add (h.tendsto_mass.mul_const r)
  rw [one_mul] at l
  refine l.congr (fun i => ?_)
  rw [aff w (w+c i)]
  ring

end Rot.Run
end OAI.NumberTheory.BSD
