module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Basepoint
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.VerticalStep
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.FrameCalibration
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Bounds
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GrowthBounds.Maxima

/-!
# Gauge sizes
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

open Transport OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι}
variable {n : Type} [DecidableEq n] [Fintype n]

lemma both_complexify (D : GL n ℝ) : both (complexify D) = both D := by
  have e (D : GL n ℝ) : ‖(complexify D).val‖ = ‖D.val‖ := by
    refine le_antisymm ((norm_le_iff (norm_nonneg _)).mpr ?_)
      ((norm_le_iff (norm_nonneg _)).mpr ?_)
    · intro i j
      refine (Complex.norm_real (D.val i j)).trans_le ?_
      exact D.val.norm_entry_le_entrywise_sup_norm
    · intro i j
      rw [← Complex.norm_real]
      exact (complexify D).val.norm_entry_le_entrywise_sup_norm
  rw [both,both,← map_inv,e,e]

open Real Filter
open FlagGeneration.GrowthBounds

private lemma starting (b : NearbyMark B) {Z : Set B.D.Mark} (fin : Z.Finite) :
    ∃ r : ℝ, 1 ≤ r ∧ ∀ z : Z, exp (-(r/2)) ≤ b.rad z := by
  have := fin.fintype
  apply Eventually.exists (f := atTop)
  refine (eventually_ge_atTop 1).and (eventually_all.mpr fun z => ?_)
  filter_upwards [eventually_ge_atTop (-log (b.rad z)*2)] with r hr
  exact (le_log_iff_exp_le (b.pos z)).mp (by linarith)

private lemma growth {s} : BoundExists fun u =>
    ∀ {m C}, WithinBound ⟨m,.two⟩ C s → ∀ t : FlagGeneration.GrowthBounds.Scale, WithinBound ⟨m,t⟩ (exp (C * log t.val)) u := by
  start_ticket
  intro m C k t
  change |_| ≤ t.val ^ _
  rw [abs_of_pos (exp_pos _)]

  exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (WithinBound.zceiling.pay k)
    (log_nonneg t.one_le))).trans_eq (by rw [exp_nat_mul,exp_log (zero_lt_one.trans_le t.one_le)])

namespace UniformPeriod

open Groups (FI)
variable [Tangent.Current]
variable {n : ℕ → FI} {b : NearbyMark B} {V : ∀ m, PeriodVariation B (n m)}
variable {c : ∀ m, BoundaryVariation b (V m)} {G : VariationBase B}
variable (h : UniformPeriod G c)
include h

private lemma fixed {Z : Set B.D.Mark} (fin : Z.Finite) (r : ℝ) : BoundExists fun u =>
    ∀ m z, z ∈ Z → WithinBound ⟨m,.two⟩ (complexify (gauge b (V m) z r)) u := by
  have := fin.fintype
  let v (z : Z) := h.read (b.seat z (logRay r))
  exact ⟨_,fun m z hz => WithinBound.gather (fun x => (v x).bill) ⟨z,hz⟩
    ((v ⟨z,hz⟩).pay m _ (gauge_reads b (h.good m) z r))⟩

theorem gauge_size {S : Set B.D.Mark} (W : Window S) : Generous fun m K =>
    ∀ y ∈ S, ∀ d t : ℝ, 1 ≤ d → bulk B y ≤ exp d → K*d ≤ t →
      both (gauge b (V m) y t) ≤ t ^ K := by
  obtain ⟨Z,T,k,fin,kp,tr⟩ := Trail.travel b W
  obtain ⟨r,rp,rad⟩ := starting b fin
  start_wallet 4
  intro m K w y hy d t hd hdy ht
  have cg {x : ℝ} (h : x ≤ K) := (mul_le_mul_of_nonneg_right h (zero_le_one.trans hd)).trans ht
  have kl : (K:ℝ) ≤ t := (le_mul_of_one_le_right (Nat.cast_nonneg _) hd).trans ht
  have two : (2:ℝ) ≤ K := WithinBound.fixed.zpay w
  let s : OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GrowthBounds.Scale := ⟨t,two.trans kl⟩
  obtain ⟨z,hz,p⟩ := tr y hy d t hd hdy (cg (WithinBound.fixed.zpay w))
  have f := p (h.good m)
  have g := vertical_step b (h.good m) z rp (rad ⟨z,hz⟩) ((WithinBound.fixed.zpay w).trans kl)
  have dist := g.trans ((f.mono (mul_le_mul_of_nonneg_left
    (log_le_log (by positivity) (cg two)) (mul_nonneg kp (zero_le_one.trans cap_ge_one)))).symm)
  rw [← add_mul,← add_mul] at dist
  have bound := dist.control (gauge_reads b (h.good m) z r) (gauge_reads b (h.good m) y t)
  have cost := (growth.pay
    ((WithinBound.fixed (x := 128+k)).mul (h.roof.pay m)) s).zprice bound
  have light := WithinBound.zgl ((h.rank m).zthaw s) (((h.fixed fin r).pay m z hz).zthaw s) cost
  rw [mul_inv_cancel_left] at light
  rw [← both_complexify]
  exact light.zboth.zup.trans (pow_le_pow_right₀ s.one_le (w.get _))

end UniformPeriod
end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
