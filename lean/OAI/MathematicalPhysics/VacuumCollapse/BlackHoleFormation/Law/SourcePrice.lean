module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Comparison
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.SourceMarket
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Price cocycle on E

We integrate along horizon generators, not nearby rays.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law

set_option autoImplicit false

public section
noncomputable section

open SmoothBranching

open Filter Set MeasureTheory
open scoped Topology Matrix.Norms.Elementwise
open SmoothBranching.ADS.Star (Core)

@[simp] lemma seam_zero (c : Core) : seam c 0 = 0 := by simp [seam]

lemma seam_succ (c : Core) (n : ℕ) : seam c (n + 1) = seam c n - c.T := by
  rw [seam, seam, Nat.cast_add, Nat.cast_one, add_mul, one_mul, neg_add]
  rfl

lemma unit_pos (ρ : ℝ) (c : Core) (n : ℕ) : 0 < unit ρ c n := Real.exp_pos _

@[simp] lemma price_self (c : Core) (t : ℝ) (x : V 3) : price c t t x = 0 := by
  simp [price]

@[simp] lemma bill_zero (c : Core) (x : V 3) : bill c x 0 = 0 := by
  simp [bill]

namespace Market
open SmoothBranching.Extensions

variable {c : Core} {ρ : ℝ} (b : Market ρ c) {t s u : ℝ} {x : V 3}
include b

lemma seam_nonpos (n : ℕ) : seam c n ≤ 0 :=
  neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg n) b.pos.le)

lemma seam_lt (n : ℕ) : seam c (n + 1) < seam c n := by
  rw [seam_succ]
  exact sub_lt_self _ b.pos

lemma trace_self (ht : t ≤ 0) (hx : rad x = 1) : traceAngle c t t x = x :=
  b.horizon.flow_label ht hx

lemma rad_trace (ht : t ≤ 0) (hs : s ≤ 0) (hx : rad x = 1) :
    rad (traceAngle c t s x) = 1 :=
  b.horizon.rad_flow hs (b.horizon.rad_label ht hx)

lemma trace_comp (ht : t ≤ 0) (hs : s ≤ 0) (u : ℝ) (hx : rad x = 1) :
    traceAngle c s u (traceAngle c t s x) = traceAngle c t u x := by
  unfold traceAngle
  rw [b.horizon.label_flow hs (b.horizon.rad_label ht hx)]

lemma trace_zero (s : ℝ) (hx : rad x = 1) : traceAngle c 0 s x = c.h.flow (s, x) := by
  rw [traceAngle, b.horizon.label_zero (mem_Iic.mpr le_rfl) hx]

lemma trace_cd (ht : t ≤ 0) (hs : s ≤ 0) (hx : rad x = 1) :
    ContDiffAt ℝ 3 (fun p : ℝ × ℝ × V 3 => traceAngle c p.1 p.2.1 p.2.2) (t,s,x) :=
  (b.horizon.cd_flow hs (b.horizon.rad_label ht hx)).comp (t,s,x)
    (contDiffAt_snd.fst.prodMk ((b.horizon.cd_label ht hx).comp (t,s,x)
      (contDiffAt_fst.prodMk contDiffAt_snd.snd)))

variable [Graph.SpeedAPI]

lemma rate_cd (ht : t ≤ 0) (hx : rad x = 1) :
    ContDiffAt ℝ 1 (fun p : ℝ × V 3 => rate c p.1 p.2) (t,x) := by
  have hr := b.reg (Graph.place (t,x) (c.h.r (t,x))) ht
  have hx0 : x ≠ 0 := rad_pos_iff.mp (hx.symm ▸ zero_lt_one)
  exact (Graph.alpha_cd (q := (t,x)) (k := 1) (by decide) (by decide) hx0
    (b.horizon.reg.pos ht hx) hr.1 hr.2.self_of_nhds _).comp (t,x) <|
    Graph.jet_cd (k := 1) (b.horizon.reg.cd ht hx) (by decide)

private lemma integrand_cd (ht : t ≤ 0) (hs : s ≤ 0) (hx : rad x = 1) :
    ContDiffAt ℝ 1 (fun p : ℝ × ℝ × V 3 =>
      rate c p.2.1 (traceAngle c p.1 p.2.1 p.2.2)) (t,s,x) :=
  (b.rate_cd hs (b.rad_trace ht hs hx)).comp (t,s,x)
    (f := fun p => (p.2.1, traceAngle c p.1 p.2.1 p.2.2))
    (contDiffAt_snd.fst.prodMk ((b.trace_cd ht hs hx).of_le (by decide : (1 : WithTop ℕ∞) ≤ 3)))

lemma price_cd (ht : t ≤ 0) (hs : s ≤ 0) (hx : rad x = 1) :
    ContDiffAt ℝ 1 (fun p : ℝ × ℝ × V 3 => price c p.1 p.2.1 p.2.2) (t,s,x) := by
  refine contDiffAt_fst.integral (n := 1) contDiffAt_snd.fst (r₀ := fun p =>
    rate c p.2 (traceAngle c p.1.1 p.2 p.1.2.2)) ?_ (by decide)
  intro r hr
  exact (b.integrand_cd ht (hr.2.trans (max_le ht hs)) hx).comp ((t,s,x),r)
    (f := fun p => (p.1.1,p.2,p.1.2.2))
    (contDiffAt_fst.fst.prodMk (contDiffAt_snd.prodMk contDiffAt_fst.snd.snd))

lemma price_time_cd (ht : t ≤ 0) (hs : s ≤ 0) (hx : rad x = 1) :
    ContDiffAt ℝ 1 (fun r => price c t r x) s :=
  (b.price_cd ht hs hx).comp s
    (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))

private lemma int_time (ht : t ≤ 0) (hs : s ≤ 0) (hx : rad x = 1) :
    ContDiffAt ℝ 1 (fun r => rate c r (traceAngle c t r x)) s :=
  (b.integrand_cd ht hs hx).comp s (f := fun r => (t,r,x))
    (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))

lemma integrable (ht : t ≤ 0) (hs : s ≤ 0) (hu : u ≤ 0) (hx : rad x = 1) :
    IntervalIntegrable (fun r => rate c r (traceAngle c t r x)) volume s u :=
  ContinuousOn.intervalIntegrable fun _ h =>
    (b.int_time ht (h.2.trans (max_le hs hu)) hx).continuousAt.continuousWithinAt

lemma price_deriv (ht : t ≤ 0) (hs : s ≤ 0) (hx : rad x = 1) :
    HasDerivAt (fun r => price c t r x) (rate c s (traceAngle c t s x)) s := by
  have hd := b.int_time ht hs hx
  obtain ⟨U, hsub, hU, hsU⟩ := mem_nhds_iff.mp (hd.eventually (by decide))
  simp only [subset_def, mem_ofPred] at hsub
  exact intervalIntegral.integral_hasDerivAt_right (b.integrable ht ht hs hx)
    (ContinuousAt.stronglyMeasurableAtFilter hU
      (fun y h => (hsub y h).continuousAt) _ hsU) hd.continuousAt

lemma price_deriv_zero (hs : s ≤ 0) (hx : rad x = 1) :
    HasDerivAt (fun r => price c 0 r x) (rate c s (c.h.flow (s,x))) s := by
  rw [← b.trace_zero _ hx]
  exact b.price_deriv le_rfl hs hx

lemma price_add (ht : t ≤ 0) (hs : s ≤ 0) (hu : u ≤ 0) (hx : rad x = 1) :
    price c t u x = price c t s x + price c s u (traceAngle c t s x) := by
  unfold price
  simp only [b.trace_comp ht hs _ hx]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (b.integrable ht ht hs hx) (b.integrable ht hs hu hx)).symm

lemma bill_succ (hx : rad x = 1) (n : ℕ) :
    bill c x (n+1) - bill c x n =
      price c (seam c n) (seam c (n+1)) (traceAngle c 0 (seam c n) x) := by
  rw [bill, bill, b.price_add le_rfl (b.seam_nonpos n) (b.seam_nonpos _) hx, add_sub_cancel_left]

lemma bill_steps (h : Premium c x) :
    ∃ δ > 0, ∃ C > 0, ∀ᶠ n in atTop, bill c x (n+1) - bill c x n ∈ Icc δ C := by
  obtain ⟨μ, hμ, C, hC, _, _, hp⟩ := h.step
  refine ⟨3 * μ, mul_pos (by norm_num) hμ, C, hC, ?_⟩
  filter_upwards [hp] with n hn
  rw [b.bill_succ h.rad]
  exact hn.1

lemma bill_positiveSteps (h : Premium c x) : PositiveSteps (bill c x) := by
  obtain ⟨δ,hδ,C,_,hC⟩ := b.bill_steps h
  exact ⟨δ,hδ,C,hC⟩

end Market

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law
