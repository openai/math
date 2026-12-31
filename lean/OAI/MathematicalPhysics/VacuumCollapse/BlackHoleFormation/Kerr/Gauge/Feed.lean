module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge.Ctrl
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge.Period
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Thread.Thread

/-!
# Exterior feedback

This file defines `Play`, the driver law during a period.
No assumptions on the linear readouts needed here.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge

set_option autoImplicit false
noncomputable section

open SmoothBranching
open SmoothBranching.CEFE Thread
open Filter Set
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed Topology ContDiff

/-! ## Cutoff -/

/-- The measurement shell cutoff (as a function of x). -/
def cutoff (ρ : ℝ) : ℝ :=
  Real.smoothTransition (2 - 125000 * (ρ - 1/4)^2)

lemma cutoff_cd : ContDiff ℝ ∞ cutoff :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul
    ((contDiff_id.sub contDiff_const).pow 2)))

lemma cutoff_one {ρ : ℝ} (h : |ρ - 1/4| ≤ 0.002) : cutoff ρ = 1 :=
  Real.smoothTransition.one_of_one_le (by
    have h' := sq_le_sq.mpr (h.trans (le_abs_self _))
    linarith only [h'])

lemma cutoff_zero {ρ : ℝ} (h : 0.004 ≤ |ρ - 1/4|) : cutoff ρ = 0 :=
  Real.smoothTransition.zero_of_nonpos (by
    have h' := sq_le_sq.mpr ((abs_of_pos (by norm_num : 0 < (0.004 : ℝ))).le.trans h)
    linarith only [h'])

lemma cutoff_bounds (ρ : ℝ) : cutoff ρ ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-! ## Feedback -/

variable [Ctrl]

/-- Target infinitesimal gauge determined by a sample (data at a single time). -/
@[expose] def target (α : Snapshot) (y : V 3) : TAlg :=
  cutoff (2 - rad y) • Ctrl.prim α y

lemma target_zero (α : Snapshot) {y : V 3}
    (h : 0.004 ≤ |2 - rad y - 1/4|) : target α y = 0 := by
  rw [target, cutoff_zero h, zero_smul]

/-- Carried version of target; parallel along threads. -/
@[expose] def launched (s : ℝ) (z : V 4) (α : Snapshot) : TAlg :=
  Ctrl.carry s (sp z) (target α (sp (flow (-s) z)))

/-- From sample to driver. Time `s` since sample, position `sp z`. -/
def feed (s : ℝ) (z : V 4) : Snapshot →ₗ[ℝ] TAlg where
  toFun α := -bump s • launched s z α
  map_add' α β := by
    simp only [launched, target, map_add, Pi.add_apply, smul_add]
  map_smul' c α := by
    rw [launched, launched, target, target, map_smul Ctrl.prim, Pi.smul_apply, smul_comm _ c,
      map_smul, RingHom.id_apply, smul_comm _ c]

lemma feed_apply (s : ℝ) (z : V 4) (α : Snapshot) :
    feed s z α = -bump s • launched s z α := by
  unfold feed; rfl

lemma feed_stationary (s : ℝ) {z z' : V 4} (h : sp z = sp z') :
    feed s z = feed s z' := by
  refine LinearMap.ext fun α => ?_
  rw [feed_apply, feed_apply, launched, launched, h, sp_flow_stationary h]

lemma feed_zero_time {s : ℝ} (h : s ≤ 1 ∨ 2 ≤ s) (z : V 4) (α : Snapshot) :
    feed s z α = 0 := by
  rw [feed_apply, bump_zero h, neg_zero, zero_smul]

lemma feed_zero_space (s : ℝ) {z : V 4} (hx : x z < 2) (h : 0.01 ≤ |x z - 1/4|)
    (α : Snapshot) : feed s z α = 0 := by
  rcases le_or_gt s 1 with hl|hl
  · exact feed_zero_time (.inl hl) _ _
  rcases le_or_gt 2 s with hu|hu
  · exact feed_zero_time (.inr hu) _ _
  have h' : 0.004 ≤ |x (flow (-s) z) - 1/4| := by
    rw [x_flow_of_nonpos hx (neg_nonpos.mpr (zero_le_one.trans hl.le)), shift,
      add_sub_cancel_left, abs_mul, abs_of_pos (Real.exp_pos _)]
    have he : (0.5:ℝ) ≤ Real.exp (-s / 4) :=
      le_trans (by linarith only [hu]) (Real.add_one_le_exp _)
    exact le_trans (by norm_num) (mul_le_mul h he (by norm_num) (abs_nonneg _))
  rw [feed_apply, launched, target_zero α h', map_zero, smul_zero]

/-! ## Playing during a period -/

/-- A spatial sample form. -/
@[expose] def snapshot (a : V 4 → Frm TAlg) (T : ℝ) : Snapshot :=
  fun y i => a (tx T y) i.succ

/-- Driver law at a point and relative to a given sample time T.
`a` is a spacetime connection perturbation; `r` a parameter rate. -/
@[expose] def Play (a : V 4 → Frm TAlg) (r : ℝ → V 4) (T : ℝ) (z : V 4) : Prop :=
  r (z 0) = bump (z 0 - T) • Ctrl.measure (snapshot a T) ∧
    ∑ i, X z i • a z i = feed (z 0 - T) z (snapshot a T)

/-- Driver law over part of a period. -/
@[expose] def OnBeat (S : Set (V 4)) (a : V 4 → Frm TAlg) (r : ℝ → V 4) (T : ℝ) : Prop :=
  ∀ z ∈ S, z 0 ∈ Icc T (T + 32) → Play a r T z

lemma Play.zero (T : ℝ) (z : V 4) : Play 0 0 T z := by
  rw [Play, show snapshot 0 T = 0 from rfl, map_zero, map_zero]
  simp only [Pi.zero_apply, smul_zero, Finset.sum_const_zero, and_self]

lemma Play.sub {a a' : V 4 → Frm TAlg} {r r' : ℝ → V 4} {T : ℝ} {z : V 4}
    (h : Play a r T z) (h' : Play a' r' T z) : Play (a - a') (r - r') T z := by
  rw [Play, show snapshot (a - a') T = snapshot a T - snapshot a' T from rfl,
    map_sub, smul_sub, ← h.1, ← h'.1, map_sub, ← h.2, ← h'.2]
  simp only [Pi.sub_apply, smul_sub, Finset.sum_sub_distrib, and_self]

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge
