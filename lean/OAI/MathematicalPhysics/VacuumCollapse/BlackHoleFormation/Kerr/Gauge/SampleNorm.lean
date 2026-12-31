module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge.FeedLow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps

/-!
# Trace lemma and measurement bound
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge

set_option autoImplicit false
noncomputable section

open SmoothBranching SmoothBranching.Extensions
open SmoothBranching.CEFE
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {n : ℕ}

public lemma jnorm_affine_le {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : F → G} {L : E →L[ℝ] F} {a : F} {x : E}
    (hL : ‖L‖ ≤ 1) (hf : ContDiffAt ℝ n f (L x + a)) :
    jnorm n (fun y => f (L y + a)) x ≤ jnorm n f (L x + a) :=
  (jnorm_comp_clm L (hf.comp (L x) (contDiffAt_id.add contDiffAt_const))).trans_eq (by
    rw [max_eq_left hL, one_pow, one_mul]
    exact jnorm_comp_add_right n f a _)

variable {t : ℝ} {y : V 3}

public lemma jnorm_slice_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V 4 → E} (hf : ContDiffAt ℝ n f (tx t y)) :
    jnorm n (fun u => f (tx t u)) y ≤ jnorm n f (tx t y) := by
  let L : V 3 →L[ℝ] V 4 := (txCLE 3).toContinuousLinearMap.comp (.inr ..)
  have e (u : V 3) : tx t u = L u + tx t 0 := by
    change _ = tx 0 u + _
    rw [← tx_add, zero_add, add_zero]
  rw [funext (fun u => congrArg f (e u)), e y]
  refine jnorm_affine_le (L.opNorm_le_bound zero_le_one (fun v => ?_)) (by rwa [← e])
  change ‖tx 0 v‖ ≤ _
  rw [norm_tx, one_mul, norm_zero, max_eq_right (norm_nonneg _)]

public lemma jnorm_snapshot {a : V 4 → Frm TAlg} (ha : ContDiffAt ℝ n a (tx t y)) :
    jnorm n (snapshot a t) y ≤ jnorm n a (tx t y) :=
  (jnorm_pi_le_iff (cd_snapshot ha) (jnorm_nonneg ..)).mpr fun i =>
    (jnorm_slice_le (contDiffAt_pi.mp ha i.succ)).trans (jnorm_apply ha i.succ)

public lemma belt_nonempty {r : ℝ} (hr : 0 ≤ r) : (belt r).Nonempty := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V 3)
  refine ⟨(7/4 : ℝ) • dir v, ?_⟩
  change |2 - rad _ - 1/4| ≤ r
  rw [rad_smul, rad_dir hv]
  norm_num
  exact hr

/-- Control the measurement by the spacetime jet at a single event. -/
public lemma exists_measure_le [Ctrl] [CtrlLow] :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : V 4 → Frm TAlg) (t : ℝ),
      (∀ y ∈ belt 0.01, ContDiffAt ℝ 2 a (tx t y)) →
      ∃ y ∈ belt 0.01, ‖Ctrl.measure (snapshot a t)‖ ≤ C * jnorm 2 a (tx t y) := by
  obtain ⟨C, hC, h⟩ := CtrlLow.bound
  refine ⟨C, hC, fun a t ha => ?_⟩
  have hc (y) (hy : y ∈ belt 0.01) := cd_snapshot (ha y hy)
  have hn : ContinuousOn (jnorm 2 (snapshot a t)) (belt 0.01) := fun y hy =>
    (ContDiffAt.continuousAt_jnorm (k := 2) (hc y hy)).continuousWithinAt
  obtain ⟨y, hy, hm⟩ := (isCompact_belt 0.01).exists_isMaxOn
    (belt_nonempty (by norm_num)) hn
  exact ⟨y, hy, (h _ _ hc fun _ hy' => (hm hy').trans (jnorm_snapshot (n := 2) (ha y hy))).1⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge
