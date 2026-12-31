module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.IVPairMetric
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.WardCore
import all OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.WardCore
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.PrismWard

/-!
# Transferring the ward into either chamber
-/

set_option autoImplicit false

open SmoothBranching
open Branching.Cyl SmoothBranching.Cyl Set
open scoped Matrix

local notation "R" => (0.099 : ℝ)

lemma dist_rev (x y : V 4) : dist (revT x) (revT y) = dist x y := by
  rw [dist_eq_norm, revT, revT, ← tx_sub, norm_tx, neg_sub_neg, norm_sub_rev (y 0),
    ← norm_tx, tx_sub, tx_sp, tx_sp, dist_eq_norm]

lemma pull_rev (g : Fabric) (x : V 4) :
    Coord.pullback (place .i) (Cyl.met (PRS.face true g)) x =
      pull (Coord.pullback (place .f) (Cyl.met g) (revT x)) (jacmat revT x) := by
  have e : back .i (PRS.face true g) = revMet (geP g) := by rw [geP_mirror, revMet_revMet]
  rw [← exp_back, ← exp_back, e, revMet, jac_revT, smul_pull]
  simp [scaleLog, geP]

open SmoothBranching.Coord in
/-- On a chamber patch containing a short band,
exclude homotheties by a PrismWard witness. -/
public theorem no_symmetry [KillingAPI] {g : Cyl.Fabric} (hw : PrismWard g)
    {ch : Cyl.Ch} (hc : ch = .i ∨ ch = .f)
    {U : Set (V 4)} (ho : IsOpen U) (hu : IsPreconnected U) {m}
    (metric : ∀ z ∈ U, IsMetricAt 2 m z) (eq : EqOn (pullback (Cyl.place ch) (Cyl.met g)) m U)
    {a b : ℝ} (ht : a + 0.1 ≤ b)
    (band : ∀ z, |rad (sp z) - R| < 0.0001 → z 0 ∈ Ioo a b → z ∈ U) :
    NoHomothety m U := by
  have hl : 0 < R := by norm_num
  let x := R • dir (1 : V 3)
  have hx : rad x = R := by simp only [x, rad_smul, abs_of_pos hl, rad_dir one_ne_zero, mul_one]
  let t := (a+b)/2
  have hp : (0 : ℝ) < 0.00001 := by norm_num
  have hs : Metric.ball (tx t x) 0.00001 ⊆ U := by
    intro z hz
    apply band
    · have h := Cal.PrismWard.ball_rad (Metric.ball_subset_closedBall hz)
      rw [sp_tx, hx] at h
      exact h.trans_lt (by norm_num)
    · have hd := (norm_le_pi_norm (z-tx t x) 0).trans_lt
        (dist_eq_norm z (tx t x) ▸ Metric.mem_ball.mp hz)
      rw [Pi.sub_apply, tx_zero, Real.norm_eq_abs, abs_lt] at hd
      dsimp [t] at hd
      constructor <;> linarith only [hd.1, hd.2, ht]
  rcases hc with rfl|rfl
  · refine (hw.inner t x hx).transfer Metric.isOpen_ball ⟨_, Metric.mem_ball_self hp⟩
      ho hu metric id hs (fun _ _ => contDiffAt_id)
      (by simp [jacmat_id]) one_ne_zero (fun z hz => ?_)
    rw [one_smul]
    conv_rhs => rw [pullback]
    rw [id_eq, ← eq (hs hz)]
    simp [pull, jacmat_id]
  · have hm : MapsTo Cyl.revT (Metric.ball (tx (-t) x) 0.00001) U := by
      intro z hz
      apply hs
      rw [Metric.mem_ball, show tx t x = Cyl.revT (tx (-t) x) by simp, dist_rev]
      exact hz
    refine ((hw.rev true).inner (-t) x hx).transfer Metric.isOpen_ball
      ⟨_, Metric.mem_ball_self hp⟩ ho hu metric _ hm
      (fun _ _ => Cyl.contDiff_revT.contDiffAt.of_le (by decide))
      (fun _ _ => Cyl.jac_revT _ ▸ Cyl.det_revM_ne) one_ne_zero (fun z hz => ?_)
    rw [one_smul]
    conv_rhs => rw [pullback]
    rw [← eq (hm hz)]
    exact pull_rev _ _

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.PrismWard
