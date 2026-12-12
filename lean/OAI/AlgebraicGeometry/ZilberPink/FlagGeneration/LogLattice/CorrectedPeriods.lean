module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Meromorphic
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.GaugeGrowth

/-!
# Periods in the exponential gauge
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice
open Polynomial Matrix OAI.NumberTheory.Transcendence

open Filter _root_.Topology Coefficients PurePeriod Function.Periodic
open scoped Matrix.Norms.Operator

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Moderate, compatible period. -/
structure Orbit (B : ExponentialGauge n) (P : ℂ → GL n ℂ) : Prop where
  diff : ∀ᶠ z in high, DifferentiableAt ℂ (fun w => (P w).val) z
  step : ∀ᶠ z in high, (P (z+1)).val = B.T * (P z).val
  soft : Soft turn cost (fun z => (P z).val)
  soft_inv : Soft turn cost (fun z => ((P z)⁻¹).val)

def ExponentialGauge.correct (B : ExponentialGauge n) (P : ℂ → GL n ℂ) (z : ℂ) : GL n ℂ :=
  (B.guard z)⁻¹ * P z

lemma ExponentialGauge.inv_guard (B : ExponentialGauge n) :
    Soft turn cost (fun z => ((B.guard z)⁻¹).val) := by
  have u : Soft turn Complex.im (fun z => B.u z • B.adj z) :=
    (B.soft_u.mono turn_le_high).smul (B.soft_adj turn_le_high turn_axis)
  have v : Soft turn cost (fun z => (q z)⁻¹) :=
    Soft.self.of_le (.of_forall (fun z => (norm_inv _).le))
  refine (v.smul (u.trans (cost_growth.mono turn_le_high))).congr
    (.of_forall (fun z => ?_))
  dsimp only
  rw [B.adj_u, inv_smul_smul₀ (q_ne z)]
  rfl

namespace Orbit

variable {B : ExponentialGauge n} {P : ℂ → GL n ℂ}

lemma periodic (h : Orbit B P) :
    ∀ᶠ z in high, B.correct P (z+1) = B.correct P z := by
  filter_upwards [h.step] with z hz
  have e : B.guard (z+1) = B.guard 1 * B.guard z :=
    Units.ext (by change B.F _ = B.F _ * B.F _; rw [B.F_one,B.F_step])
  have ep : P (z+1) = B.guard 1 * P z := Units.ext
    (by change (P _).val = B.F 1 * _; rw [B.F_one,hz])
  rw [ExponentialGauge.correct,ExponentialGauge.correct,e,ep,inv_mul_eq_iff_eq_mul,
    mul_assoc,mul_inv_cancel_left]

lemma dc (h : Orbit B P) :
    ∀ᶠ z in high, DifferentiableAt ℂ (fun w => (B.correct P w).val) z := by
  filter_upwards [h.diff] with z dz
  exact (((B.F_der (-z)).differentiableAt.comp z (differentiableAt_id.neg)).mul dz)

lemma mer_correct (h : Orbit B P) :
    ∃ N : ℕ, Ext (fun z => q z ^ N • (B.correct P z).val) :=
  mer _ h.dc (h.periodic.mono (fun _ e => congrArg Units.val e))
    (B.inv_guard.mul h.soft)

lemma mer_inv (h : Orbit B P) :
    ∃ N : ℕ, Ext (fun z => q z ^ N • ((B.correct P z)⁻¹).val) := by
  refine mer _ ?_ (h.periodic.mono fun _ e => congrArg (fun x => (x⁻¹).val) e) ?_
  · filter_upwards [h.dc] with z dz
    simp only [← Ring.inverse_unit]
    exact (differentiableAt_inverse (B.correct P z).isUnit).comp z dz
  · simp only [ExponentialGauge.correct, _root_.mul_inv_rev, inv_inv]
    exact h.soft_inv.mul ((B.soft_F turn_le_high turn_axis).trans
      (cost_growth.mono turn_le_high))

lemma extends_correct (h : Orbit B P) (w : Polylog P) :
    Ext (fun z => (B.correct P z).val) := by
  obtain ⟨N,e⟩ := h.mer_correct
  refine Ext.recover N e ?_
  refine (B.u_decay ((B.soft_adj imray_le_high ray_axis).mul w.1)).congr'
    (.of_forall fun z => ?_)
  dsimp only
  rw [← Matrix.smul_mul, B.adj_u, Matrix.smul_mul]
  rfl

lemma extends_inv (h : Orbit B P) (w : Polylog P) :
    Ext (fun z => ((B.correct P z)⁻¹).val) := by
  obtain ⟨N,e⟩ := h.mer_inv
  refine Ext.recover N e (q_decay imray_le_high ?_)
  simp only [ExponentialGauge.correct, _root_.mul_inv_rev, inv_inv]
  exact w.2.mul (B.soft_F imray_le_high ray_axis)

lemma nil (h : Orbit B P) (w : Polylog P) : IsNilpotent B.res := by
  rw [B.simple_of_soft_inv]
  · exact B.nil
  obtain ⟨_,e⟩ := h.extends_correct w
  refine ((Soft.of_tendsto (e.tends.mono_left imray_le_high)).mul w.2).congr
    (.of_forall fun z => ?_)
  dsimp only
  rw [← Units.val_mul, ExponentialGauge.correct, mul_assoc, mul_inv_cancel, mul_one]
  rfl
