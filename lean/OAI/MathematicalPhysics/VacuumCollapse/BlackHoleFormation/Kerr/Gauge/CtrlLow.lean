module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge.Ctrl
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Thread.Thread
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.Raw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNorm

/-!
# Exterior Kerr controller: regularity and low-order bound
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge

set_option autoImplicit false
noncomputable section
open SmoothBranching

open SmoothBranching.CEFE Ctrl Set
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-- Closed belt around the repelling radial value. -/
def belt (r : ℝ) : Set (V 3) := {y | |2 - rad y - 1/4| ≤ r}

lemma belt_mono {r s : ℝ} (h : r ≤ s) : belt r ⊆ belt s :=
  fun _ hy => le_trans hy h

lemma isCompact_belt (r : ℝ) : IsCompact (belt r) := by
  have hc : IsClosed (belt r) :=
    isClosed_le (((continuous_const.sub continuous_rad).sub continuous_const).abs)
      continuous_const
  exact (isCompact_rad_le (2-1/4+r)).of_isClosed_subset hc (fun y hy => by
    change |2 - rad y - 1/4| ≤ r at hy
    change rad y ≤ _
    linarith only [(abs_le.mp hy).1])

class CtrlLow [Ctrl] : Prop where
  bound : ∃ C : ℝ, 0 < C ∧ ∀ (a : Snapshot) (b : ℝ),
    (∀ y ∈ belt 0.01, ContDiffAt ℝ 2 a y) →
    (∀ y ∈ belt 0.01, jnorm 2 a y ≤ b) →
    ‖measure a‖ ≤ C*b ∧ ∀ y, ‖prim a y‖ ≤ C*b
  congr {a a' : Snapshot} : EqOn a a' (belt 0.01) →
    measure a = measure a' ∧ prim a = prim a'
  smooth_prim {a : Snapshot} : (∀ y ∈ belt 0.01, ContDiffAt ℝ ∞ a y) →
    ContDiff ℝ ∞ (prim a)
  prim_act (a : Snapshot) (z : V 4) : (prim a (sp z)).act (Model.I z) = 0
  smooth_carry (s : ℝ) {y : V 3} (hy : y ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : ℝ × V 3 => carry p.1 p.2) (s,y)
  carry_zero (y : V 3) (v : TAlg) : carry 0 y v = v
  carry_act {s : ℝ} (hs : 0 ≤ s) {z : V 4} (hz : x z ∈ Icc (-0.05) 0.8) {v : TAlg} :
    v.act (Model.I (Thread.flow (-s) z)) = 0 →
    (carry s (sp z) v).act (Model.I z) = 0

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge
