module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Drum.TubeDrum
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Stdlim
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Deriv
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Cap
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Caps

/-!
# Bounded input field for stationary composition
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

open SmoothBranching

open Filter SmoothBranching.Ultra
open scoped Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed ContDiff

set_option autoImplicit false

def baseCL : V 4 →L[ℝ] V 4 :=
  (txCLE 3).toContinuousLinearMap.comp ((0 : V 4 →L[ℝ] ℝ).prod (spCLM 3))

lemma baseCL_apply (x : V 4) : baseCL x = tx 0 (sp x) := rfl

namespace Jet

/-- Coordinate with time reset to zero. -/
def base (z : Zone) : Jet z (V 4) :=
  map baseCL (coord z)

lemma run_base {z : Zone} [UIdx] (x : z.Loc) : base z x = tx 0 (sp x.val) := rfl

lemma D_base {z : Zone} (Z : Jet z (V 4)) : D Z (base z) = Z.map baseCL := by
  rw [base, D_map, D_coord]

end Jet

namespace Drum

variable (d : Drum) (y : ∀ [UIdx], d.zone.Loc)

/-- Spatial limit, time set to zero. -/
def baseLim : V 4 := stdlim (Jet.base d.zone y)

theorem base_bound : ‖Jet.base d.zone y‖ ≲ 1 := by
  refine bound_one_iff.mpr ⟨2, Ev.of_forall ?_⟩
  intro i
  rw [abs_norm, Jet.run_base, norm_tx, norm_zero]
  refine max_le zero_le_two ((norm_le_rad _).trans ?_)
  rw [← two_sub_x]
  exact sub_le_self _ (d.good.x_pos y.property).le

theorem near_baseLim : Near (𝓝 (d.baseLim y)) (Jet.base d.zone y) :=
  near_stdlim _ (d.base_bound y)

theorem near_x_baseLim : Near (𝓝 (x (d.baseLim y))) (x y.val) := by
  have h := (d.near_baseLim y).map_nhds continuous_x.continuousAt
  simp only [Jet.run_base, x_tx] at h
  exact h

theorem x_baseLim_le : x (d.baseLim y) ≤ 0.66 :=
  (d.near_x_baseLim y).le (Near.const _) (Ev.of_forall fun [_] =>
    y.property.2.2.trans d.good.inner.2)

theorem x_baseLim_nonneg : 0 ≤ x (d.baseLim y) :=
  (Near.const _).le (d.near_x_baseLim y) (Ev.of_forall fun [_] => (d.good.x_pos y.property).le)

theorem x_baseLim_pos (h : 1 ≲ x y.val) : 0 < x (d.baseLim y) := by
  obtain ⟨C, -, h⟩ := h
  refine lt_of_le_of_ne (d.x_baseLim_nonneg y) ?_
  intro e
  have h' := (Near.const |(1:ℝ)|).le ((d.near_x_baseLim y).map_nhds
    (f := fun z => C * |z|) (continuous_const.mul continuous_abs).continuousAt) h
  simp [← e] at h'
  exact not_le_of_gt zero_lt_one h'

end Drum

namespace Jet

theorem base_pCap {d : Drum} (y : ∀ [UIdx], d.zone.Loc) (k : ℕ) :
    PCap y k false (base d.zone) 1 := by
  cases k with
  | zero => exact cap_zero_iff.mpr (d.base_bound y)
  | succ k =>
    refine Cap.step (d.base_bound y) fun i => ?_
    rw [D_base]
    exact Cap.map _ (Cap.const (bound_one_iff.mpr ⟨_, Ev.of_forall le_rfl⟩))

end Jet

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
