module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Canvas.PastLaunchCanvas
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastLaunchScales

/-!
# Core-preserving updates; screen projection

Conventions for interfacing the launch problem:

* `Move g y`: in the short slab containing the launch, replace the
  exterior compact metric while making no change near the pulse
  (SB ADg2; here the core through which we make no change has some
  extra margin). `overcoat` similarly replaces the exterior of a
  solution meeting it at launch.
* `scrTF` is our convention for the screen calculation in the
  Cartesian chart (e.g., when measuring the launch density).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section

noncomputable section

open Canvas Filter
open scoped ContDiff Real Matrix Topology

/-- Orthogonal projection onto the screen (`rad θ = 1`). -/
def scrProj (θ : V 3) : Mat 3 3 := 1 - Matrix.vecMulVec θ θ

/-- Tracefree part after orthogonal projection onto
the spatial screen. Intended for `rad θ = 1`. -/
def scrTF (θ : V 3) (g : Mat 4 4) : Mat 3 3 :=
  let B := scrProj θ * g.submatrix Fin.succ Fin.succ * scrProj θ
  B - (B.trace / 2) • scrProj θ

/-- Frobenius norm squared. -/
def scrSq (g : Mat 3 3) : ℝ :=
  ∑ i, ∑ j, (g i j)^2

theorem scrSq_nonneg (g : Mat 3 3) : 0 ≤ scrSq g :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

variable [Request] [Design] [Moment]

/-- Change the exterior `g` to `y` in `|s| ≤ 8 * r0`, s the clock.
No validity imposed near the core; exact agreement through `500 * r0`. -/
def Move (g y : V 4 → Mat 4 4) : Prop :=
  ∀ p : V 4, |p 0| ≤ 8 * r0 → rad (sp p) ≤ π / 2 →
    (rad (sp p) ≤ 500 * r0 → y =ᶠ[𝓝 p] g) ∧
    (100 * r0 ≤ rad (sp p) → Valid 1 ∞ y p)

/-- Paste inner `z` to updated exterior `y`. -/
def overcoat (y z : V 4 → Mat 4 4) (p : V 4) : Mat 4 4 :=
  if rad (sp p) ≤ 300 * r0 then z p else y p

variable {g y z : V 4 → Mat 4 4} {p : V 4}

theorem Move.refl
    (h : ∀ p : V 4, |p 0| ≤ 8 * r0 → rad (sp p) ≤ π / 2 →
      100 * r0 ≤ rad (sp p) → Valid 1 ∞ g p) :
    Move g g :=
  fun p ht hr => ⟨fun _ => .rfl, h p ht hr⟩

theorem Move.rev [Canvas.API] (h : Move g y) : Move (rev g) (rev y) := by
  intro p ht hr
  obtain ⟨he, hv⟩ := h (timeFlip p)
    (by rwa [timeFlip_coord, abs_neg]) (by rwa [sp_timeFlip])
  rw [sp_timeFlip] at he hv
  refine ⟨fun hp => ?_, fun hp => API.valid_rev (hv hp)⟩
  filter_upwards [API.smooth_timeFlip.continuous.continuousAt.eventually (he hp)] with q hq
  rw [Canvas.rev, Canvas.rev, hq]

theorem rev_overcoat (y z : V 4 → Mat 4 4) :
    rev (overcoat y z) = overcoat (rev y) (rev z) := by
  funext p
  rw [rev, overcoat, overcoat, sp_timeFlip]
  split <;> rfl

theorem overcoat_inner (hr : rad (sp p) < 300 * r0) : overcoat y z =ᶠ[𝓝 p] z := by
  have hc : ContinuousAt (fun q => rad (sp q)) p :=
    (continuous_rad.comp continuous_sp).continuousAt
  filter_upwards [hc.eventually (gt_mem_nhds hr)] with q hq
  exact ite_eq_left (le_of_lt hq)

theorem overcoat_outer (hr : 300 * r0 < rad (sp p)) : overcoat y z =ᶠ[𝓝 p] y := by
  have hc : ContinuousAt (fun q => rad (sp q)) p :=
    (continuous_rad.comp continuous_sp).continuousAt
  filter_upwards [hc.eventually (lt_mem_nhds hr)] with q hq
  exact ite_eq_right (not_le_of_gt hq)

theorem overcoat_congr (he : y =ᶠ[𝓝 p] z) :
    overcoat y z =ᶠ[𝓝 p] y ∧ overcoat y z =ᶠ[𝓝 p] z := by
  have e : overcoat y z =ᶠ[𝓝 p] y := he.mono fun q hq => by simp only [overcoat, hq, ite_self]
  exact ⟨e, e.trans he⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
