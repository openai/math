module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GraphRadial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray

/-!
# Tiny-disk steering: readings on a round test surface

We prescribe three quantities in angular jets at the north pole, on
the *trial* surface `r = R` of constant radius. All are local on the
metric (no graph transform in the steering solve!). Simultaneously
prescribing the characteristic speed ensures later that we can read
the other two on the actual edge in a small disk to high accuracy.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Toll

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter SmoothBranching.Bichar
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

/-- Readings at time `t`, radius `r`, unit direction `w`.
* Outward speed for the radial wave covector.
* "Toll", the log-multiplier accrual per shrinking time along this characteristic.
* Angular velocity per shrinking time.

Thus for the last two, the time direction is **decreasing** E time `t`. -/
@[expose] public def read (g : Met) (t r : ℝ) (w : V 3) : ℝ × ℝ × V 3 :=
  let z := tx t (r • w)
  (ham (g z) w,
    force g z w ⬝ᵥ w,
    -fderiv ℝ angle (r • w) (Bichar.vel (g z) w))

public lemma slope {u : Met} {t r : ℝ} {v : V 3}
    (hu : DifferentiableAt ℝ u (tx t (r • v))) (hs : Sliced (u (tx t (r • v))))
    (hv : v ≠ 0) :
    HasDerivAt (fun r => (read u t r v).1) (-(read u t r v).2.1) r := by
  let z := tx t (r • v)
  have hm := (cd_ham hs hv).differentiableAt_one
  have h : DifferentiableAt ℝ (fun y => ham (u y) v) z :=
    hm.comp (f := fun y => (u y, v)) z (hu.prodMk (differentiableAt_const v))
  have hr : HasDerivAt (fun r => r • v) v r := by
    let L := ContinuousLinearMap.toSpanSingleton ℝ v
    have hL : L 1 = v := one_smul ℝ v
    change HasDerivAt L v r
    exact hL ▸ L.hasFDerivAt.hasDerivAt
  change HasDerivAt _ (-(force u z v ⬝ᵥ v)) _
  rw [force_dot, neg_neg]
  exact h.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_const _ t).tx hr)

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Toll
