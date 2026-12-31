module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Pass.Pass
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeCalibration

/-!
# Axis bearings

Given the axis curve of a tape, in outer coordinates, the negative
label-gradient gives a momentum. In master coordinates we have an
exact ray for a master host. Here we need the installed host; we
have ray motion up to negligible error.

This is for EOpt (for building sites).
See `BearingAPI` for theorem and discussion.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Bearing

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Ribbon
open Ep (K shutter)
open scoped Accelerate

variable [Epoch] (R : Region) (j : Task)

/-- Phase at an axis event. -/
def phase [Cur] (v : Site) (q : X 4) : Ray.Phase 3 :=
  (X.tail q, X.tail (-jac (Pass.read R j v) q 0))

variable (v : ℋ Site)

/-- Testing the tape axis at one cylinder time. Along q, placed
and mapped to master coordinates, we're at tape address (label u,
transverse zero, tick). Placement and momentum bounds. -/
structure Test (u t : ℋ ℝ) (q : ℋ (ℝ → X 4)) (tick : ℋ (ℝ → ℝ)) : Prop where
  lens : Ev v.lens.Ok
  box : Ev (ixt u 0 (tick t) ∈ (R.roster v.lens).box)
  curve :
    Ev (DifferentiableAt ℝ q t ∧ DifferentiableAt ℝ tick t ∧ 0 < deriv tick t ∧
      ∀ᶠ s in nhds t, q s 0 = s ∧ R.master (j.place v.a (q s)) =
        R.roster.place R.tapes v.lens (ixt u 0 (tick s)))
  visible : Ev (j.place v.a (q t) ∈ R.visible ∧ R.projects (j.place v.a (q t)))
  time : Ev (∀ x, j.place v.a x 0 = x 0)
  jac (x : ℋ (X 4)) : K.Negl (x - q t) →
    ordinary.Drift 3 (j.place v.a) x (fun _ => 1) 1
  det : Ev ((StableAttractors.jac (j.place v.a) (q t)).det ≠ 0)
  inv : K.Modt (StableAttractors.jac (j.place v.a) (q t)).det⁻¹
  momentum : K.Mag 0 ‖(phase R j v (q t)).2‖

/-- At a phase negligibly close to the test phase, the field predicts
axis motion. In regular cylinders: if inside cylinder range and
position and velocity are tracking a ruling, so is momentum direction. -/
structure Accurate (t : ℋ ℝ) (q : ℋ (ℝ → X 4)) (z : ℋ (Ray.Phase 3)) : Prop where
  flow :
    K.Negl (deriv (phase R j v ∘ q) t - j.field v.a R (t, z))
  direction : j.tail = false → Ev (q t ∈ Cyl.tube 1) →
    ∀ r : ℋ ℝ, K.g.Dom (q t - (v.lens.ruling R).pt r) shutter →
      K.g.Dom (deriv q t - Ep.ruleVel v.lens R.rulingSide r) shutter →
        K.g.Dom ((Ray.dir z).2 - (v.lens.ruling R).dir r) shutter

/-- Accuracy at each test. -/
def Alignment : Prop :=
  ∀ R j (v : ℋ Site) (u t : ℋ ℝ) (q : ℋ (ℝ → X 4)) (tick : ℋ (ℝ → ℝ)), Test R j v u t q tick →
    ∀ z : ℋ (Ray.Phase 3), K.Negl (z - phase R j v (q t)) →
      Accurate R j v t q z

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Bearing
