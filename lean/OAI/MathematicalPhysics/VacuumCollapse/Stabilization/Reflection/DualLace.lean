module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Cuff
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.IVPairTime
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole.Pot
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Reflection

open Stabilization

/-!
# Gauge threads

A metric mode is here given as a chamber variation `h`. An adjoint tester
`w` pairs against accelerations. We lace them together by endpoint
time reversal and a pure gauge term. This relation can be stated without
mention of the mode equations, and used e.g. on light rays.

In applications `u` and `v` describe a single background metric in two
time orientations (shrinking and expanding chambers); `h` and `w`
are based at `u` and `v`, respectively.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open Stabilization.Branching

open Set Stabilization.Branching.Ha SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Cyl SmoothBranching.WJ
open SmoothBranching.Stab.Pole (sun)
open scoped Matrix

local notation "U" => Ground (Ten ℝ)

abbrev radius := rflip 0.130

/-- The actual gauge identity through the edge of the active shop. All
fields here are still global torus representatives. -/
def ThreadEq (c : Ch) (u v h w : U) (a : Ground (V 4)) : Prop :=
  ∀ x : V 4, rad (sp x) ≤ radius →
    dGland c u h x + EAlg.lie (j1 (gland c u) x) (j1 a.uncurry x) =
      pullMat revM *ᵥ
        ((Reduced.normE (v.uncurry (revT x)))ᵀ⁻¹ *ᵥ w.uncurry (revT x))

def Inside {E : Type*} [Zero E] (f : Ground E) : Prop :=
  ∀ x : V 4, sp x ∈ cube → radius ≤ rad (sp x) → f.uncurry x = 0

def Thread (c : Ch) (P : ℝ) (u v h w : U) : Prop :=
  ∃ a : Ground (V 4), ContDiff ℝ 2 a.uncurry ∧ ThreadEq c u v h w a ∧
    (c = .i → ∀ t, a (t+P) = sun P • a t) ∧
    (c = .e → Inside a)

variable {d : ℕ}

def Lace (c : Ch) (P : ℝ) (u v : U) (y z : Fin d → U) : Prop :=
  ∃ A : Mat d d, A.det ≠ 0 ∧ ∀ i, Thread c P u v (y i) (∑ j, A i j • z j)

/-- Lacing data for both time orientations. In West (shrinking)
orientation we match `yW` with East testers `zE`. In East (expanding)
orientation, `yE` with `zW`. -/
structure Laced (P : ℝ) (u v : U) (yW zW yE zE : Fin d → U) : Prop where
  west : Lace .i P u v yW zE
  east : Lace .e P v u yE zW
  yW_cd (i) : ContDiff ℝ 2 (yW i).uncurry
  zW_cd (i) : ContDiff ℝ 2 (zW i).uncurry
  yE_cd (i) : ContDiff ℝ 2 (yE i).uncurry
  zE_cd (i) : ContDiff ℝ 2 (zE i).uncurry
  yW_twist (i t) : yW i (t+P) = sun P • yW i t
  zW_twist (i t) : zW i (t+P) = (sun P)⁻¹ • zW i t
  yE_periodic (i) : Function.Periodic (yE i) P
  zE_periodic (i) : Function.Periodic (zE i) P
  yE_inside (i) : Inside (yE i)
  zW_inside (i) : Inside (zW i)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Reflection
