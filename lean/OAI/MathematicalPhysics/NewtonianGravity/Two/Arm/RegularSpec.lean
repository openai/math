module

public import OAI.MathematicalPhysics.NewtonianGravity.CAt
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.ArmCutSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.PhysicalDefs

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Arm

open Euler Filter Triple
open scoped ContDiff Topology

/-- A germ of passages, from Euler arm at amplitude `p c` to port end with label
`z c`, both smooth in `c`. Zero spin, signed time, aligned (no change of yaw). -/
structure Reach (m : Wedge) (h : ℝ) (H : Harbor) (s : Side) (a : ℝ)
    (p : ℝ → ℝ) (z : ℝ → Pair) : Prop where
  amp : CAt ∞ p a
  smooth : CAt ∞ z a
  safe : ∀ᶠ c in 𝓝 a, H.safe 2 m h (0, 0, z c)
  passage : ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∃ t : ℝ → ℝ,
    ∀ᶠ c in 𝓝 a, ContinuousAt t c ∧ 0 < s.time (t c) ∧
      armCuts.SmallAt m ρ h (p c) ∧
      Pass m h
        (m.frame.slice s ρ h (0, armCuts.armAt s m ρ h (p c)))
        (H.shore 2 s m h (0, 0, z c)) (t c)

/-- At the main seam, a regular germ on each side. -/
def Regular (S : Station) : Prop :=
  ∀ s, ∃ p z, Reach S.m S.h S.main s 0 p z ∧ ∀ᶠ c in 𝓝 0, (z c).1 = c

end OAI.MathematicalPhysics.NewtonianGravity.Two.Arm
