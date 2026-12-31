module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Caps.Pipeline
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Pair.BlocksShooterPair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.PulseProps

/-!
# Aligned spherical strips

Data used to construct the outer caps for PRS. Two Pulse solutions,
in central normalization, on strips to the left of a matched
seam; a late-time exact realization of a paired sphere; early-time
geometry and gas confinement in preparation for compactifying through
radiation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outer

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Sphere Filter Set Topology

structure Sleeve where
  p : Pulse
  cut : Caps.Cut

namespace Sleeve
variable (W : Sleeve)

/-- Matching against the other strip, in normalized variables. -/
structure Pairing (V : Sleeve) (t : ℝ) : Prop where
  lapse : W.cut.d W.p t = V.cut.d V.p t
  gain : W.cut.gain W.p t + V.cut.gain V.p t =
    deriv (W.cut.d W.p) t / W.cut.d W.p t
  area : V.p.R (V.cut.coords t) =
    Real.exp (W.cut.s t - V.cut.s t) * W.p.R (W.cut.coords t)
  expansion : W.cut.d W.p t * V.p.l (V.cut.coords t) =
    deriv W.cut.s t * deriv V.cut.s t * W.p.P (W.cut.coords t)
  gas : ∀ z, 0 < z →
    V.p.f (V.cut.coords t) (2 * W.cut.d W.p t / (deriv W.cut.s t * deriv V.cut.s t * z)) =
      Real.exp (V.cut.s t - W.cut.s t) * W.p.f (W.cut.coords t) z

/-- Early conditions on the bounded y range. -/
structure Near (Z : ℝ) (s y : ℝ) : Prop where
  q : |W.p.q (s,y) + y*(y+2)/2| ≤ 0.1
  k : |W.p.k (s,y) - (y+1)| ≤ 0.1
  dy_k : |Pulse.dy W.p.k (s,y)| ≤ Z
  R : |W.p.R (s,y) + y| ≤ 0.1
  l : |W.p.l (s,y) + 1/y| ≤ 0.1
  P : |W.p.P (s,y) + y/2| ≤ 0.1
  support : W.p.Support Z (s,y)
  dark : 0.1 < |y+2| → ∀ᶠ t in 𝓝 (s,y), ∀ u, W.p.gas (t,u) = 0

structure Good (n : ℕ) (g : Radial) (m : ℝ) : Prop where
  cd_s : ContDiff ℝ n W.cut.s
  cd_y : ContDiff ℝ n W.cut.y
  slope (t) : 0 < deriv W.cut.s t
  lapse (t) : 0 < W.cut.d W.p t
  width (t) : -4 < W.cut.y t
  bot : Tendsto W.cut.s atBot atBot
  solves (t y) : y ≤ W.cut.y t → ∀ᶠ z in 𝓝 (W.cut.s t,y),
    W.p.Regular n z ∧ W.p.Solves 1 z ∧ W.p.Positive z
  core (t y) : y ≤ -4 →
    W.p.Same Pulse.flat (W.cut.s t,y) (W.cut.s t,y)
  late : ∀ᶠ t in atTop,
    W.cut.s t = t - Real.log (g.R m) ∧ W.cut.y t = m ∧
    ∀ y ≤ m, W.p.Agree g.pulse (W.cut.s t,y)
  early : ∃ Z, ∀ᶠ t in atBot,
    W.cut.y t ∈ Icc (-1.1) (-0.9) ∧
    ∀ y ∈ Icc (-4) (W.cut.y t), W.Near Z (W.cut.s t) y

end Sleeve

structure Aligned (n : ℕ) (p : Pair) (M : Bool → Sleeve) : Prop where
  good (i) : (M i).Good n (p.rad i) (p.m i)
  pair (i t) : (M i).Pairing (M (!i)) t

def Moves (n : ℕ) (p : Pair) : Prop :=
  ∃ M, Aligned n p M

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outer
