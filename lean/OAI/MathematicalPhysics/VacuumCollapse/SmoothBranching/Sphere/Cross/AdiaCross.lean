module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Pulse

/-!
# Continuing the radial fields through Scri

Cf. CLK S8c. Here `s` is reciprocal radius on a divider `y = 0` in vacuum,
and `y` is the corresponding affine y label on compact intervals at Scri.
Given a solution for small positive `s`, in the normalization of the
divider and with the gas localized strictly to its left, we continue it
through `s = 0`. In these coordinates `R` itself continues smoothly with a
simple zero. Both signed regions must satisfy the full equations.

Only an analytic continuation problem here; no changes of coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Cross

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set
open scoped ContDiff FastInstances

/-- Data on the positive side, mass `m` at the divider. -/
structure Input (p : Pulse) (n : ℕ) (L h lo hi m B : ℝ) : Prop where
  regular {s y} : s ∈ Ioo 0 h → |y| < L → p.Regular n (s,y)
  along {s y} : s ∈ Ioo 0 h → |y| < L → p.Along 0 (s,y)
  bound {s y} : s ∈ Ioo 0 h → |y| < L → |Pulse.dy p.k (s,y)| ≤ B
  support {s y} : s ∈ Ioo 0 h → |y| < L → p.Support B (s,y)
  band {s y u} : s ∈ Ioo 0 h → |y| < L → p.gas ((s,y),u) ≠ 0 → y ∈ Icc lo hi
  q {s} : s ∈ Ioo 0 h → p.q (s,0) = 0
  k {s} : s ∈ Ioo 0 h → p.k (s,0) = 0
  R {s} : s ∈ Ioo 0 h → p.R (s,0) = s
  l {s} : s ∈ Ioo 0 h → p.l (s,0) = s * (1 - 2*m*s) / 2
  P {s} : s ∈ Ioo 0 h → p.P (s,0) = 1 / s

structure Through (p out : Pulse) (mass : ℝ × ℝ → ℝ) (n : ℕ)
    (low high s y : ℝ) : Prop where
  base : out.BaseRegular n (s,y)
  law : out.Law 0 (s,y)
  cd_mass : ContDiffAt ℝ n mass (s,y)
  signed : out.R (s,y) ≠ 0 → out.Regular n (s,y) ∧ out.Solves 0 (s,y) ∧
    out.A (s,y) = 1 - 2 * mass (s,y) * out.R (s,y)
  pos : 0 < out.K out.R (s,y)
  zero : s = 0 → out.R (s,y) = 0
  q : y = 0 → out.q (s,y) = 0
  R : y = 0 → out.R (s,y) = s
  band {u} : out.gas ((s,y),u) ≠ 0 → y ∈ Icc low high
  same : 0 < s → out.Same p (s,y) (s,y)

class API : Prop where
  extend {p : Pulse} {n : ℕ} {L h lo hi m B low high : ℝ} :
    2 ≤ n → 0 < h →
    -L < low → low < lo → lo ≤ hi → hi < high → high < 0 →
    Input p n L h lo hi m B →
    ∃ h' ∈ Ioo 0 h, ∃ out mass, ∀ s y, |s| < h' → |y| < L →
      Through p out mass n low high s y

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Cross
