module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetric

/-!
# Conformal data on a coordinate cap

Metric-level interface to the Cartan fields, cf. Zc2.1, Zc3.
Physical Einstein-`κ` means Ricci `= -3κ g` (vacuum off the conformal boundary).
Applications to A, B, C use `κ=0`. The separate regularity notion also allows matter.
Time coordinate temporal; equations on open neighborhoods;
`k` normally a high finite order or `∞`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

structure Cap where
  g : V 4 → Mat 4 4
  Ω : V 4 → ℝ
  d : V 4 → T4 4

/-- The physical Riemann curvature with constant curvature `-κ` subtracted. -/
def defect (κ : ℝ) (g : V 4 → Mat 4 4) (z : V 4) : T4 4 :=
  fun l k i j => Coord.riemann g z l k i j +
    κ * (g z l i * g z k j - g z l j * g z k i)

namespace Cap
variable (c : Cap)

def physical (z : V 4) : Mat 4 4 := (c.Ω z)⁻¹ ^ 2 • c.g z

/-- Divided-curvature regularity: the tensor `d` extends Ω times physical
curvature defect (all indices down). In vacuum it divides unphysical Weyl.
Ω nonzero dense locally; equations can hold on both signs. -/
structure Regular (k : ℕ∞ω) (κ : ℝ) (z : V 4) : Prop where
  cd_g : ContDiffAt ℝ k c.g z
  cd_Ω : ContDiffAt ℝ k c.Ω z
  cd_d : ContDiffAt ℝ k c.d z
  sliced : ∀ᶠ x in 𝓝 z, Sliced (c.g x)
  dense : ∀ᶠ x in 𝓝 z, x ∈ closure {u | c.Ω u ≠ 0}
  divided : ∀ᶠ x in 𝓝 z, c.Ω x ≠ 0 → c.d x = c.Ω x • defect κ c.physical x

structure Vacuum (k : ℕ∞ω) (z : V 4) : Prop extends Regular c k 0 z where
  ricci : ∀ᶠ x in 𝓝 z, c.Ω x ≠ 0 → Coord.ricci c.physical x = 0

/-- Coordinate and scale change. -/
def pull (y : V 4 → V 4) (h : V 4 → ℝ) : Cap where
  g z := h z ^ 2 • Coord.pullback y c.g z
  Ω z := h z * c.Ω (y z)
  d z := h z • pull4 (c.d (y z)) (jacmat y z)

end Cap

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan
