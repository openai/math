module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallDirectExperiment

/-!
# Complete static news calibration

In this file an `ADS.Box` is used just as notation: discard compactness
and bottom assumptions and use the unbent wing, i.e., `K` includes the
whole continuation to the spatial end. In particular we calibrate Scri
through the static wedge too. Neither the interior nor its data need be
regular at the origin to use the calibration.

Cf. PRS V.G, VI.A.1.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Filter ADS
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

/-- Static Bondi frame and measurement, on the *whole* regular face.
`v` the vertex. In particular news convention exactly `b.news`;
the shear formula with the transverse null normal works at *all*
times, giving zero shear in the early part (to the bend rim). -/
structure Marked (b : Box) : Prop where
  life (u) {x} : x ≠ 0 → b.gen.Lives b.early (b.rim x) u
  target (u) {x} : x ≠ 0 → b.cut u x ∈ b.K ∧ b.c.Ω (b.cut u x) = 0 ∧ b.cut u x ≠ b.v
  cover {p} : p ∈ b.K → b.c.Ω p = 0 → p ≠ b.v → ∃ u x, x ≠ 0 ∧ b.cut u x = p
  unique {u v x y} : x ≠ 0 → y ≠ 0 → b.cut u x = b.cut v y → u = v ∧ dir x = dir y
  cd_cut (u) {x} : x ≠ 0 → ContDiffAt ℝ ∞ (Function.uncurry b.cut) (u, x)
  cd_scale (u) {x} : x ≠ 0 → ContDiffAt ℝ ∞ (Function.uncurry b.scale) (u, x)
  pos (u) {x} : x ≠ 0 → 0 < b.scale u x
  early {u x} : u ≤ b.early → x ≠ 0 → ∃ y : V 3,
    10 * b.R ≤ rad y ∧ dir x = dir y ∧
    u = -Static.Raw.star 1 (Static.Raw.areal 1 (rad y)) ∧
    b.cut u x = tx (Static.B 1 b.R y) y ∧ b.scale u x = b.R⁻¹
  round (u) {x} : rad x = 1 →
    b.scale u x ^ 2 • Coord.pullback (b.cut u) b.c.g x =
      (1 - Matrix.vecMulVec x x : Mat 3 3)
  transverse_iff (u) {x v} : rad x = 1 →
    (b.IsTransverse u x v ↔ v = b.transverse u x)
  shear (u) {x} : rad x = 1 →
    let B := Coord.second b.c.g (b.cut u) x (b.transverse u x)
    b.shear (tx u x) =
      (2 * b.scale u x ^ 2) • (B - (B.trace / 2) • (1 - Matrix.vecMulVec x x))
  cd (u) {x} : x ≠ 0 →
    ContDiffAt ℝ ∞ b.shear (tx u x) ∧ ContDiffAt ℝ ∞ b.news (tx u x)
  stf (u) {x} : x ≠ 0 →
    (b.news (tx u x)).IsSymm ∧ (b.news (tx u x)).trace = 0 ∧ b.news (tx u x) *ᵥ x = 0
  zero {u x} : u ≤ b.early → x ≠ 0 → b.shear (tx u x) = 0 ∧ b.news (tx u x) = 0

/-- News as a function of reciprocal time has a smooth end, continuously
in the family. Use with smooth convergence at finite times too; all the
jets then converge smoothly on the compactified axis. -/
def Compactifies {X : Type} [TopologicalSpace X] (N : X → V 4 → Mat 3 3) : Prop :=
  ∃ f : X → V 4 → Mat 3 3,
    (∀ x (z : V 4), 0 < z 0 → sp z ≠ 0 → f x z = N x (tx (z 0)⁻¹ (sp z))) ∧
    (∀ x (z : V 4), z 0 = 0 → sp z ≠ 0 → TendsCAt ∞ (𝓝 x) f (f x) z)

/-- News probed in the extrinsic Cartesian slots at one generator,
one finite retarded time. -/
abbrev Dial := cyl × Fin 3 × Fin 3

def readout (N : V 4 → Mat 3 3) (d : Dial) : ℝ :=
  N (cylMap d.1) d.2.1 d.2.2

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G
