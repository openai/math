module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Hyper
public import OAI.MathematicalPhysics.NewtonianGravity.Two.TerminalDefs

/-!
# Hyperbolic charts from waves

The label `orbitOfPort` computes the reduced orbital label of a wave, using
the center coordinates (direction and shape) and binary action of the port.
No phase dependence. The map to apocenter charts below (`HyperAPI`) preserves
exactly this label. Thus after a matching argument on the ports we can translate
over to the apocenter cuts — ending finite passages there, measuring phase
by outer distance, using the epoch cut lifts for yaw, and retaining exact orbital
labels.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two

open Triple Final NC Symp
open Filter
open scoped Topology

variable {d : ℕ}

/-- Orbital label on a hyperbolic wave port. -/
def orbitOfPort (s : Split) (m : M) (z : Port d) : OrbitLabel d :=
  (escapeSpeed s m (-1 / 2) z.2.1, Center.scaleP d z.2.1⁻¹ z.1)

/-- Recover wave coordinates from orbital label and conjugate of the action. -/
def OrbitLabel.toPort (s : Split) (m : M) (o : OrbitLabel d) (β : ℝ) : Port d :=
  (o.unscale s m, endAction s m o.1, β)

namespace HyperChart

/-- A map and time/yaw fees taking a wave port to an apocenter cut:
conditions at a point, to be used over a neighborhood. -/
structure Reached (C : HyperChart d) (H : Harbor)
    (f : Param × Port d → PC d) (δ : Param × Port d → Pair) (p : Param) (z : Port d) :
    Prop where
  valid : p.Valid
  safe : H.safe d p.mass (-1 / 2) (p.1, z)
  mem : (p, f (p, z)) ∈ C.source
  nc : NCAt f (p, z)
  nc_fee : NCAt δ (p, z)
  hop : Hop p.mass (-1 / 2) (H.shore d C.side p.mass (-1 / 2) (p.1, z))
    (C.cut.station (p, f (p, z))) (δ (p, z))
  time : 0 < C.side.time (δ (p, z)).1
  yaw : C.yaw (p, f (p, z)) = -(δ (p, z)).2
  orbit : (C.label (p, f (p, z))).1 = orbitOfPort H.split p.mass z
  symp : Preserves (portForm d) (std d) (fderiv ℝ (fun w => f (p, w)) z)

end HyperChart

/-- Access to apocenter charts in both directions. An end with nonzero binary
angular momentum is required. -/
structure HyperAPI : Prop where
  access {H : Harbor} (wave : H.IsWave) {d : ℕ} {p : Param} (hp : p.Valid) {z : Port d}
      (safe : H.safe d p.mass (-1 / 2) (p.1, z))
      (nonrect : Center.pp d z.1 ≠ 0)
      (dir : Side) (rule : ℝ → ℝ) :
    ∃ C : HyperChart d, C.cut.split = H.split ∧ C.side = dir ∧ C.Far rule ∧
      ∃ f δ, ∀ᶠ x in 𝓝 (p, z), C.Reached H f δ x.1 x.2

end OAI.MathematicalPhysics.NewtonianGravity.Two
