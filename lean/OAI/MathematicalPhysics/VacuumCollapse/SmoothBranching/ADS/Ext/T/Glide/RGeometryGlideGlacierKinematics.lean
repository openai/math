module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.TGlideEcho

/-!
# Pocket kinematics

The quiet-side glider geometry gives control of shallow points
and velocities for annulus conveyor arguments (ADS dann and rgeo).
Here are handy consequences, in pocket coordinates. They use an
explicit bound from the scale hierarchy and require no claim about
how small the world is compared to prefactors, just a coarse
smallness hypothesis.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open ZoomCalc.Cart (size)
open scoped Matrix

section
variable [Request] [Design] [Block] [Zoom]

/-- Quantitative kinematics in pocket coordinates at shallow depths. -/
structure Ann.Kinematics (b : Ann K) (d : K) : Prop where
  onto {x} : |b.level x| ≤ d ^ s 602 → ∃ q ∈ b.pocketBand, b.pocketChart q = x
  at_band {q : KV 4} : |q 2| ≤ d ^ s 602 → q ∈ b.pocketBand
  level_eq {q} : q ∈ b.pocketBand → b.level (b.pocketChart q) = q 2
  level_lip (x y) :
    |b.level x - b.level y| ≤ size (x - y) / d ^ s 601
  chart_lip {p q} : p ∈ b.pocketBand → q ∈ b.pocketBand →
    size (b.pocketChart p - b.pocketChart q) ≤ size (p - q) / d ^ s 601
  lift {p y : KV 4} : |p 2| ≤ d ^ s 602 → size (y - b.pocketChart p) ≤ d ^ s 602 →
    ∃ q ∈ b.pocketBand, b.pocketChart q = y ∧ size (q - p) ≤ size (y - b.pocketChart p) / d ^ s 601
  chart_hol {p} : p ∈ b.pocketBand → HolAt b.pocketChart p
  chart_dif {p} : p ∈ b.pocketBand → ∀ v, difZ b.pocketChart p v = jac b.pocketChart p *ᵥ v
  chart_lifts : LiftsOn b.pocketChart b.pocketBand
  level_hol {x} : |b.level x| ≤ d ^ s 602 → HolAt b.level x
  level_dif {p} : p ∈ b.pocketBand → ∀ v, difZ b.level (b.pocketChart p) (jac b.pocketChart p *ᵥ v) = v 2
  level_lifts : Lifts b.level
  level_dif_size {x} : |b.level x| ≤ d ^ s 602 →
    ∀ v, |difZ b.level x v| ≤ size v / d ^ s 601
  level_dif_lip {x y} : |b.level x| ≤ d ^ s 602 → size (y - x) ≤ d ^ s 602 →
    ∀ v, |difZ b.level y v - difZ b.level x v| ≤ size (y - x) * size v / d ^ s 601
  jac_size {p} : p ∈ b.pocketBand → size (jac b.pocketChart p) ≤ 1 / d ^ s 601
  jac_lip {p q} : p ∈ b.pocketBand → q ∈ b.pocketBand →
    size (jac b.pocketChart p - jac b.pocketChart q) ≤ size (p - q) / d ^ s 601
  jac_dif {p} : p ∈ b.pocketBand →
    ∀ v, size (difZ (jac b.pocketChart) p v) ≤ size v / d ^ s 601
  jac_inv {p} : p ∈ b.pocketBand → (jac b.pocketChart p).det ≠ 0
  jac_inv_size {p} : p ∈ b.pocketBand → size (jac b.pocketChart p)⁻¹ ≤ 1 / d ^ s 601

end

class KinematicsTheory [Request] [Design] [Forecast] [Block] [Ridge] [Loop] [Cap] : Prop where
  kinematics [Zoom] {a : Belt} {b r w t} :
    Echoed a b r w → a.mag.Valid t → a.mag.pow 1 ≤ 0.5 → b.Kinematics (a.mag.pow 1)

namespace Echoed

export KinematicsTheory (kinematics)

end Echoed

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide
