module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block.Join
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Tank

/-!
# Whole-block output

Starts at advanced time `a` relative to the last pulse.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter AP AP.Scri
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

namespace Cell

variable {P : Type}

def tank (c : Cell P) (d : Cue P) (a : ℝ) : Tank where
  a := a
  W v := c.top (v - a)
  L v := d.L (v - a)

def chest (c : Cell P) (d : Cue P) (a : ℝ) (p : P) : Chest where
  u z := c.u p ((z.v - a, z.w), z.u)
  S z := d.S p (z.1 - a, z.2)

end Cell

/-- Export a valid block well adapted to a Tank: given quietness
in the final region, suitable tilt, depth bounds, and prescribed
entering data in the Inlet format. -/
class ExportAPI : Prop where
  send {k : ℕ} {d : Cue Param} {x y : Param → Face} {c : Cell Param}
    {a Z : ℝ} {i : Inlet}
    (hc : c.Valid k params d x y)
    (ha : a < 0) (hp : 0.01 < Z) (hle : Z - a ≤ d.T)
    (hsmall : c.Small d)
    (hstart : d.start = (1, 0))
    (hend : ∀ v : ℝ, 0 < v → d.L (v - a) = (1, 0))
    (hw : ∀ v ∈ Icc 0.01 Z, 0.65 ≤ c.top (v - a))
    (hi : ∀ᶠ p in 𝓝ˢ params, (x p).psi = i.left ∧ (x p).bill = i.bill)
    (hquiet : ∀ᶠ p in 𝓝ˢ params, ∀ v, 0.01 ≤ v → ∀ q, q ≠ 0 → d.S p (v - a, q) = 0) :
    (c.tank d a).Runs k Z i (c.chest d a)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block
