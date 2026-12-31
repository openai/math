module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.BlocksLadderAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Cadence

/-!
# A loop of paired effective solutions with sharp average rates

Host construction intermediate contract, before vacuum realization.
As in IV, “A period with prescribed mean rates”: slow down an even unit loop of steady
settings with gentle instantaneous rates in both chambers. Here we run the tangent and averaged
rate construction for *both*, in order to get the same exponent settings in
each. The seed at each phase satisfies effective gas admissibility and the
optical/chronological tests. No anchor/crossing-end degrees are needed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TwoTone

set_option autoImplicit false

@[expose] public section
noncomputable section

open Geometry Cyl Render Sphere PRS Damping Filter
open scoped Topology

structure Loop where
  seed : ℝ → Seed
  band : Bool → Tempo.Band
  radius : ℝ

namespace Loop
variable (c : Loop)

def g (u : ℝ) : Fabric := (c.seed u).1
def f (b : Bool) (u : ℝ) := PRS.face b (c.g u)
def h (b : Bool) (u : ℝ) := Flight.sheet (c.g u) b

structure Valid (k j a S : ℕ) : Prop where
  per : Function.Periodic c.seed 1
  even (u) : c.seed (-u) = c.seed u
  cont (u) : (seedC (gasMode 2) k).Tendsto c.seed (𝓝 u) (c.seed u)
  gas (u) : Vacuum.MacroSeed k (c.seed u)
  lit (u) : Vacuum.Lit (c.g u)
  bare (u) : Course.Bare 0 1 (c.g u)
  stave (b) : Cadence.Stave j a S (c.f b) (c.h b) (c.band b)
  pos : 0 < c.radius
  tiny : c.radius < 1e-60
  sectors (b u) {r} : 0 < r → r < c.radius →
    Sector.WideAt 1e-50 r (gi (c.f b u)) ∧
    Sector.Round r (c.f b u) ∧ Sector.I r (fun _ _ => 1) (c.h b u) (gi (c.f b u))

end Loop

class LoopAPI : Prop where
  loop : ∀ k j, 24 ≤ j → ∀ᶠ a in atTop, ∀ᶠ S in atTop,
    ∃ c : Loop, c.Valid k j a S

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TwoTone
