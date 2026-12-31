module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radial.RayAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.ReductionAnchor
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.SolveFrame
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage.Round
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ChartAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI

/-!
# Seeds as global frames

We extend the pre-cap spherical solution to a global stationary frame via gas
transport. (The metric itself was already extended to have a cap witness.)
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radial

set_option autoImplicit false

open Red

structure Suitable (n : ℕ) (cfg : Config) : Prop where
  big : 10000 ≤ n
  reg : 10*n ≤ cfg.N
  small : cfg.κmax < rate (10*n) / 100

namespace Seed

/-- Complete the metric to a frame with corresponding gauge command
and cap command (the exact Einstein residual). -/
def frame (s : Seed) : Frame :=
  let b := trSolve s.g (fun x p => s.beta x p ^ 2) 0
  ((s.g, s.beta, C s.g, E s.g - mom s.g b), b)

variable (s : Seed)

theorem round : Passage.Round s.profile (toPair s.g) where
  toSphericalFit := s.fit
  good := s.good.of_le (by
    have : 20 ≤ s.reg := by unfold reg Config.reg; omega
    exact_mod_cast this)
  periodic _ _ := toPair_periodic _ (fun x => s.g_css x (Real.exp_pos _))

theorem pole : Pole s.g := by
  intro t ht
  simpa only [funext (fun x => s.g_css x ht)] using s.witness

end Seed

/-- Properties as a global effective solution (assuming `Suitable`;
verified in `Equip`). -/
structure Global (n : ℕ) (s : Seed) : Prop where
  gentle : Gentle s.g (rate n)
  reg : Gear.C ((2*n+100:ℕ) : ℕ∞) s.frame
  css : Gear.CSS s.frame
  allowed : s.frame.Allowed false lip
  solved : s.frame.err = 0
  match_bright : ∀ x, x 0 ≤ lip * len x → s.frame.b x = s.bright x

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radial
