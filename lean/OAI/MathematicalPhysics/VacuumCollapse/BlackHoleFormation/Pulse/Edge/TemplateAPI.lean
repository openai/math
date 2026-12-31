module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.ShellEdgeTankAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge.Red
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Rocket.Shape
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.RocketStage
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.KP.Spin
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block.Export

/-!
# From steering shapes to edge templates

Starting at the end of the redshift stage with radii given by
`Red.radius`, evolve the ideal steering shape from those radii, then
append the spin shot. This last part is also where the handoff slice
is placed.

This file gives the interface to the shape part of this calculation:

* A leading-order template (round + marked profile) valid for optical
  selection.
* The actual edge patterns at the finer shot scale (still with fixed
  exterior), matching to the desired tolerance.
* How to use convergence of compact AP blocks to realize these finer
  patterns.

It does not concern the exterior convergence itself; the spin-shot
interface and the handoff provide those estimates separately.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge

set_option autoImplicit false
noncomputable section

open SmoothBranching

open Filter Set
open scoped Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open Rocket Optics Block AP.KP

/-- Front entering the final shot. -/
def feed {N : ℕ} (S : Shape N) (m η τ : ℝ) (w : ℝ × V N) : Front :=
  S.front (τ, w.2, Red.radius m (η*w.1))

/-- Recovery property for a prototype pattern.

After restricting to a steering plane, suppose we have stages with
convergence to the given entering front; finish with a cell converging
strongly to the fixed shot. Then all valid joins will ride successfully,
and their patterns approach the prototype's. Time is recentered at the
beginning of the shot. -/
def Recovery {N : ℕ} (P : Patterns N) (F : ℝ × V N → Front)
    (Z δ : ℝ) (a : V 3) (s : Shot) : Prop :=
  ∀ u : Tilt N, u.Small →
  ∀ {B : Set Cargo} {j : ℕ} {S : ℕ → Stage},
    (∀ᶠ i in atTop, (S i).Valid B j ∧ (S i).cue.finish = (1,0)) →
    (∀ p ∈ params, Front.Tends 8 atTop (fun i => (S i).front) (F ∘ u.map) p) →
  ∀ {k : ℕ}, 9 ≤ k →
  ∀ {b : ℕ → Cell Param},
    Cell.Strong k params s.cue atTop b s.cell →
    (∀ᶠ i in atTop, (b i).top = s.top) →
  ∀ ε : ℝ, 0 < ε →
  ∀ᶠ i in atTop,
    let z := S i
    ∀ {n : ℕ}, 3 ≤ n →
    ∀ {x y : Param → Face} {c : Cell Param},
      c.Valid n params (z.cue.concat s.cue) x y →
      c.Joined z.cell (b i) params z.cue s.cue →
      let T := c.tank (z.cue.concat s.cue) (-z.cue.T)
      let C := c.chest (z.cue.concat s.cue) (-z.cue.T)
      T.Rides Z δ a (.seed z.cargo.edge) C ∧
      (T.patterns a (.seed z.cargo.edge) C).Close (P.tilt u) ε

class TemplateAPI : Prop where
  make {N : ℕ} {S : Shape N} (hs : S.Good)
    {m : ℝ} (hm : m ∈ Red.masses) {Z δ : ℝ} (hZ : 5 < Z) (hδ : 0 < δ) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∃ t : Template N,
      t.n0 = S.n0 ∧ t.Valid ∧
      ∀ ε : ℝ, 0 < ε →
      ∀ᶠ τ in 𝓝[>] (0:ℝ),
        ∀ {k : ℕ}, 9 ≤ k →
        ∀ {m' : ℝ} {s : ℝ → Shot},
          (∀ᶠ e in 𝓝[>] (0:ℝ), (s e).Good m' Z e) →
          Shot.Converges k Z s →
        ∀ {a : ℝ → V 3}, Tendsto a (𝓝[>] (0:ℝ)) (𝓝 0) →
        ∀ᶠ e in 𝓝[>] (0:ℝ),
          ∃ P : Patterns N,
            P.Reg ∧ P.Matches t τ ε ∧
            Recovery P (feed S m η τ) Z δ (a e) (s e)

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge
