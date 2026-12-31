module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Public.StatementClaims
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Reduction
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.AlgebraQuadric
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Obstruction.API
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.AlgebraSpectrum
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Final.Counting
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Registry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assemble.TacticAssemble
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# IV. Stabilization by focused gravitational waves

* A and B, jointly: `theoremAB`; for the quadric claims see `quadric_iff`,
  `projective_quadric`, `theoremB_realize`.
* C, again with A and B: `theoremC`.

Here we assemble the proof, also furnishing the reduction dictionary
and a more general version of the periodic deformation result.

`assemble` applies a theorem
after synthesizing all its assumptions from scoped provider instances.
The private structure bundles outputs to share the assembly step.
-/

set_option autoImplicit false

open SmoothBranching
open scoped SmoothBranching.Assemble
open Stabilization.Branching

private structure Results : Prop where
  ab : Public.TheoremAB
  c : Public.TheoremC
  reduction : EAlg.GeometryAPI ∧ EAlg.Reduced.ReducedAPI ∧ Ha.WardAPI
  periodic : Obstruction.SpectralB

private theorem gather
    [Final.API] [East.BaseAPI] [Ha.ClipAPI]
    [Stability.API] [Regauge.API] [Distinguish.API] [PeriodBranch.API]
    [g : EAlg.GeometryAPI] [r : EAlg.Reduced.ReducedAPI] [w : Ha.WardAPI]
    [Obstruction.API] :
    Results :=
  ⟨Final.headlineAB, Final.headlineC, ⟨g, r, w⟩, Obstruction.API.property⟩

set_option Elab.async false in
set_option maxHeartbeats 40000000 in
private theorem results : Results := by
  assemble gather
    (scopes := [SmoothBranching.Assembly.Main, SmoothBranching.Assembly.PRS, Stabilization.SBAssembly, Stabilization.SBPRS])

/-- IV.A and IV.B, jointly. -/
public theorem theoremAB : Public.TheoremAB := results.ab

open Stabilization.Public in
/-- In particular, realization of exactly the real projective quadric intersections.
Here use `A = -I`; `theoremAB` is the more flexible result. See also
`projective_quadric` on realizing projective algebraic sets via Veronese. -/
public theorem theoremB_realize {d : ℕ} (hd : 0 < d) (s : Set (V d)) :
    QuadricIntersection s ↔
      ∃ (G : Network) (Q : V d →L[ℝ] V d →L[ℝ] V d) (ex : Example d),
        (∀ x y, Q x y = Q y x) ∧ s = quadraticLocus Q ∧ ex.Claims G (-1) Q := by
  rw [quadric_iff]
  constructor
  · rintro ⟨Q, h, he⟩
    let G : Network := ⟨0, 0, Fin.elim0, Fin.elim0, fun e => Fin.elim0 e⟩
    obtain ⟨ex, _, hc⟩ := theoremAB d G (-1) Q 0 hd hurwitz_neg_one h
    exact ⟨G, Q, ex, h, he, hc⟩
  · rintro ⟨_, Q, _, h, he, _⟩
    exact ⟨Q, h, he⟩

/-- IV.C. -/
public theorem theoremC : Public.TheoremC := results.c

/-- For the dictionary in `Statement.Reduction`. -/
public theorem reduction : EAlg.GeometryAPI ∧ EAlg.Reduced.ReducedAPI ∧ Ha.WardAPI :=
  results.reduction

public theorem Obstruction.periodic_deformations : Obstruction.SpectralB :=
  results.periodic

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization
