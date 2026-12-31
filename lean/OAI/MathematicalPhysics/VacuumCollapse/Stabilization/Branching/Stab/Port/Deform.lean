module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Stage
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Cable
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Beat.Core
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.World
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabSeamVenue
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port

open scoped Names

open_stabilization_methods

/-!
# Deformations

Hypotheses under which we'll continue minimization and dark fields
(Hj1). Finite differences as in `Port.Grid`.

* `Nudge` for preserving the minimum in the receive test, e.g. when
  inserting a marker.
* `Deform` for the beat arguments (both receive and send).
  On low derivatives we require polynomial mixed estimates even through
  the tip. We only ask for estimates on all jets near heart points (as
  needed for the beat arguments themselves).
  Negligibility requirements in `Deform` are specialized to the probe
  construction; they're useful in comparing remote endpoints at *very*
  negative times.
* The locus condition, like the dirt condition, makes sure we don't
  unexpectedly lose eligibility of vertices as we move.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

open Set Filter Topology SmoothBranching.Ultra SmoothBranching.Distr SmoothBranching.Bichar SmoothBranching.EAlg
open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open SmoothBranching.Generic

namespace Grid
open SmoothBranching.Stab.Port.Grid

variable {X Y : Type}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def Low (k : ℕ) (g : Hy (Grid (X → Y))) (x : Hy X) : Prop :=
  ∀ d ⊆ axes, d.Nonempty → ∀ b c, jnorm k (Grid.coef d b c g) x ≲[poly] 1

def Quiet (k : ℕ) (g : Hy (Grid (X → Y))) (x : Hy X) : Prop :=
  ∀ d ⊆ axes, d.Nonempty → ∀ b c, jnorm k (Grid.coef d b c g) x ≺[poly] 1

end Grid

def siteGrid {θ : Turf} (σ : Grid (Show θ)) : Grid Met :=
  fun i j => (σ i j).site.i

def frameGrid {θ : Turf} (σ : Grid (Show θ)) : Grid (ℝ → Frame.Slot θ.a) :=
  fun i j t => ((σ i j).slots t).frame

variable [Tracks] [Stage]

structure Nudge (e : Cal.Env) (s : Show e.θ) (σ : Hy (Show e.θ)) : Prop where
  render : Ev (Rendered e false σ)
  limit : s.toTake.Limit σ.toTake
  strong : Cal.StrongShell e.farm uf (fun i => (@σ i).site.shell) s.site.shell
  dirt : Ev (σ.site.shell.dirty ⊆ s.site.shell.dirty)
  locus : Ev (σ.setup.locus ⊆ s.setup.locus)
  rates : Near (𝓝 s.rates) σ.rates
  west : TendsCOn (e.θ.a + 30 : ℕ) uf (fun i => (@σ i).site.i)
    s.site.i {x | rad (sp x) < 0.12}
  frame : TendsCOn (e.θ.a + 30 : ℕ) uf (fun i t => ((@σ i).slots t).frame)
    (fun t => (s.slots t).frame) univ

structure Deform (e : Cal.Env) (s : Show e.θ) (σ : Hy (Grid (Show e.θ))) : Prop where
  base : Ev (Grid.base σ = s)
  nudge (i j) : Nudge e s (σ i j)
  board (b c) : Take.Board poly s.P (box Grid.axes) (Grid.cube b c σ).toTake e.θ.roof
  soft (x) : s.site.shell.sheet.gap x ≤ 0 → sp x ≠ (s.site.shell.red (x 0)).1 →
    Beat.Soft (siteGrid σ) x
  low (x : Hy (V 4)) : Ev (rad (sp x) < 0.12) → Grid.Low (e.θ.a + 30) (siteGrid σ) x
  frame (t : Hy ℝ) : Grid.Low (e.θ.a + 30) (frameGrid σ) t
  fixed : Ev (∀ i j, (σ i j).rates = s.rates)
  red (t : Hy ℝ) : Grid.Quiet (e.θ.a + 10) (siteGrid σ) (tx t (s.site.shell.red t).1)
  quiet (t : Hy ℝ) : Grid.Quiet 1 (frameGrid σ) t

/-- We can nudge the station, introducing an arbitrary built marker
off a *fixed* box. -/
class MarkerAPI : Prop where
  insert {e : Cal.Env} (s : Show e.θ) : Rendered e false s →
    ∃ R : ℝ, 0 < R ∧ ∀ p : Page, Page.Built e.θ p →
      ∃ σ : Hy (Show e.θ), Nudge e s σ ∧
        Ev (∃ t : ℝ, t ≠ 0 ∧ Function.support ⇑(σ.tape - t • p) ⊆ Page.box R)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port
