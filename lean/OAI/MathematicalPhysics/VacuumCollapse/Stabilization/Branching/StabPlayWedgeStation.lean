module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPlayWedgeRegularity
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge.Zoom
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

open scoped Names

open_stabilization_methods

/-!
# Wave zoom limits at stations

See Hh3 (especially Hh3.1) and [V] H2 for the indicial analysis.

More precise consequences of high wedge regularity, including
the indicial gap on the wedge and Eulerian residual estimates
for provisional variations.

We give versions both for the coefficients with actual actuators and
for the ones using the local (cusp-region) equations. In each case
this is just the principal wave system with its local lower order terms;
variation through nonlocal state inputs isn't part of the LC.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching
open Branching.Stab SmoothBranching.Stab Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg SmoothBranching.Ultra Set
open scoped ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

variable {θ : Turf}

namespace Stab.Take

/-- Active Eulerian LC. -/
abbrev active (τ : Take θ) : V 4 → LC SymIx ℝ :=
  (τ.scene.lc τ.u).uncurry

/-- Active aligned LC. -/
def activeAl (τ : Take θ) : V 4 → LC SymIx ℝ :=
  τ.tip.al τ.active

/-- Active aligned constraint wave. -/
def activeCW (τ : Take θ) : V 4 → LC Ix ℝ :=
  τ.tip.al fun x => Reduced.cw
    ((τ.scene.env τ.u).uncurry x, j1 τ.u.uncurry x)

/-- Aligned constraint wave with the tip settings. -/
def tipCW (τ : Take θ) : V 4 → LC Ix ℝ :=
  τ.tip.al fun x => Reduced.cw
    (τ.tip.env x, j1 τ.u.uncurry x)

end Stab.Take

namespace Wedge
open SmoothBranching.Wedge

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A gap for breathed amplitudes, at a specified weight. -/
structure WWindow (τ : Hy (Take θ)) (S : Hy Sector) (b : Hy ℝ)
    (l : Hy (V 4 → LC ι ℝ)) : Prop where
  periodic : Ev (∀ t y, l (tx (t + τ.P) y) = l (tx t y))
  zoom : Zoom .base S 1 (0.44 * θ.α) l
  gap {A : Hy (ℝ → ℝ)} : Breath τ.rates.κ A →
    InverseGap .base S (0.44 * θ.α) l A b

end

structure WWindows [Tracks] (τ : Hy (Take θ)) (M : Mold) (w : Hy ℝ) : Prop where
  alc : WWindow τ (M.core τ.view w) (θ.S + 1) τ.tip.alc
  active : WWindow τ (M.core τ.view w) (θ.S + 1) τ.activeAl
  cw : WWindow τ (M.core τ.view w) 0 τ.tipCW
  activeCW : WWindow τ (M.core τ.view w) 0 τ.activeCW
  tangent {B : Budget} {A : Hy (ℝ → ℝ)} {z : Hy (Song θ)} :
    WInput B τ M.lo z A → Ev (z.rates = 0) →
    Zoom B (M.core τ.view w) A (0.44 * θ.α) (τ.tip.dalc (songTip z))

namespace Preview

variable [Cusp.Engine] (τ : Take θ) (M : Mold) (w : ℝ)

abbrev sector := M.core τ.view w
abbrev pull (u : Ground (Ten ℝ)) := u.uncurry ∘ Frame.chart τ.frame

/-- Cusp variation at the base, keeping tape fixed. -/
abbrev cusp (v : Cusp.Input θ) :=
  τ.tip.dplay v τ.cut τ.P (fun _ => τ.tape) 0

/-- Provisional variation. The field need not solve any equation. -/
structure Variation (A : ℝ → ℝ) (v : Cusp.Input θ) : Prop where
  breath : Breath τ.rates.κ A
  rates : v.r = 0
  settings : v.s = 0
  low : v.u.Class (Cusp.buffer θ) univ
  slots (t : Hy ℝ) : AllJetAt .base (A t) v.q t

local notation "Low" => 0.9 * (θ.S : ℝ)
local notation "High" => (θ.prominence : ℝ)

structure Results : Prop where
  /-- Away smoothness and wedge purity for cusp variation,
  based just on lower-side smoothness of provisional field. -/
  dplay {A : ℝ → ℝ} {v : Cusp.Input θ}
      (hv : Variation τ A v)
      (hu : WSmooth.Std (sector τ M w).lower A (pull τ v.u)) :
      Away .base τ M A (cusp τ v).uncurry ∧
      WPure.Std (sector τ M w) A Low (pull τ (cusp τ v))
  /-- With slot laws and high remainder, LC application gives high weight.
  The cusp×stem terms must cancel here. -/
  wave {A : ℝ → ℝ} {v : Cusp.Input θ}
      (hv : Variation τ A v)
      (hd : τ.tip.DLaw v univ)
      (hu : WField.Std (sector τ M w) A Low (pull τ v.u))
      (hr : WField.Std (sector τ M w) A High (pull τ (v.u - cusp τ v))) :
      WField.Std (sector τ M w) A (High - 3)
        (applyLC τ.tip.lc v.u.uncurry ∘ Frame.chart τ.frame) ∧
      WField.Std (sector τ M w) A (High - 3)
        (applyLC τ.active v.u.uncurry ∘ Frame.chart τ.frame)

end Preview

class StationAPI [Cusp.Engine] [Gear.Climate] [Tracks] : Prop where
  windows {θ : Turf} {s : Show θ} {τ : Hy (Take θ)} {M : Mold}
      (h : Vocal s τ M) {w : Hy ℝ} (hw : Ev (|w| ≤ 2)) :
      WWindows τ M w
  preview {θ : Turf} {s : Show θ} {τ : Take θ} {M : Mold}
      (h : Vocal s τ M) {w : ℝ} (hw : |w| ≤ 2) :
      Preview.Results τ M w

namespace Vocal

export StationAPI (windows preview)
end Vocal

end Wedge

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
