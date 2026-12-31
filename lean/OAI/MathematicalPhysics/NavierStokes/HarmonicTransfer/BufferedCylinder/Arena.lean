module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Dynamics
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.Ambient
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.PlayDefinition


open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.BufferedCylinder

open Analysis.AsymptoticField Asymptotic.Wind Set

/-! ## Playback

A good play embeds the straight cylinder at each time (there is of course
more to the play than its effect on the cylinder). This embedding is
what matters to a velocity-kernel evaluation. We certify that at each
instant it has the sharp geometry needed in the dynamics. We also
certify ambient pullback bounds, and provide disc behavior in time.
-/

section
variable [Scale] [p : Params]

/-- Workspace for winding playback. -/
abbrev aperture := Real.exp (p.S 218)
/-- Synthesis rate exponent (corresponding to synthesis accuracy). -/
abbrev synthRate := p.S 215
/-- Tolerance in comparison to an exterior twist. -/
abbrev scoreErr := Real.exp (-synthRate)
/-- Temporal resolution width for elementary pulses. -/
abbrev scoreTime := Real.exp (-p.S 214)
/-- Spatial resolution width budgeted for RT. -/
abbrev warpWidth := dn (-2)

/-- The stage at time `t`, with stress `w`. -/
def shot (P : 𝓡 → Play) (t w : 𝓡) : Stage where
  Y v := (P v.1).f t v.2
  stress := w

/-- Good geometry at one time. -/
structure Scene (T : Tube) (P : 𝓡 → Play) (t : 𝓡) : Prop where
  pull {δ} : δ ∈ phases → ∀ x,
    PullBound ((P δ).f t) x (dn 1.1) (dn 1.6)
  stage {w} : ‖w‖ ≤ dn (-1e5) → (shot P t w).Good T

/-- Good geometry on the whole timeline (or a piece thereof). -/
structure Arena (T : Tube) (P : 𝓡 → Play) (span : Set 𝓡) (width : ℝ) : Prop where
  good {δ} : δ ∈ phases → (P δ).Good aperture scoreErr width warpWidth span
  family : Play.Family P (phases ×ˢ span)
  scene {t} : t ∈ span → Scene T P t

end

/-! ## The tube -/

section
variable [Scale]

/-- Input to the tube: horizontal buffer `R`, sharp radius `ell` as a function
of height, and a pilot for the twist probe. -/
structure Base where
  R : ℝ
  ell : 𝓡 → ℝ
  pilot : Leaf

variable [Params]

/-- Speed boost for flying with the pilot (part of the twist probe). -/
abbrev boost := dscale 1e-21

namespace Base

variable (b : Base)

/-- Tube for a final (root) fold F. -/
def tube (F : Fold) : Tube where
  R := b.R
  ell := b.ell
  charge s := ‖F.g s‖ * dn 1e-10
  around := F.follow b.pilot boost

/-- Constraints on pilot and width, notably very thin at ends. -/
structure Nice : Prop where
  R_ge : 1 ≤ b.R
  ell_lb {s} : s ∈ axial → dn (-200) ≤ b.ell s
  ell_le {s} : s ∈ axial → b.ell s ≤ 1
  ell_eq {s t} : s ∈ axial → ‖t - s‖ < 1 → b.ell t = b.ell s
  end_small {s} : s ∈ axial → 0.83 ≤ |s| → b.ell s ≤ dn (-30)
  symm {w} : ‖w‖ < 1 → ∀ (g : O2) x,
    b.pilot.fly w (g.act x) = g.act (b.pilot.fly w x)

end Base

end

/-! ## Castles -/

variable [Scale]

abbrev castleMap (w : Root) := w.ambient w.n

abbrev castleSize (w : Root) := w.size w.n

/-- Play with the castle already applied beforehand. -/
def castlePre (w : Root) (P : Play) :=
  P.pre (castleMap w) (castleMap w).symm

variable [Params]

/-- A root with prescribed stretch and adequate capacity on the straight cylinder. -/
structure Castle (w : Root) (R : ℝ) : Prop where
  large : 1 ≤ R
  law : w.Law (3 * R) (dn 2e-20) (dn 1.02)

variable {w : Root} {R : ℝ}

theorem Castle.last (h : Castle w R) : w.n ∈ w.nodes :=
  ⟨h.law.n_pos, le_rfl⟩

theorem Castle.size_pos (h : Castle w R) : 0 < castleSize w :=
  h.law.size_pos h.last

theorem Castle.size_norm (h : Castle w R) : ‖castleSize w‖ = 1 :=
  h.law.size_norm h.last

/-- A castle can house any nice base subject to capacity. -/
structure Occupied (w : Root) (R : ℝ) (b : Base) : Prop extends Castle w R where
  nice : b.Nice
  seated : b.R ≤ R

/-- A universal play from straight to castle (node zero). -/
structure Hop (w : Root) (R : ℝ) (P : Play) : Prop where
  before {t} : t ≤ 1 / 4 → P.Rest t id
  after {t} : 3 / 4 ≤ t → P.Rest t (castleMap w)
  arena {b : Base} : Occupied w R b → Arena (b.tube w.final) (fun _ => P) univ scoreTime

end HarmonicTransfer.BufferedCylinder

end

end OAI.MathematicalPhysics.NavierStokes
