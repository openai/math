module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Canonical
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Obi

/-!
# Single-phase observations

For the estimates on the interaction terms in the rough solve (PRS III.G2),
we prepare descriptions of the canonical profile in two kinds of chart.
In the diffraction core we use radar time for phase; further out we
use the phase of whichever ray is present, or, in a rapidly decreasing
tail, again radar time (absorbing phase-shift costs into decay).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open WJ Ultra EAlg Stab.Laser.Focus
open Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

section
variable (l : Loc) (b : Bool) (P : Hy Pattern)

section
variable (x : Hy X) (r : Hy ℝ) (σ : Hy (X → X))
variable (φ : Hy (X → ℝ)) (A : Hy (X → Ten ℝ × Ten ℝ))

local notation "β" => l.scale.sub
local notation "a" => l.scale.a
local notation "K" => l.scale.K
local notation "p" => (l.scale.K * r)⁻¹

structure Envelope : Prop where
  mount : Mount l.scale x r σ φ
  mean : SmoothJetAt β (a ^ 2) (fun y => P.V (σ y) - l.site.way.base b (σ y)) 0
  amp : SmoothJetAt β r⁻¹ (A ∘ σ) 0
  odd (θ : Hy ℝ) :
    SmoothJetAt β (a * (p * (p + a ^ 2)))
      (fun v : X × ℝ => P.oddFluc (σ v.1) (v.2 - K * φ (σ v.1)) -
        (a / K) • wavelet (A (σ v.1)) v.2) (0, θ)
  even (θ : Hy ℝ) :
    SmoothJetAt β (a ^ 2 * (p * (p + a ^ 2)))
      (fun v : X × ℝ => P.evenFluc (σ v.1) (v.2 - K * φ (σ v.1))) (0, θ)

structure Chief : Prop where
  env : Envelope l b P x r σ P.Φ P.A
  strong : 1 ≲[β] ‖grad P.Φ x‖
  eik : symb (P.g x) (grad P.Φ x) ≲[β] a ^ 2 * p
end

structure Outside (x : Hy X) : Prop where
  hit : Ev (Aperture l.site b x) → Chief l b P x 1 (fun v => x + v)
  miss : Ev (¬Aperture l.site b x) → Envelope l b P x 1 (fun v => x + v) 0 0

section
variable (i : Hy UnitID) (d : Hy Radar) (y : Hy X)
local notation "R" => rr l.scale.K y
local notation "X'" => d.χ l.site.way i
local notation "σ" => d.χ l.site.way i ∘ zoom 1 (rr l.scale.K y) y

structure Zoom : Prop where
  hit : Ev (FarY l.scale.K y ∧ Aperture l.site b (X' y)) →
    Chief l b P (X' y) R (σ)
  miss : Ev (¬(FarY l.scale.K y ∧ Aperture l.site b (X' y))) →
    Envelope l b P (X' y) R (σ) (fun x => d.κ l.site.way i x 0) 0
end
end

class Envelopes : Prop where
  outside (w : Theater) (h : w.Online) (b : Bool) (P : Hy Pattern)
    (can : Pattern.Canon w.toLoc b P) (x : Hy X) :
    Ev (x ∈ Way.field ∧ ¬ThinBox w.site b x) → Outside w.toLoc b P x
  zoom (w : Theater) (h : w.Online) (b : Bool) (P : Hy Pattern)
    (can : Pattern.Canon w.toLoc b P) (i : Hy UnitID) (hi : Ev (w.site.has i ∧ b = i.origin))
    (d : Hy Radar) (hc : Radar.Clear w.toLoc b P i d) (y : Hy X) :
    Ev (‖y‖ ≤ Way.L / 6) → Zoom w.toLoc b P i d y

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward
