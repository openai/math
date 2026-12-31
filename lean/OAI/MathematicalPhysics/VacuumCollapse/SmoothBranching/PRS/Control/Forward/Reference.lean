module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.RadarGeometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Camera
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus.Slow

/-!
# Reference wave

The comparison divergence-form wave, defined here on a chamber. The
choice of lower order terms keeps just the divergence-form drift of the
base linearization. In particular the wave uses the slow principal
coefficient of the pattern, not its physical oscillatory value.

We collect regularity and size in `RefBounds`. Near focal axes,
deviations from the raw principal are still of order amplitude-squared,
but with radar conormal rather than ordinary costs. This will allow
large derivatives; for gap formation only the *divergence-form* drift
has to be lower order in the zoom limit.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Stab.Laser.Focus WJ EAlg House
open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

def drift (s : Site) (b : Bool) (x : X) : Drift SymIx :=
  (outP b s.g s.T x).b - divPrincipal SymIx (grad (outA b s.g) x)

def reference (s : Site) (b : Bool) (p : Pattern) : X → LC SymIx ℝ :=
  divergenceForm p.g (drift s b) 0

lemma reference_a (s : Site) (b : Bool) (p : Pattern) (x : X) :
    (reference s b p x).a = p.g x := rfl

lemma reference_c (s : Site) (b : Bool) (p : Pattern) (x : X) :
    (reference s b p x).c = 0 := rfl

variable (l : PRS.Loc) (b : Bool) (P : Hy Pattern)

local notation "A" => l.scale.a
local notation "B" => l.scale.sub
local notation "Q" => reference l.site b P
local notation "G" => outA b l.site.g
local notation "Y" => outP b l.site.g l.site.T

structure RefOuter (x : Hy X) : Prop where
  cost : SmoothJetAt B 1 Q x
  a : SmoothJetAt B (A ^ 2) (fun v => P.g v - G v) x
  lower : SmoothJetAt B (A ^ 2) (fun v => (Q v).b - (Y v).b) x

section
variable (i : Hy UnitID) (r : Hy Radar) (y : Hy X)
local notation "χ" => r.χ l.site.way i
local notation "R" => rr l.scale.K y

structure RefRadar : Prop where
  cost : Magnify B 1 R y (1 + A ^ 2 / R) (Q ∘ χ)
  principal : Magnify B 1 R y 1 (P.g ∘ χ)
  slope : Magnify B 1 R y (1 + A ^ 2 / R) (grad P.g ∘ χ)
  a : Magnify B 1 R y (A ^ 2) (fun v => P.g (χ v) - G (χ v))
  grad_a : Magnify B 1 R y (A ^ 2 / R) (fun v => grad P.g (χ v) - grad G (χ v))
  lower : Magnify B 1 R y (A ^ 2 / R) (fun v => (Q (χ v)).b - (Y (χ v)).b)

end

structure RefBounds : Prop where
  raw (x : Hy X) : Ev (x ∈ Way.field) → SmoothJetAt (Budget.level 1) 1 Y x
  drift_bound (x : Hy X) : Ev (x ∈ Way.field) →
    SmoothJetAt (Budget.level 1) 1 (drift l.site b) x
  smooth : Ev (∀ x ∈ Way.field, ContDiffAt ℝ ∞ Q x ∧ (P.g x).IsSymm)
  outer (x : Hy X) : Ev (x ∈ Way.field ∧ ¬ThinBox l.site b x) → RefOuter l b P x
  radar (i : Hy UnitID) : Ev (l.site.has i ∧ b = i.origin) →
    ∀ (r : Hy Radar), Radar.Clear l b P i r →
    ∀ y : Hy X, Ev (‖y‖ ≤ 0.15) → RefRadar l b P i r y

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward
