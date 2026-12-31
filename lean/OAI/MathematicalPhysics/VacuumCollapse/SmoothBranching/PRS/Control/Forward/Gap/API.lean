module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Theater.ControlForwardGapShadow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Reference
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Theater.Online

/-!
# Gap theorem

This is the PRS III.H ingredient in the rough forward solve. For the
reference operator built out of the slow profile, consider a solution in the
chamber, bounded along with its gradient, vanishing towards the rim, and
driven by

* smooth forcing, and
* "even" forcing at the focusing boxes, lifting to even harmonics of the
  carrier in radar time.

We conclude *negligible pairing* with the carrier, tested with slow
modulations, both at focusing boxes and along lanes. This will apply after
twist-periodization; we don't prescribe Cauchy data.

See PRS III.H.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Gap

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra WJ Stab.Laser Stab.Laser.Focus EAlg
open Set Filter MeasureTheory
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise Real
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

section Regions
variable (s : Site)

def active (b : Bool) (i : UnitID) : Prop := s.has i ∧ b = i.origin

/-- On the focus box of an active packet. -/
def boxed (b : Bool) (i : UnitID) (r : ℝ) (x : X) : Prop :=
  active s b i ∧ ∃ z : X, ‖z‖ ≤ r ∧ x = s.way.chart i z

/-- On a single unfocused segment, incoming or outgoing. -/
def passing (b : Bool) (i : UnitID) (j : Bool) (x : X) : Prop :=
  (∃ l, s.way.On b i l x ∧ s.way.size i l ≤ 9) ∧
  incoming s b x = j ∧
  i.age (x 0) ≤ 2 * s.H i + 1 ∧
  (b = i.origin → ∀ z, x = s.way.chart i z → Way.L / 17 ≤ ‖z‖)

/-- Region for the equation. -/
def domain : Set X := {x | x ∈ Way.field ∧ x 0 ≤ 3 * s.period}

end Regions

variable (l : Loc) (b : Bool) (P : Hy Pattern) (d : Hy (UnitID → Forward.Radar))
variable (u : Hy (X → Ten ℝ))

local notation "s" => l.site
local notation "k" => l.scale.K
local notation "β" => l.scale.sub

section Tests
variable (h M : Hy ℝ) (c : Hy (X → ℝ))

/-- Slow scale for modulation; polynomial budget common to all orders. -/
structure Rates : Prop where
  pos : Ev (0 < h)
  low : k⁻¹ ≺[β] h
  high : h ≺[β] 1
  poly : M ≲[l.scale.poly] 1

/-- Test amplitude, common requirements. -/
structure Test : Prop where
  rates : Rates l h M
  smooth : Ev (ContDiff ℝ ∞ c)
  compact : Ev (HasCompactSupport c)
  early : Ev (∀ x ∈ tsupport c, x 0 ≤ 2 * l.site.period)

/-- Test amplitude on a focus box: slow time modulation in radar coordinates. -/
structure BoxTest (i : Hy UnitID) : Prop extends Test l h M c where
  zone : Ev (∀ x ∈ tsupport c, boxed s b i (Way.L / 16) x)
  jet (y : Hy X) : Ev (‖y‖ ≤ Way.L / 8 ∧ (d i).χ l.site.way i y ∈ tsupport c) →
    Magnify β h 0 y M (c ∘ (d i).χ l.site.way i)

/-- Test amplitude on a passing segment: slow modulation. -/
structure PassTest (i : Hy UnitID) (j : Bool) : Prop extends Test l h M c where
  zone : Ev (∀ x ∈ tsupport c, passing s b i j x)
  jet (x : Hy X) : Ev (x ∈ tsupport c) → Magnify β h h x M c

/-- Negligible pairing with a carrier. -/
def silent (ψ : Hy (X → ℝ)) : Prop :=
  ∀ θ : Hy ℝ, ‖∫ x, (c x * Real.cos (k * ψ x + θ)) • u x‖ ≺[l.scale.poly] 1

/-- Gap preservation along active packets. -/
structure Quiet : Prop where
  box {h M : Hy ℝ} {c : Hy (X → ℝ)} {i : Hy UnitID} :
    BoxTest l b d h M c i →
    silent l u c (fun x => (d i).κ l.site.way i x 0)
  passing {h M : Hy ℝ} {c : Hy (X → ℝ)} {i : Hy UnitID} {j : Bool} :
    PassTest l b h M c i j →
    silent l u c P.Φ

end Tests

variable (f : Hy (X → Ten ℝ)) (B : Hy (X × ℝ → Ten ℝ)) (M : Hy ℝ)

/-- A solution driven by a sum of slow and even forcings. -/
structure Plays : Prop where
  poly : M ≲[l.scale.poly] 1
  smooth : Ev (ContDiff ℝ ∞ u)
  rim : Ev (∀ x : X, 0.130 < rad (sp x) → u x = 0)
  bound (x : Hy X) : Ev (x ∈ domain s) → ‖u x‖ ≲[β] M ∧ ‖grad u x‖ ≲[β] M
  eqn : Ev (∀ x ∈ domain s, wc (reference s b P) u x = f x + B (x, 0))
  slow (x : Hy X) : Ev (x ∈ domain s) → SmoothJetAt β M f x
  even : Ev (∀ x ∈ domain s, ∀ θ : ℝ, B (x, θ + π) = B (x, θ))
  src : Ev (∀ x ∈ domain s, ∀ θ : ℝ, B (x, θ) ≠ 0 → ∃ i, boxed s b i (Way.L / 100) x)
  demod (i : Hy UnitID) (y : Hy X) (θ : Hy ℝ) :
    Ev (active s b i ∧ ‖y‖ ≤ Way.L / 8 ∧ (d i).χ l.site.way i y ∈ domain s) →
    Magnify β (Focus.h l.scale) 0 y M (fun z => B ((d i).χ l.site.way i z, θ - k * z 0))

class API : Prop where
  gap {w : Theater} {b : Bool} {P : Hy Pattern} {d : Hy (UnitID → Forward.Radar)}
      {u f : Hy (X → Ten ℝ)} {B : Hy (X × ℝ → Ten ℝ)} {M : Hy ℝ} :
    w.Online → w.Shadow →
    Pattern.Canon w.toLoc b P →
    Radar.All w.toLoc b P d →
    Plays w.toLoc b P d u f B M →
    Quiet w.toLoc b P d u

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Gap
