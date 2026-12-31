module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Pattern

/-!
# Radar coordinates

PRS III.G1; [V] L4.1. An auxiliary chart at each focus, straightening the conical phases
away from the diffraction core.
Conventions: chamber coordinates `x`, vertex chart coordinates
`z`, radar coordinates `y`, and affine zoom coordinates `W.zoom i x`.

`Radar.Clear` describes the change, straightening and approximate
eikonal properties for both signs. We keep the small eikonal errors
rather than projecting the mean principal symbol. In the flatness
rate at the axis (`Flat.near`) we only need to control deviation from
a *scalar multiple* of Minkowski.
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
open Stab.Laser

/-- Principal coefficient of the raw operator. -/
def rawG (W : Way) (b : Bool) (x : X) : Mat 4 4 :=
  Reduced.psym (W.base b x)

/-- Regularity of raw principal matrix and closeness of slow matrix. -/
structure Pattern.Bounds (l : Loc) (b : Bool) (P : Hy Pattern) : Prop where
  raw (x : Hy X) : Ev (x ∈ Way.field) →
    SmoothJetAt (Budget.level 1) 1 (rawG l.site.way b) x
  rawDet (x : Hy X) : Ev (x ∈ Way.field) →
    Ev ((rawG l.site.way b x).IsSymm ∧ (rawG l.site.way b x).det < 0) ∧
      1 ≲[Budget.level 1] (rawG l.site.way b x).det
  outer (x : Hy X) : Ev (x ∈ Way.field ∧ ¬ThinBox l.site b x) →
    SmoothJetAt l.scale.sub (l.scale.a ^ 2) (fun y => P.g y - rawG l.site.way b y) x
  core (i : Hy UnitID) (z : Hy X) : Ev (l.site.has i ∧ b = i.origin ∧ ‖z‖ ≤ 0.2) →
    SmoothJetAt l.scale.sub (l.scale.a ^ 2)
      (fun v => P.g (lens l.site i z v) - rawG l.site.way b (lens l.site i z v)) 0

/-- Zoom Jacobian (constant). -/
def zoomJac (W : Way) (i : UnitID) :=
  (W.ζ i)⁻¹ • (W.basis i)⁻¹

/-- Principal coefficient in affine zoom coordinates. -/
def zoomRaw (W : Way) (i : UnitID) (v : X) : Mat 4 4 :=
  let J := zoomJac W i
  W.span i ^ 2 • (J * rawG W i.origin (W.blow i v) * Jᵀ)

/-- Range for phase straightening. -/
def FarY (K : ℝ) (y : X) : Prop := Real.log K ^ 3 ≤ K * radius y

structure Radar where
  front : X → X
  back : X → X

deriving instance Nonempty for Radar

namespace Radar

section
variable (r : Radar) (W : Way) (i : UnitID)

/-- To chamber. -/
def χ : X → X := W.chart i ∘ r.back

/-- To radar. -/
def κ : X → X := r.front ∘ W.loc i

/-- To affine zoom. -/
def β : X → X := W.zoom i ∘ r.χ W i

/-- From affine zoom. -/
def invβ : X → X := r.κ W i ∘ W.blow i

/-- Mean principal matrix in radar coordinates. -/
def G (P : Pattern) (y : X) : Mat 4 4 :=
  let x := r.χ W i y
  let J := jacmat (r.κ W i) x
  W.span i ^ 2 • (J * P.g x * Jᵀ)

/-- Near identity, preserving angular variable. -/
structure Close (f : X → X) : Prop where
  cd : ContDiff ℝ ∞ f
  dir (y : X) : dir (sp (f y)) = dir (sp y)
  near (y : X) : ‖f y - y‖ ≤ 0.001 * radius y
  ratio (y : X) : 0.99 * radius y ≤ radius (f y) ∧ radius (f y) ≤ 1.01 * radius y

structure Pair : Prop where
  left_inv : Function.LeftInverse r.back r.front
  right_inv : Function.RightInverse r.back r.front
  front : Close r.front
  back : Close r.back

/-- Leading rotation. -/
def turn : Mat 4 4 :=
  jacmat (W.zoom i ∘ W.chart i) 0

end

section
variable (k : Scale)

local notation "K" => k.K
local notation "a" => k.a

structure Straight (f : Hy (X → X)) : Prop where
  near (y : Hy X) :
    ∃ e : Hy ℝ, e ≺ 1 ∧
      Magnify Budget.base 1 (rr K y) y (e * rr K y) (fun z => f z - z)
  rate (y : Hy X) :
    Magnify k.sub 1 (rr K y) y (rr K y * (rr K y + a ^ 2)) (fun z => f z - z)

structure Tuning (r : Hy Radar) : Prop where
  pair : Ev r.Pair
  front : Straight k r.front
  back : Straight k r.back

end

variable (l : Loc) (b : Bool) (P : Hy Pattern) (i : Hy UnitID)
variable (r : Hy Radar) (y : Hy X)

local notation "W" => l.site.way
local notation "K" => l.scale.K
local notation "a" => l.scale.a
local notation "R" => rr l.scale.K y
local notation "g" => r.G l.site.way i P
local notation "χ₁" => r.χ l.site.way i
local notation "κ₁" => r.κ l.site.way i
local notation "β₁" => r.β l.site.way i

structure View : Prop where
  left_inv : Ev (κ₁ (χ₁ y) = y)
  cd : Ev (ContDiffAt ℝ ∞ χ₁ y ∧ ContDiffAt ℝ ∞ κ₁ (χ₁ y))
  grad_χ : Magnify l.scale.sub 1 R y 1 (grad χ₁)
  grad_κ : Magnify l.scale.sub 1 R y 1 (grad κ₁ ∘ χ₁)
  hess_χ : Magnify l.scale.sub 1 R y (1 + a ^ 2 / R) (hess χ₁)
  hess_κ : Magnify l.scale.sub 1 R y (1 + a ^ 2 / R) (hess κ₁ ∘ χ₁)
  tiny : ∃ e : Hy ℝ, e ≺ 1 ∧
    Magnify Budget.base 1 R y e (fun v => β₁ v - turn W i *ᵥ v) ∧
    Magnify Budget.base 1 R y e (fun v => jacmat β₁ v - turn W i) ∧
    Magnify Budget.base 1 R y e (fun v => jacmat (r.invβ W i) (β₁ v) - (turn W i)ᵀ)

structure Globe : Prop where
  tuning : Tuning l.scale r
  turn : Ev ((turn W i)ᵀ * turn W i = 1 ∧ turn W i 0 = tx 1 0)
  view (y : Hy X) : Ev (‖y‖ ≤ 0.15) → View l i r y
  right_inv : Ev (∀ x, ‖l.site.way.zoom i x‖ ≤ 0.1 → χ₁ (κ₁ x) = x)

structure Flat : Prop where
  tiny : ∃ e : Hy ℝ, e ≺ 1 ∧ Magnify Budget.base 1 R y e (fun v => g v - eta 4)
  near : Magnify l.scale.sub 1 R y (R + a ^ 2) (fun v => g v - (-g v 0 0) • eta 4)

/-- Both phases are seen as flat conical phases. -/
structure Sharp : Prop where
  phase (j : Bool) : Ev (P.φ i j ∘ χ₁ =ᶠ[𝓝 y] cone j)
  axis (j : Bool) :
    ‖radius y • P.branch l.site b j (χ₁ y) - P.tr i j (cone j y) (dir (sp y))‖ ≲[l.scale.sub]
      R + a ^ 2
  carrier : Ev (Aperture l.site b (χ₁ y)) →
    Ev (P.Φ ∘ χ₁ =ᶠ[𝓝 y] cone (incoming l.site b (χ₁ y))) ∧
    Magnify l.scale.sub 1 R y (a ^ 2 * R)
      (fun v => P.Φ (χ₁ v) - l.site.way.phase b (χ₁ v))

structure Clear : Prop where
  globe : Globe l i r
  raw (v : Hy X) : Ev (‖v‖ ≤ 0.1) →
    ∃ e : Hy ℝ, e ≺ 1 ∧ SmoothJetAt Budget.base e (fun z => zoomRaw W i z - eta 4) v
  flat (y : Hy X) : Ev (‖y‖ ≤ 0.15) → Flat l P i r y
  eik (v : Hy X) (j : Bool) : Ev (‖v‖ ≤ Way.L / 4 ∧ 0 < radius v) →
    symb (g v) (grad (cone j) v) ≲[l.scale.sub] a ^ 2 / (K * rr K v)
  sharp (v : Hy X) : Ev (‖v‖ ≤ Way.L / 4 ∧ FarY K v) → Sharp l b P i r v

structure All (d : Hy (UnitID → Radar)) : Prop where
  clear (i : Hy UnitID) : Ev (l.site.has i ∧ b = i.origin) → Clear l b P i (d i)
  echo : Ev (∀ i, l.site.has i → b = i.origin → d (i.shift l.site.ticks) = d i)

end Radar

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward
