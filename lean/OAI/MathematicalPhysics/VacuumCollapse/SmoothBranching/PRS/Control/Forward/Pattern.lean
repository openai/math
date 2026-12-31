module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlAtlasStation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Way.Inlet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus.Geometry

/-!
# Focusing profiles in a chamber

Specifications for using the nonlinear geometric optics construction
in the rough linear solve (PRS III.E to III.G). Data per side in outward chamber
variables. The notation follows `Stab.Laser.Focus` (see `Focus.Data`
and [V] L4 for the single focal chart setting).

`Pattern.Good` covers two representations in the same chamber:
for the construction in fiber coordinates with zero base state, and
for the linear solve with canonical state. We use one phase field on
all lanes (in the required range of label and age). Near a focus we
additionally keep the two conical phases (all angles) and the
matching of leading amplitudes. No exact transport requirement here.

* In the exterior (off thin boxes), `Regular` gives a one-phase
  description of the fluctuations within any aperture. They vanish
  off active lanes.
* In the focal chart, `Glow` does the same away from the diffraction
  core. Here one magnifies at scale 1 in local time and at scale
  `rr` (comparable to radial distance plus wavelength) in space. The aperture picks
  a branch of the phase there. Off aperture there can still be tails,
  but rapidly decreasing in `K * rr`.
* In the diffraction core itself we have a parity distinction in
  size and conormal estimates after demodulation in local time.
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

/-- Functions of chamber coordinates `x` (also `φ`). `trace` takes
axis time in the vertex chart and a unit vector.
`U (x,θ)` includes the whole field, with the oscillations phase-shifted
by `θ`. `V` is the slow state. `A` multiplies `a/K`. -/
structure Pattern where
  U : X × ℝ → Ten ℝ
  V : X → Ten ℝ
  Φ : X → ℝ
  A : X → Ten ℝ × Ten ℝ
  φ : UnitID → Bool → X → ℝ
  trace : UnitID → ℝ × SmoothBranching.V 3 → Ten ℝ × Ten ℝ

deriving instance Nonempty for Pattern

section
variable (s : Site) (b : Bool)

def ThinBox (x : X) : Prop :=
  ∃ i z, s.has i ∧ b = i.origin ∧ ‖z‖ < Way.L / 200 ∧ x = s.way.chart i z

def Aperture (x : X) : Prop :=
  ∃ i l, s.way.On b i l x ∧ s.way.size i l < 10 ∧ i.age (x 0) < 2 * s.H i + 2

def Active (x : X) : Prop :=
  ∃ i l, s.way.On b i l x ∧ s.way.size i l < 4 ∧ i.age (x 0) < 2 * s.H i

open scoped Classical in
/-- Incoming (`true`) or outgoing (`false`), on a lane. -/
def incoming (x : X) : Bool :=
  if s.way.Out b (s.way.index b x) (s.way.label b x) (x 0) then false else true

/-- Raw conical phase of each sign. -/
def rawPhase (i : UnitID) (j : Bool) (x : X) : ℝ :=
  (s.way.inlet i 0).c.φ (if j then .back else .out) (s.way.zoom i x)

/-- From core-scaled coordinates to chamber. -/
def lens (i : UnitID) (z : X) : X → X :=
  s.way.chart i ∘ zoom 1 (rr s.K z) z

variable {s b}

lemma Active.aperture {x : X} : Active s b x → Aperture s b x := by
  rintro ⟨i, l, on, h, age⟩
  exact ⟨i, l, on, h.trans (by norm_num), age.trans (lt_add_of_pos_right _ (by norm_num))⟩
end

/-- Away from diffraction core. -/
def Far (K : ℝ) (z : X) : Prop := Real.log K ^ 2 ≤ K * radius z

namespace Pattern

section
variable (P : Pattern)

def oddFluc (x : X) (θ : ℝ) :=
  (1 / 2 : ℝ) • (P.U (x, θ) - P.U (x, θ + Real.pi))

def evenFluc (x : X) (θ : ℝ) :=
  (1 / 2 : ℝ) • (P.U (x, θ) + P.U (x, θ + Real.pi)) - P.V x

open scoped Classical in
def branch (s : Site) (b j : Bool) (x : X) :=
  if Aperture s b x ∧ incoming s b x = j then P.A x else 0

def tr (i : UnitID) (j : Bool) (t : ℝ) (n : SmoothBranching.V 3) :=
  sign j • P.trace i (t, sign j • n)

/-- Principal coefficient (canonical representation). -/
def g (x : X) : Mat 4 4 := Reduced.psym (P.V x)
end

variable (l : Loc) (b : Bool) (base : Hy (X → Ten ℝ))
variable (G : Hy (X → Mat 4 4)) (P : Hy Pattern) (i : Hy UnitID) (z : Hy X)

local notation "K" => l.scale.K
local notation "a" => l.scale.a
local notation "β" => l.scale.sub

/-- Harmonic approximation with remainder weights, in a chart `χ`. -/
structure Match (χ : Hy (X → X)) (x : Hy X) (d : Hy ℝ) : Prop where
  odd (θ : Hy ℝ) :
    SmoothJetAt β (a * d)
      (fun v : X × ℝ => P.oddFluc (χ v.1) (v.2 - K * P.Φ (χ v.1)) -
        (a / K) • wavelet (P.A (χ v.1)) v.2) (x, θ)
  even (θ : Hy ℝ) :
    SmoothJetAt β (a ^ 2 * d)
      (fun v : X × ℝ => P.evenFluc (χ v.1) (v.2 - K * P.Φ (χ v.1))) (x, θ)

/-- Fluctuation bounds after a local phase shift. -/
structure Dim (χ : Hy (X → X)) (x : Hy X) (d : Hy ℝ) (f : Hy (X → ℝ)) : Prop where
  odd (θ : Hy ℝ) :
    SmoothJetAt β (a * d)
      (fun v : X × ℝ => P.oddFluc (χ v.1) (v.2 - K * f (χ v.1))) (x, θ)
  even (θ : Hy ℝ) :
    SmoothJetAt β (a ^ 2 * d)
      (fun v : X × ℝ => P.evenFluc (χ v.1) (v.2 - K * f (χ v.1))) (x, θ)

/-! ## Exterior -/

structure Regular (x : Hy X) : Prop where
  phase : SmoothJetAt β (a ^ 2) (fun y => P.Φ y - l.site.way.phase b y) x
  eik : symb (G x) (grad P.Φ x) ≲[β] a ^ 2 / K
  amp : SmoothJetAt β 1 P.A x
  leading : Match l P id x (a ^ 2 / K)

structure Outer (x : Hy X) : Prop where
  mean : SmoothJetAt β (a ^ 2) (fun y => P.V y - base y) x
  quiet : Ev (¬ Active l.site b x) →
    Ev (P.A =ᶠ[𝓝 x] 0 ∧ ∀ᶠ y in 𝓝 x, ∀ θ, P.U (y, θ) = P.V y)
  regular : Ev (Aperture l.site b x) → Regular l b G P x

structure Edge (x : Hy X) : Prop where
  smooth : Ev (∀ θ : ℝ, ContDiffAt ℝ ∞ P.U (x, θ))
  periodic : Ev (∀ θ : ℝ, P.U (x, θ + 2 * Real.pi) = P.U (x, θ))
  outer : Ev (¬ ThinBox l.site b x) → Outer l b base G P x

/-! ## Focusing center -/

section
local notation "x" => l.site.way.chart i z
local notation "χ" => lens l.site i z
local notation "r" => radius z
local notation "p" => (l.scale.K * rr l.scale.K z)⁻¹
local notation "t" => (fun y => l.site.way.loc i y 0)

/-- Away from diffraction core. -/
structure Glow : Prop where
  phase (j : Bool) : SmoothJetAt β (a ^ 2 * r)
    (fun y => P.φ i j (χ y) - rawPhase l.site i j (χ y)) 0
  eik (j : Bool) : symb (G x) (grad (P.φ i j) x) ≲[β] a ^ 2 * p
  branch : Ev (Aperture l.site b x) → Ev (P.Φ =ᶠ[𝓝 x] P.φ i (incoming l.site b x))
  amp : SmoothJetAt β (r⁻¹) (P.A ∘ χ) 0
  quiet : Ev (¬ Active l.site b x) → Ev (P.A =ᶠ[𝓝 x] 0)
  axis (j : Bool) :
    ‖r • P.branch l.site b j x - P.tr i j (z 0) (dir (sp z))‖ ≲[β] r + a ^ 2
  leading : Ev (Aperture l.site b x) → Match l P χ 0 (p * (p + a ^ 2))
  tail : Ev (¬ Aperture l.site b x) → ∃ f : Hy (X → ℝ),
    SmoothJetAt β r (fun y => f (χ y) - t (χ y)) 0 ∧
      ∀ n : ℕ, Dim l P χ 0 (p ^ n) f

structure At : Prop where
  mean : SmoothJetAt β (a ^ 2) (fun y => P.V (χ y) - base (χ y)) 0
  core : Ev (¬ Far K z) → Dim l P χ 0 1 t
  far : Ev (Far K z) → Glow l b G P i z

end

structure Core : Prop where
  trace (t : Hy ℝ) (n : Hy (SmoothBranching.V 3)) :
    Ev (|t| ≤ Way.L ∧ rad n = 1) → SmoothJetAt β 1 (P.trace i) (t, n)
  at_z (z : Hy X) : Ev (‖z‖ ≤ Way.L) → At l b base G P i z

/-! ## Global pattern -/

structure Good : Prop where
  edge (x : Hy X) : Ev (x ∈ Way.field) → Edge l b base G P x
  core (i : Hy UnitID) : Ev (l.site.has i ∧ b = i.origin) → Core l b base G P i
  echo : Ev (∀ x ∈ Way.field, P.V (x + tx l.site.period 0) = P.V x)
  echo_phase : Ev (
    ∀ i, l.site.has i → b = i.origin → ∀ z, ‖z‖ ≤ Way.L → Far K z → ∀ j,
      P.φ (i.shift l.site.ticks) j (l.site.way.chart i z + tx l.site.period 0) =
        P.φ i j (l.site.way.chart i z))

abbrev Canon : Prop :=
  Good l b (l.site.way.base b) P.g P

end Pattern

namespace Pattern

/-! ## Change of representation -/

def move (s : Site) (b : Bool) (x : X) (u : Ten ℝ × Ten ℝ) :=
  let L := Bank.link (s.mint.frame b x) 0
  (L *ᵥ u.1, L *ᵥ u.2)

/-- Change to canonical representation. For the leading term
we need only the linearized change at the base. -/
def toCanon (P : Pattern) (s : Site) (b : Bool) : Pattern where
  U v := Bank.encode (s.mint.frame b v.1) (P.U v)
  V x := Bank.encode (s.mint.frame b x) (P.V x)
  A x := move s b x (P.A x)
  trace i y := move s b (s.way.chart i (tx y.1 0)) (P.trace i y)
  φ := P.φ
  Φ := P.Φ

abbrev Bank (l : Loc) (b : Bool) (P : Hy Pattern) : Prop :=
  Good l b 0 (P.toCanon l.site b).g P

end Pattern

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward
