module

public import OAI.Analysis.AsymptoticField.FrequencyDefs
public import OAI.Analysis.AsymptoticField.Vector
public import OAI.Analysis.AsymptoticField.PlanarIsometry.Basic
public import OAI.Analysis.AsymptoticField.NearlyInternalFunctions
public import OAI.Analysis.AsymptoticField.SeparatedParameters.Definition

/-!
# Flat geometry for the viscous solver

Here 'flat' geometry against viscosity means in hatted material labels,
distinguished from the split flat coordinates used for registration samples.

Paper III RZ.n / RV. Recording the geometry in Col before the
viscous solve. Purpose: to make explicit what we need here from
K and the joining of passive labels.

Size bounds are valuation bounds. Marker thresholds refer instead
to the order in `𝓡`.
Rates expressed as prices `bill` and `κ`.
`Pt` = time, Cartesian hatted label, offsets. **Offsets**, not
phases — horizontal differentiation at fixed offsets does not
compensate for the carriers!

* `Screen`: aperture and angle-lane markers; prescribed carrier rows.
* `Footage`: the placement we want to realize, with the static
  shift (horizontal repositioning for the viscous singular-integral
  kernel).
* `Look`: placement geometry through a piece, or through a whole path.
* `LookBlue`: stronger placement geometry through a piece,
  before the last relabeling.
* `Stage`: bonus static footage — stream-function potential for the
  launch and lens for split label samples.
* `Ready`: all the inputs needed to construct real representatives
  for the geometry. Around any closed time range inside.
-/

open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.VR
open Set Analysis.AsymptoticField
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale] [b : Params]

abbrev Index := Fin 19
abbrev probe : Index := 18
abbrev last : Index := 17
abbrev Ang := Index → 𝓡
abbrev Lane := Fin 7

abbrev Pt := 𝓡 × AsymptoticVector3 × Ang

def scope (I : Set 𝓡) (Ω : Set AsymptoticVector3) : Set Pt :=
  I ×ˢ Ω ×ˢ univ

abbrev bill (q : ℚ) : ℝ := Real.exp (b.B q)

abbrev κ (r : ℝ) : ℝ := Real.exp (r * b.B 800)

/-- Rough vertical rate, through the passive seams. -/
abbrev rough : ℝ := Real.exp (0.01 * b.B 1000)

/-- Working isotropic bound. -/
abbrev price : ℝ := bill 876

/-- Packet angular prices for static tests. -/
def sticker (i : Index) : ℝ :=
  if i = probe then bill 700.1 else if i = last then bill 796 else κ 0.994

omit [Scale] in
lemma sticker_pos (i : Index) : 0 < sticker i := by
  unfold sticker
  split_ifs <;> exact Real.exp_pos _

/-! ## Aperture -/

/-- A is tight angular, B tight quiet, C core collars; W wide angular;
L records the lane. Low marker means inside, threshold −0.9 for
innermost level and 0.9 for outermost. -/
structure Screen where
  C : AsymptoticVector3 → 𝓡
  A : AsymptoticVector3 → 𝓡
  B : AsymptoticVector3 → 𝓡
  W : 𝓡 → 𝓡
  L : Lane → 𝓡 → 𝓡
  lane : 𝓡 → Lane
  axis : Lane → AsymptoticVector2
  K : Index → 𝓡

/-- Smooth marker at prescribed rate. -/
structure Mark {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] (dirs : Set X) (f : X → 𝓡) : Prop where
  reg : Regular f
  bounds (x) : f x ∈ Icc (-1) 1
  cut (x) : f x ≠ 1 → ‖x‖ ≤ bill 600
  jet (x) : JetBound dirs f x 1

def zMark := {z : 𝓡 | ‖z‖ ≤ (bill 810.8)⁻¹}

def patchMark := {x : AsymptoticVector3 | ‖hor x‖ ≤ (κ 0.981)⁻¹ ∧ x 2 ∈ zMark}

/-- Screen properties. The marker of W is axial. Lanes can
be marked only on W, and need only assigned values there.
`axis_big`: an order-one horizontal vector for each lane. -/
structure Screen.Ok (s : Screen) : Prop where
  c_mark : Mark {x | ‖x‖ ≤ (bill 600)⁻¹} s.C
  a_mark : Mark patchMark s.A
  b_mark : Mark patchMark s.B
  w_mark : Mark zMark s.W
  l_mark (d) : Mark zMark (s.L d)
  a {p} : s.A p ≤ 0.9 → s.C p ≤ -0.9 ∧ s.W (p 2) ≤ -0.9
  b {p} : s.B p ≤ 0.9 → s.C p ≤ -0.9 ∧ 0.9 ≤ s.W (p 2)
  lane {z} : s.W z ≤ 0.9 →
    s.L (s.lane z) z ≤ -0.9 ∧ ∀ d, d ≠ s.lane z → 0.9 ≤ s.L d z
  axis_big (d) : ‖s.axis d‖ = 1
  freq (i) : ‖s.K i‖ ∈ Icc (bill 824) (bill 855)
  gap {i j} : i < j → bill 702 * sticker i * ‖s.K i‖ ≤ ‖s.K j‖

/-- Phase increment at `p`, in direction `v`. -/
def Screen.phase (s : Screen) (p v : AsymptoticVector3) : Ang :=
  fun i => s.K i * (s.axis (s.lane (p 2)) ⬝ᵥ hor v)

/-! ## Symbols -/

def cycle (x : Pt) (z : 𝓡) : Pt :=
  (x.1, x.2.1, x.2.2 + Pi.single probe z)

/-- Probe spectral receipt for a quantity costing at most `price`. -/
structure Decay (f : 𝓡 → 𝓡) : Prop where
  band : StdBandR f
  coeff (m : ℤ) : ‖pcf 1 (fun x => (f x : 𝓒)) m‖ ≤
    price * Real.exp (b.B 876 - b.B 900 / 2) ^ m.natAbs

/-- Angular rates for the jet boxes. -/
def angular (i : Index) : ℝ :=
  if i = probe then bill 877 else if i = last then bill 769 else κ 0.981

/-- Jet directions with arbitrary time rate `r`; vertical rate `v`.
Probe angle rate is immaterial given `Decay`. -/
def cap (s : Screen) (r v : ℝ) (p : AsymptoticVector3) : Set Pt :=
  {d | ‖d.1‖ ≤ Real.exp (-r) ∧
       ‖hor d.2.1‖ ≤ (κ 0.981)⁻¹ ∧
       ‖d.2.1 2‖ ≤ v⁻¹ ∧
       ∀ i, ‖d.2.2 i + s.phase p d.2.1 i‖ ≤ (angular i)⁻¹}

/-- Quiet through a *strict* angular selvage. -/
def Hush {E : Type} (s : Screen) (I : Set 𝓡) (Ω : Set AsymptoticVector3) (f : Pt → E) : Prop :=
  ∀ ⦃t p⦄, t ∈ I → p ∈ Ω → -0.9 < s.A p → ∀ α β, f (t, p, α) = f (t, p, β)

def Loop {E : Type} (I : Set 𝓡) (Ω : Set AsymptoticVector3) (f : Pt → E) : Prop :=
  ∀ x ∈ scope I Ω, ∀ i, f (x + (0, 0, Pi.single i 1)) = f x

section
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E]

/-- Jet width claim on a part of a patch. -/
def Rates (s : Screen) (I : Set 𝓡) (Ω : Set AsymptoticVector3) (v : ℝ) (f : Pt → E) :=
  ∃ r A, ∀ x ∈ scope I Ω, JetBound (cap s r v x.2.1) f x A

/-- A field for realization. -/
structure Signal (s : Screen) (I : Set 𝓡) (Ω : Set AsymptoticVector3) (f : Pt → E) : Prop where
  reg : RegularOn f (scope I Ω)
  rates : Rates s I Ω rough f
  quiet : Hush s I Ω f
  period : Loop I Ω f

end

/-! ## Placement -/

/-- Placement `Y` and static-test shift `u`, in hats. -/
structure Footage where
  Y : Pt → AsymptoticVector3
  u : Pt → AsymptoticVector3

def labJac (f : Pt → AsymptoticVector3) (x : Pt) : AsymptoticMatrix3 :=
  jacobianWithin univ (fun p => f (x.1, p, x.2.2)) x.2.1

namespace Footage

def F (y : Footage) : Pt → AsymptoticMatrix3 := labJac y.Y

def dot (y : Footage) : Pt → AsymptoticVector3 := dirDerivWithin univ (1, 0, 0) y.Y

def H (y : Footage) (x : Pt) : AsymptoticMatrix3 := 1 + labJac y.u x

def G (y : Footage) (x : Pt) : AsymptoticMatrix3 := y.F x * (y.H x)⁻¹

/-- Per-point costs used in the active region; also rough passive
bounds on `F` and `dot F`. -/
structure Cost (y : Footage) (x : Pt) (R : ℝ) : Prop where
  jac : (y.F x).det = 1
  Y : ‖y.Y x‖ ≤ price
  dot : ‖y.dot x‖ ≤ price
  F : ‖y.F x‖ ≤ price
  dF : ‖labJac y.dot x‖ ≤ price
  inverse : ‖(y.F x)⁻¹‖ ≤ bill 814 * R
  horizontal (j : Fin 2) : ‖y.F x *ᵥ asymptoticUnitVec j.castSucc‖ ≤ bill 814 / R
  angle (β) : ‖y.Y (x.1, x.2.1, β) - y.Y x‖ ≤ (bill 823.1 * R)⁻¹

/-- Static test increments. Vertical fixed. Final pair:
small (moderately high rate) change in last angle,
arbitrary change in probe. Only need angular constraint
where the wide longitude marker is low. -/
def changeRate (i : Index) : ℝ := if i = last then bill 778 else κ 0.982

structure Change (s : Screen) (p : AsymptoticVector3) (d : Pt) : Prop where
  time : d.1 = 0
  horiz : ‖hor d.2.1‖ ≤ (κ 0.982)⁻¹
  vert : d.2.1 2 = 0
  angle : s.W (p 2) ≤ 0.4 →
    ∀ i ≠ probe, ‖d.2.2 i + s.phase p d.2.1 i‖ ≤ (changeRate i)⁻¹

/-- Small changes under static tests, for position, phase charge
and relative *corrected* frame `G` (frame `F` divided on the right
by `H`, which accounts for the shift). -/
structure Movement (y : Footage) (s : Screen) (x : Pt) : Prop where
  live : y.u x ≠ 0 → s.A x.2.1 < -0.9
  horiz : y.u x 2 = 0
  no_probe (z) : y.u (cycle x z) = y.u x
  u : ‖y.u x‖ ≤ (bill 823.1)⁻¹
  H : ‖y.H x‖ ≤ bill 814
  determinant : ‖(y.H x).det - 1‖ ≤ (bill 702)⁻¹
  pay {d} : Change s x.2.1 d → s.W (x.2.1 2) ≤ 0.4 →
    ∀ i, ‖s.phase x.2.1 (y.u (x + d) - y.u x) i‖ ≤ (bill 702 * sticker i)⁻¹
  relative {d} : Change s x.2.1 d → ‖(y.G (x + d) - y.G x) * (y.G x)⁻¹‖ ≤ (bill 702)⁻¹
  small {d} : Change s x.2.1 d → ‖y.Y (x + d) - y.Y x‖ ≤ (bill 705.1)⁻¹
  outer {d} : Change s x.2.1 d → -0.7 ≤ s.C x.2.1 →
    ‖y.Y (x + d) - y.Y x‖ * ‖(y.F x)⁻¹‖ ≤ (bill 705.1)⁻¹

end Footage

/-- Region with sharp vertical rates. -/
def tight (s : Screen) (p : AsymptoticVector3) : Prop :=
  s.A p ≤ 0.9 ∨ s.B p ≤ 0.9

/-- The geometry claim, over an open window of times and
workspace `Ω` with margin. `R` a depth tag. -/
structure Look (s : Screen) (I : Set 𝓡) (Ω : Set AsymptoticVector3)
    (R : 𝓡 → ℝ) (y : Footage) : Prop where
  Y : Signal s I Ω y.Y
  tight : Rates s I {p | p ∈ Ω ∧ VR.tight s p} (bill 875) y.Y
  u : Signal s I Ω y.u
  u_tight : Rates s I {p | p ∈ Ω ∧ VR.tight s p} (bill 875) y.u
  depth (t) : t ∈ I → R t ∈ Icc 1 (bill 871)
  inj {t} : t ∈ I → ∀ α, InjOn (fun p => y.Y (t, p, α)) Ω
  decay (x) : x ∈ scope I Ω → ∀ i, Decay fun z => y.Y (cycle x z) i
  decay_dot (x) : x ∈ scope I Ω → ∀ i, Decay fun z => y.dot (cycle x z) i
  cost (x) : x ∈ scope I Ω → y.Cost x (R x.1)
  movement (x) : x ∈ scope I Ω → y.Movement s x

/-!
Angular rates distinguish the last plane ([769]), earlier
planes (κ^.981), and probe. For the probe we don't actually need
[877] for the initial aperture; just some polynomial.

We need probe decay also for F and dF in raw realization;
but modes higher than zero are supported in tight A.
Thus spatial derivative fees on such modes pay only
the sharp, not rough, rate.
-/

/-! ### Look before relabeling -/

def flashRate (d : ℝ) := d ^ (3.3 : ℝ)

def FlashMove (d : ℝ) (δ : Pt) : Prop :=
  δ.1 = 0 ∧ ‖hor δ.2.1‖ ≤ (κ 0.982)⁻¹ ∧ ‖δ.2.1 2‖ ≤ (d ^ (3.6 : ℝ))⁻¹

def axialRow (m : AsymptoticMatrix3) : AsymptoticVector3 := m 2

/-- Strong passive geometry. -/
structure Flash (y : Footage) (s : Screen) (x : Pt) (R d : ℝ) : Prop where
  inverse : ‖(y.F x)⁻¹‖ ≤ bill 810.5 * R
  horizontal (j : Fin 2) : ‖y.F x *ᵥ asymptoticUnitVec j.castSucc‖ ≤ bill 810.5 / R
  vertical : ‖y.F x *ᵥ asymptoticUnitVec 2‖ ≤ bill 810.5 * R ^ 2
  row : ‖axialRow ((y.F x)⁻¹)‖ ≤ bill 810.5 / R ^ 2
  shear (j : Fin 2) :
    ‖y.F x *ᵥ asymptoticUnitVec j.castSucc‖ * ‖axialRow ((y.F x)⁻¹)‖ ≤ bill 799
  dF : ‖labJac y.dot x‖ ≤ bill 874
  relative {δ} : FlashMove d δ → ‖(y.F (x + δ) - y.F x) * (y.F x)⁻¹‖ ≤ (bill 799.8)⁻¹
  small {δ} : FlashMove d δ → ‖y.Y (x + δ) - y.Y x‖ ≤ (bill 705.1)⁻¹
  outer {δ} : FlashMove d δ → -0.8 ≤ s.C x.2.1 →
    ‖y.Y (x + δ) - y.Y x‖ * ‖(y.F x)⁻¹‖ ≤ (bill 799.8)⁻¹

/-- Geometry through a piece before the final relabeling.
`d` fixed launch depth, `R` nominal depth. -/
structure LookBlue (s : Screen) (I : Set 𝓡) (Ω : Set AsymptoticVector3)
    (R : 𝓡 → ℝ) (y : Footage) (active : Set AsymptoticVector3) (d : ℝ) : Prop
    extends Look s I Ω R y where
  passive : Rates s I (Ω \ active) (flashRate d) y.Y
  flash (x) : x ∈ scope I (Ω \ active) → Flash y s x (R x.1) d

/-! ## Across the final seal

This is a separate contract for use with the realization.
Concerns joining the passive labels; will be proved during
this last relabeling (VV), *before* any raw transfer.

Given virtual workspace Ω, before and after footage:
either the seal has no effect locally (in particular on the
open `active` lanes), or we have local quiet and good position
matching around a nearby passive label.
-/

section
open Filter

/-- Neighborhood of a passive point where the positions are
independent of angle offsets. -/
def Gap (active : Set AsymptoticVector3) (y : Footage) (t : 𝓡) (p : AsymptoticVector3) :=
  ∀ᶠ q in nhds p, q ∉ active ∧ ∀ α β, y.Y (t, q, α) = y.Y (t, q, β)

/-- Effect of relabeling: `v` before, `y` after. -/
def Seam (active Ω : Set AsymptoticVector3) (v y : Footage) (t : 𝓡) : Prop :=
  ∀ p ∈ Ω, (∀ᶠ q in nhds p, ∀ β, y.Y (t, q, β) = v.Y (t, q, β)) ∨
    (Gap active v t p ∧
      ∃ p' ∈ Ω, ‖p' - p‖ < (bill 811)⁻¹ ∧ Gap active y t p' ∧
      ∀ α β,
        y.Y (t, p', β) = v.Y (t, p, α) ∧
        let A := (y.F (t, p', β))⁻¹
        ∀ h : AsymptoticVector3, h 2 = 0 → ‖h‖ ≤ (κ 0.982)⁻¹ → ∀ α' β',
          ‖v.Y (t, p + h, α') - y.Y (t, p' + h, β')‖ * ‖A‖ ≤ (κ 2)⁻¹ ∧
          ‖y.F (t, p' + h, β') * A - 1‖ < 1)

end

/-! ## Static footage -/

/-- Potential for the launch and lens data. -/
structure Stage where
  stream : AsymptoticVector3 × Ang → 𝓡
  off : 𝓡
  frame : 𝓡 → AsymptoticMatrix 2 2
  bias : 𝓡 → AsymptoticVector2
  residual : AsymptoticVector3 × Ang → AsymptoticVector2
  ax : Set 𝓡

def still {E : Type} (f : AsymptoticVector3 × Ang → E) (x : Pt) := f x.2

namespace Stage

def origin (l : Stage) (p : AsymptoticVector3) : AsymptoticVector2 :=
  (l.frame (p 2)) *ᵥ hor p + l.bias (p 2)

def sample (l : Stage) (p : AsymptoticVector3) : AsymptoticVector3 :=
  mk3 (l.origin p + l.residual (p, 0)) (p 2 + l.off)

/-- Vorticity from the stream function, in hatted labels
(derivative at fixed offset). -/
def η (l : Stage) (x : AsymptoticVector3 × Ang) : AsymptoticVector3 :=
  ccurl univ (fun p => l.stream (p, x.2) • asymptoticUnitVec 2) x.1

/-- Potential, compactly supported (the potential needn't be
supported just in A + B, only its curl). -/
structure Launch (l : Stage) (s : Screen) : Prop where
  signal : Signal s univ univ (still l.stream)
  sharp : Rates s univ univ (bill 875) (still l.stream)
  decay (x) : Decay fun z => still l.stream (cycle x z)
  bound (x) : ‖l.stream x‖ ≤ price
  cut (x) : l.stream x ≠ 0 → ‖x.1‖ ≤ bill 600
  live (x) : l.η x ≠ 0 → s.A x.1 < -0.9 ∨ s.B x.1 < -0.9

/-- Split-label sample (lens). -/
structure Focus (l : Stage) (s : Screen) (Ω : Set AsymptoticVector3) : Prop where
  off : ‖l.off‖ ≤ bill 850
  covers {p} : p ∈ Ω → p 2 ∈ l.ax
  frame_reg : RegularOn l.frame l.ax
  bias_reg : RegularOn l.bias l.ax
  frame {z} : z ∈ l.ax → JetBound {v | ‖v‖ ≤ rough⁻¹} l.frame z 1
  bias {z} : z ∈ l.ax → JetBound {v | ‖v‖ ≤ rough⁻¹} l.bias z (bill 850)
  signal : Signal s univ Ω (still l.residual)
  bound (x) : x.1 ∈ Ω → ‖l.residual x‖ ≤ (bill 865)⁻¹
  decay (x) : x ∈ scope univ Ω → ∀ i, Decay fun z => still l.residual (cycle x z) i

end Stage

/-- Margin through `bill 799.9` is in particular ample horizontal
margin relative to κ^(-0.982). The rate [799.9] is smaller than
any fixed positive power of κ when parameters are chosen
sufficiently separated for that power. -/
structure Patch (s : Screen) (Ω : Set AsymptoticVector3) : Prop where
  screen : s.Ok
  isOpen : IsOpen Ω
  margin {p q} : p ∈ Ω → ‖q - p‖ < (bill 799.9)⁻¹ → q ∈ Ω
  on {p} : s.C p ≤ 0.9 → p ∈ Ω

/-- Ready for realization. Use for any interval inside `I`
with room on either end. -/
structure Ready (s : Screen) (I : Set 𝓡) (Ω : Set AsymptoticVector3)
    (R : 𝓡 → ℝ) (y : Footage) (l : Stage) : Prop where
  patch : Patch s Ω
  isOpen : IsOpen I
  look : Look s I Ω R y
  launch : l.Launch s
  focus : l.Focus s Ω

end PressureFeedback.VR

end

end OAI.MathematicalPhysics.NavierStokes
