module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.MaterialKernel.Aperture
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.RotatingShear.WeakDefs
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Schedule

/-!
# Aperture conventions

Scales, times and coordinates shared by the measurement analysis.
Space and time variables in Col; spatial lengths in `TwoRegionControl.rSide` units; slot time.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace StableCascade.SensingAperture

open Analysis.AsymptoticField HarmonicTransfer TwoRegionControl Set
open Real (exp)
open scoped FastCol Matrix Matrix.Norms.Elementwise

section Scales
variable [p : Params]

/-- Negative log width (see `TwoRegionControl.wi 1`). -/
abbrev wp := Ex.N * (1e-6 * Ex.side * 1)
abbrev vp := p.B 1000
abbrev qp := p.B 1000 * p.S 981

/-- Powers of the large normal stretch, as real fees in Col norm estimates. -/
abbrev Q (r : ℝ) := exp (r * qp)

/-- Powers of an even larger scale setting requested accuracies. -/
abbrev V (r : ℝ) := exp (r * vp)

/-- A generous allowance for pre-extraction rates (not including geometry Q).
Leave a gap to `a.d`. -/
abbrev old := exp (p.B 899.3)

/-- Our choice of the abstract parameters of the motion test. -/
abbrev a [FarApart] : MaterialKernel.Aperture where
  w := wp
  ω := p.S 195
  β := p.S 185
  d := p.B 899.9
  q := qp
  p := vp
  w_pos := by separate
  w_le := by separate
  ω_le := by separate
  β_le := by separate
  d_le := by separate
  q_le := by separate

end Scales

section Coordinates
variable [Scale]

abbrev Field := 𝓡 → AsymptoticVector3 → AsymptoticVector3

/-- From slot axes (x,z,y) to CO axes (x,y,−z). -/
def axes : AsymptoticMatrix3 := !![1, 0, 0; 0, 0, 1; 0, -1, 0]

/-- Side center in CO axes. -/
def center : AsymptoticVector3 := asymptoticUnitVec 1

/-- CW side offset to CO absolute position. -/
def loc (x : AsymptoticVector3) : AsymptoticVector3 := center + axes *ᵥ x

def out (y : AsymptoticVector3) : AsymptoticVector3 := axesᵀ *ᵥ (y - center)

/-- Converting a chart from CW coordinates to CO. Labels are offsets
in both conventions. -/
def move (f : Field) : Field :=
  fun t x => loc (f t (axesᵀ *ᵥ x))

/-- Converting a velocity from CW coordinates to CO. -/
def wind (u : Field) : Field :=
  fun t y => axes *ᵥ u t (out y)

end Coordinates

section Windows
variable [Scale] [p : Params]

/-- Whole time interval of the aperture experiment. -/
abbrev times := Icc tApproach tPack

def start : 𝓡 := 0.104
/-- Just before `TwoRegionControl.tReset`. -/
def full : 𝓡 := 0.30 - (power 206)⁻¹

/-- Temporal buffer thickness. -/
abbrev guardTime : 𝓡 := (power 205.9)⁻¹

/-- Test-window end times. Two windows starting at `start`, indexed
by `Bool`: true = full window; false = possibly shorter, with
stronger accuracy targets. -/
structure Stops where
  strong : 𝓡
  lower : 0.143 ≤ strong
  upper : strong ≤ full

variable (s : Stops) (i : Bool)

def Stops.stop : 𝓡 := if i then full else s.strong

lemma Stops.stop_le : s.stop i ≤ full := by
  cases i; exact s.upper; exact le_rfl

lemma Stops.le_stop : 0.143 ≤ s.stop i := by
  cases i; exact s.lower; exact s.lower.trans s.upper

omit p in
/-- Positive numbers of this size have value at least one. -/
lemma gap_lower {x : 𝓡} (hx : 0.00001 ≤ x) : 1 ≤ ‖x‖ :=
  (norm_mono (by norm_num) hx).trans' (by norm_num)

omit p in
lemma gap_upper {x : 𝓡} (hl : -1 ≤ x) (hu : x ≤ 1) : ‖x‖ ≤ 1 :=
  (norm_le_norm_of_abs_le_abs
    ((abs_le.mpr ⟨hl, hu⟩).trans (le_abs_self _))).trans_eq norm_one

lemma full_le : full ≤ 0.30 :=
  sub_le_self _ (inv_nonneg.mpr (cpowN_pos _).le)

def gain (i : Bool) : ℝ := if i then 0.78 * p.B 900 else 1.18 * vp

def buffer : Set 𝓡 := Icc (start - guardTime) (s.stop i + guardTime)

variable [FarApart]

/-- Parameters of the CF measurement on either window. -/
def win (s : Stops) (i : Bool) : RotatingShear.Window where
  a := start
  b := s.stop i
  ω := p.S 195
  δ := gain i
  lt := (by norm_num [start] : start < (0.143 : 𝓡)).trans_le (s.le_stop _)
  norm_a := by norm_num [start]
  length := by
    have lo : 0.00001 ≤ s.stop i - start :=
      le_sub_iff_add_le.mpr (le_trans (by norm_num [start]) (s.le_stop i))
    refine le_antisymm (gap_upper (le_trans (by norm_num) lo) ?_) (gap_lower lo)
    exact sub_le_iff_le_add.mpr (((s.stop_le i).trans full_le).trans (by norm_num [start]))
  ω_pos := by separate
  δ_pos := by cases i <;> simp only [gain, Bool.false_eq_true, ↓reduceIte] <;> separate

end Windows

/-!
## Relating smooth motion to rough bookings

The packet argument uses a fixed chart near each marker. On a ball
we store

* an affine booking chart (derived from a single chart of the aperture),
* drift increments to first order in **time increment**, with variation,
* clock rate variation.

These increments need not satisfy any cocycle exactly. They express,
to first order, the generator in booked coordinates.

The `Mirrors` property then relates such data to a smooth motion,
including the relabeling from booked to material coordinates and
the increment detecting the impulse for the variation of the flow.
-/

section Bookings

variable [Scale] [p : Params]

/-- Booking data common to all markers:

* `X` maps aperture labels (offsets) to absolute positions.
* `drift z t u x`: pair of increments (base and variation)
  of label at the patch centered at label z, from t to u, at label x.
* `clock`: clock rate variation. -/
structure Lease where
  X : Field
  drift : AsymptoticVector3 → 𝓡 → 𝓡 → AsymptoticVector3 → AsymptoticVector3 × AsymptoticVector3
  clock : 𝓡 → 𝓡

def Lease.jac (l : Lease) (z : AsymptoticVector3) (t : 𝓡) :=
  jacobianWithin univ (l.X t) z

/-- The booking chart at z: affine in the label argument. -/
def Lease.place (l : Lease) (z : AsymptoticVector3)
    (t : 𝓡) (x : AsymptoticVector3) : AsymptoticVector3 :=
  l.X t z + l.jac z t *ᵥ (x - z)

/-- Material-label infinitesimal displacement. -/
def pull (m : MaterialKernel.Motion) (t : 𝓡) (x : AsymptoticVector3) : AsymptoticVector3 :=
  (m.A t x).adjugate *ᵥ m.Y t x

def patch (z : AsymptoticVector3) := {x | ‖x - z‖ ≤ Q (-10)}
def rays := {x : AsymptoticVector3 | ‖x‖ ≤ Q (-10)}

def raysWide := {x : AsymptoticVector3 | ‖x‖ ≤ Q (-2)}

/-- Uniform spatial jet, including Lipschitz in time. -/
structure Rate {E : Type} {E₀ : ℕ → Type} [Model E E₀]
    [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    (S L : Set AsymptoticVector3) (f : 𝓡 → AsymptoticVector3 → E) (M : ℝ) : Prop where
  reg : ∀ t ∈ times, RegularOn (f t) S
  jet : ∀ t ∈ times, ∀ x ∈ S, JetBound L (f t) x M
  lip : ∀ t ∈ times, ∀ u ∈ times, ∀ x ∈ S, JetBound L (f u - f t) x (M * ‖u - t‖)

/-- Divergence-free through variation. -/
structure Sol (f : AsymptoticVector3 → AsymptoticVector3 × AsymptoticVector3)
    (x : AsymptoticVector3) : Prop where
  base : (jacobianWithin univ (fun y => (f y).1) x).trace = 0
  variation : (jacobianWithin univ (fun y => (f y).2) x).trace = 0

variable [FarApart]

/-- Control of booking data: near-internality, nondegeneracy,
volume preservation, jets and rates. -/
structure Lease.Valid (l : Lease) : Prop where
  ni_X : NearlyInternalOn (Function.uncurry l.X) (times ×ˢ a.domain)
  rate_X : Rate a.domain raysWide l.X (Q 2)
  lower : ∀ t ∈ times, ∀ x ∈ a.domain, ∀ y ∈ a.domain,
    Q (-2) * ‖x - y‖ ≤ ‖l.X t x - l.X t y‖
  det : ∀ z ∈ a.domain, ∀ t ∈ times, (l.jac z t).det = 1
  anchor : ∀ z ∈ a.domain, l.X tDwell z = center + z
  reg_drift : ∀ z ∈ a.domain, ∀ t ∈ times, ∀ u ∈ times, RegularOn (l.drift z t u) (patch z)
  jet_drift : ∀ z ∈ a.domain, ∀ t ∈ times, ∀ u ∈ times, ∀ x ∈ patch z,
    JetBound rays (l.drift z t u) x (Q 20 * ‖u - t‖)
  sol_drift : ∀ z ∈ a.domain, ∀ t ∈ times, ∀ u ∈ times, ∀ x ∈ patch z,
    Sol (l.drift z t u) x
  ni_clock : NearlyInternalOn l.clock times
  norm_clock : ∀ t ∈ times, ‖l.clock t‖ ≤ Q 1
  lip_clock : ∀ t ∈ times, ∀ u ∈ times, ‖l.clock u - l.clock t‖ ≤ Q 1 * ‖u - t‖

/-- Allowance for second-order remainder plus smoothing. -/
def err (ε : ℝ) (t u : 𝓡) := max ε (Q 1000 * ‖u - t‖ ^ 2)

/-- A motion mirrors a booking via a relabeling `ψ` on each patch.
Via the Jacobian of relabeling, booking increments determine increments
of `ψ` and `pull` to first order (plus `ε`). -/
structure Mirrors (ε : ℝ) (m : MaterialKernel.Motion)
    (l : Lease) (ψ : AsymptoticVector3 → Field) : Prop where
  start : m.t₀ = tApproach
  finish : m.t₁ = tPack
  star : m.star = tDwell
  clock : EqOn m.clock l.clock times
  rate_F : Rate a.domain raysWide m.F (Q 20)
  rate_pull : Rate a.domain raysWide (pull m) (Q 20)
  sol_pull : ∀ t ∈ times, ∀ x ∈ a.domain, (jacobianWithin univ (pull m t) x).trace = 0
  pull_anchor : ∀ x ∈ a.domain, pull m tDwell x = 0
  ni : NearlyInternalOn (fun p : AsymptoticVector3 × 𝓡 × AsymptoticVector3 => ψ p.1 p.2.1 p.2.2)
    {p | p.1 ∈ a.domain ∧ p.2.1 ∈ times ∧ p.2.2 ∈ patch p.1}
  rate : ∀ z ∈ a.domain, Rate (patch z) rays (ψ z) (Q 100)
  close : ∀ z ∈ a.domain, ∀ t ∈ times, ∀ x ∈ patch z,
    ‖ψ z t x - x‖ ≤ max (V (-0.88)) (Q 6 * ‖x - z‖ ^ 2)
  anchor : ∀ z ∈ a.domain, EqOn (ψ z tDwell) id (patch z)
  place : ∀ z ∈ a.domain, ∀ t ∈ times, EqOn (m.F t ∘ ψ z t) (l.place z t) (patch z)
  incr : ∀ z ∈ a.domain, ∀ t ∈ times, ∀ u ∈ times, ∀ x ∈ patch z,
    JetBound rays (fun y => ψ z u y - ψ z t y +
      jacobianWithin univ (ψ z t) y *ᵥ (l.drift z t u y).1) x (err ε t u)
  incr_pull : ∀ z ∈ a.domain, ∀ t ∈ times, ∀ u ∈ times, ∀ x ∈ patch z,
    JetBound rays (fun y => (pull m u - pull m t) (ψ z t y) -
      jacobianWithin univ (ψ z t) y *ᵥ (l.drift z t u y).2) x (err ε t u)

end Bookings

/-! ## Velocity primitives -/
variable [Scale] [p : Params]

/-- Through this room we ask for Lipschitz primitives with harmonic jets. -/
def room := {x : AsymptoticVector3 | ‖x‖ ≤ wi 0.0085}

/-- Smaller room, still bigger than the actual motion offset range. -/
def inner := {x : AsymptoticVector3 | ‖x‖ ≤ wi 0.009}

/-- Time primitive for velocity at side offsets, with spatially
regular vacuum fields and Lipschitz in time. -/
structure Pool (U : Field) : Prop where
  ni : NearlyInternalOn (Function.uncurry U) (times ×ˢ room)
  reg : ∀ t ∈ times, RegularOn (U t) room
  jet : ∀ t ∈ times, ∀ x ∈ room, JetBound room (U t) x old
  lip : ∀ t ∈ times, ∀ u ∈ times, ∀ x ∈ room,
    ‖U u x - U t x‖ ≤ old * ‖u - t‖
  symm : ∀ t ∈ times, ∀ x ∈ room, (jacobianWithin univ (U t) x).IsSymm
  div : ∀ t ∈ times, ∀ x ∈ room, (jacobianWithin univ (U t) x).trace = 0

/-- Primitive agrees with velocity in time-Lipschitz norm. -/
def Agrees (I : Set 𝓡) (U v : Field) (M : ℝ) :=
  ∀ t ∈ I, ∀ u ∈ I, ∀ x ∈ room,
    ‖(U u x - U t x) - intervalIntegral t u (fun s => v s x)‖ ≤ M * ‖u - t‖

def frozen (l : Lease) (U dU : Field) (z : AsymptoticVector3) (t u : 𝓡)
    (x : AsymptoticVector3) : AsymptoticVector3 × AsymptoticVector3 :=
  let y := l.place z t x
  ((l.jac z t)⁻¹ *ᵥ ((U u - U t) y - (l.place z u x - y)),
    (l.jac z t)⁻¹ *ᵥ (dU u - dU t) y)

variable [FarApart]

/-- Drift agrees to second order with primitive increments (at the fixed
current position), converted back to labels. The comparison only uses
the affine chart at these two times, and does not need to track its
instantaneous velocity or knot conventions. -/
structure Ticket (chart U variation : Field) (clock : 𝓡 → 𝓡) (l : Lease) : Prop
    extends l.Valid where
  chart : l.X = move chart
  clock : l.clock = clock
  drift : ∀ z ∈ a.domain, ∀ t ∈ times, ∀ u ∈ times, ∀ x ∈ patch z,
    ‖l.drift z t u x - frozen l (wind U) (wind variation) z t u x‖ ≤
      Q 100 * ‖u - t‖ ^ 2

end StableCascade.SensingAperture

end

end OAI.MathematicalPhysics.NavierStokes
